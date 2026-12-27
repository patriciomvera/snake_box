import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s38026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8255135803) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 3309935) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311931) (lf 8264952087519248678956) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 999873890375827464) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 900812294652502148) (lf 140204578824415) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15503581351) (lf 783713201077731358) (lf 15503581351) (lf 15503581351)) (node (lf 96716463925156082222497824) (lf 9150593969139103825978) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 1062952873400696844) (lf 1876069) (lf 1876069))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 385063) (lf 1144019867797536832) (lf 385063) (lf 385063)) (node (lf 876635) (lf 9372081032898448162936) (lf 876635) (lf 876635)) (node (lf 68727060930605) (lf 1071941381092147226) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 33537319477275) (lf 3408183) (lf 33537319477275) (lf 33537319477275)) (node (lf 6936804533563976614036) (lf 8264916049926136627228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 135800424103968) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192107185) (lf 140746079010896) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1204359) (lf 70926889558109) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079196) (lf 3416479) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 95507501207548606221221916) (lf 8265105209906579554348) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105785658228184424664121374) (lf 1153002877057400844) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 663565) (lf 70927023743041) (lf 663565) (lf 663565)) (node (lf 101716705222793) (lf 1026913083346157608) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115288670369) (lf 9372026958916594040896) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927719) (lf 120952453791756) (lf 7449927719) (lf 7449927719))) (node (node (lf 14429708439) (lf 3244303) (lf 14429708439) (lf 14429708439)) (node (lf 62125695688745) (lf 1135030259721961539) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465223) (lf 84670381506572) (lf 5436465223) (lf 5436465223)) (node (lf 1135039063399415980) (lf 990879885126402080) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 51131384569869) (lf 3227975) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466519) (lf 8264979100320919928860) (lf 1466519) (lf 1466519)) (node (lf 48934106505241) (lf 16576610384) (lf 48934106505241) (lf 48934106505241)) (lf 2056419))) (node (node (node (lf 1220741) (lf 139105067180221) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 837753102903230488) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472861) (lf 8265105211006091182126) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 891800691847462924) (lf 1843297) (lf 1843297))) (node (node (lf 10403094675) (lf 141304359002353) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 1144008872681259052) (lf 3288703013) (lf 3288703013)) (node (lf 1630279) (lf 9298276015816687157320) (lf 1630279) (lf 1630279)) (node (lf 8121016393) (lf 693635711844433940) (lf 8121016393) (lf 8121016393))) (node (node (lf 88520954929301) (lf 3424537) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 6420178589958019465240) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583965261) (lf 108859637678092) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090799) (lf 1071946878650286116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 990895282853224602) (lf 3178841) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8120639529) (lf 9150485867354883948574) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297449857048) (lf 720650709317550088) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 16980582645))) (node (node (node (lf 1122313) (lf 9335178535360133824700) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855906) (lf 837755301926486044) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 8855337974269622157364) (lf 4228341791) (lf 4228341791)) (node (lf 70925010280481) (lf 1071946878649925644) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 83418980732527781374738436) (lf 141303956250817) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 59926403915789) (lf 1135006071473012788) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286983) (lf 9372062999808240975958) (lf 5973286983) (lf 5973286983)) (node (lf 13282196226605524254760) (lf 1062930883168305172) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 32437673615379) (lf 3375401) (lf 32437673615379) (lf 32437673615379)) (node (lf 1466515) (lf 8855401009271242670104) (lf 1466515) (lf 1466515)) (node (lf 51133264076821) (lf 129754385448972) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926084202605) (lf 103359999246396) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122608365609119) (lf 3514795) (lf 122608365609119) (lf 122608365609119)) (node (lf 8254890043) (lf 8265105207707556298792) (lf 8254890043) (lf 8254890043)) (node (lf 14698569883) (lf 693629114774667272) (lf 14698569883) (lf 14698569883)) (lf 2023655)))) (node (node (node (node (lf 155655) (lf 16980598971) (lf 155655) (lf 155655)) (node (lf 106113677910173) (lf 3391859) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064438813) (lf 8264979109117012951084) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 693635708220506124) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 3020136461) (lf 9445881521099733975230) (lf 3020136461) (lf 3020136461)) (node (lf 2751782949) (lf 1008893187278503966) (lf 2751782949) (lf 2751782949)) (node (lf 96718788228421268019740704) (lf 9298239979323086733370) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693605) (lf 108857557303308) (lf 7315693605) (lf 7315693605))) (node (node (lf 1237015) (lf 3211529) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 1008922874092453972) (lf 7449600047) (lf 7449600047)) (node (lf 1695883) (lf 135798812934152) (lf 1695883) (lf 1695883)) (node (lf 110016382146554406048989228) (lf 8707601881097975398432) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 51129237069845) (lf 3178813) (lf 51129237069845) (lf 51129237069845)) (node (lf 9002857884217955877012) (lf 9150368772665060474908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 135800692539428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507124990128) (lf 1153042459476590672) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 1335443) (lf 68727329366109) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 3383707) (lf 303139) (lf 303139)) (node (lf 106115557187757) (lf 9150593961442522431532) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862875) (lf 846761396367736844) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 401441) (lf 70926889590849) (lf 401441) (lf 401441)) (node (lf 3959808045) (lf 783720902490964012) (lf 3959808045) (lf 3959808045)) (node (lf 9445602264933595480224) (lf 8855392028460266979400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 140746079010828) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 18143619768341) (lf 3375377) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695672361) (lf 1117018061242564708) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989319) (lf 87968916439052) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 1153009474127659040) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 88521223397525) (lf 3162443) (lf 88521223397525) (lf 88521223397525)) (node (lf 1368215) (lf 9150485866255372320796) (lf 1368215) (lf 1368215)) (node (lf 53332287332377) (lf 135804450734160) (lf 53332287332377) (lf 53332287332377)) (lf 1859763))) (node (node (node (lf 1543577607) (lf 141304224719037) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 1116976279800709144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 9298276001523035996206) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051105) (lf 999887084514967564) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14161240211) (lf 141304358969569) (lf 14161240211) (lf 14161240211)) (node (lf 4094009381) (lf 1026916381881040942) (lf 4094009381) (lf 4094009381)) (node (lf 98531217785703672605851654) (lf 9150593983432754987092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584129097) (lf 7305631310497920057364) (lf 7584129097) (lf 7584129097))) (node (node (lf 101715631349909) (lf 3195163) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607913) (lf 8264916047727113371672) (lf 132504104607913) (lf 132504104607913)) (node (lf 101553901350691461298487368) (lf 7986610188) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 140203907735759) (lf 846773492874969136) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 52229017165851) (lf 3359067) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 6862963506918730334248) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 891787497707765768) (lf 6241869851) (lf 6241869851)) (lf 16980549861))) (node (node (node (lf 79791760605869319544422404) (lf 69827243663455) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526040113757855876) (lf 954848892238331932) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575599) (lf 8855401024664405458996) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474209) (lf 96762392346636) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 83418980840616371656237060) (lf 9482770506747171700928) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130304007577765) (lf 1026922978950807610) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416009) (lf 9372026976508780085344) (lf 5436416009) (lf 5436416009)) (node (lf 8255283307) (lf 720660608143589402) (lf 8255283307) (lf 8255283307))) (node (node (lf 10404368998033204142098) (lf 3244331) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 64325524299813) (lf 9150620972045170425880) (lf 64325524299813) (lf 64325524299813)) (node (lf 14295916693) (lf 130849870561292) (lf 14295916693) (lf 14295916693)) (node (lf 7584211025) (lf 1071960072789819452) (lf 7584211025) (lf 7584211025))) (node (node (lf 8191210140627843104918) (lf 3228009) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559963) (lf 9150593959243499175976) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555767837) (lf 720650712538939400) (lf 53332555767837) (lf 53332555767837)) (lf 8658034777)))) (node (node (node (node (lf 548883) (lf 16846250171) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 3408249) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977629) (lf 9298023798844391161900) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135028616763703452) (lf 846758097832804364) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 253959) (lf 70927023841401) (lf 253959) (lf 253959)) (node (lf 3825541129) (lf 1116979578335592478) (lf 3825541129) (lf 3825541129)) (node (lf 106115691323553) (lf 9150548936441364922432) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443613413) (lf 1071965570347876364) (lf 16443613413) (lf 16443613413))) (node (node (lf 84023517438318590189256710) (lf 3178765) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 130853696299174) (lf 1135023663659057236) (lf 130853696299174) (lf 130853696299174)) (node (lf 128657491869834) (lf 74774777298952) (lf 128657491869834) (lf 128657491869834)) (node (lf 132507057873125) (lf 8117360113933724549152) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 18143888187405) (lf 3375425) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104730989123072213014) (lf 7896017197248293535772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287348821) (lf 103359462211635) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023669) (lf 1071986461069115472) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483101701) (lf 114852675792889672658419772) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 3211649) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 8855473077860397006892) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862815) (lf 990876586591076364) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10035389090458612367368) (lf 70926621089889) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 3959808035) (lf 954857688331354156) (lf 3959808035) (lf 3959808035)) (node (lf 680003) (lf 9150593976835685220424) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 1153042459476590604) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 48932092846101) (lf 3227925) (lf 48932092846101) (lf 48932092846101)) (node (lf 7583703081) (lf 1117024658312331376) (lf 7583703081) (lf 7583703081)) (node (lf 778319) (lf 96760446189580) (lf 778319) (lf 778319)) (node (lf 69826438291503) (lf 7305757420083579682852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121506572230805) (lf 3293515) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543157) (lf 9150548916650155622428) (lf 4362543157) (lf 4362543157)) (node (lf 53332287234073) (lf 135805524607056) (lf 53332287234073) (lf 53332287234073)) (lf 8389599349))) (node (node (node (lf 581639) (lf 139104664527069) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 711654512359882780) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401632412) (lf 8855274923874838855732) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329681) (lf 792723697592205324) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 29138736029715) (lf 141304358772929) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 1135002772938129454) (lf 7315365933) (lf 7315365933)) (node (lf 1035945575865450695) (lf 8486511197877514797142) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 6778593321) (lf 738671708118220820) (lf 6778593321) (lf 6778593321))) (node (node (lf 828750302635278484) (lf 3326235) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080969475564880044) (lf 9150368770466037219352) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916691) (lf 7986675724) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017742) (lf 990888681219424304) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4228112411) (lf 3277149) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 9150422822457658785832) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 999873890375270408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16443547829))) (node (node (node (lf 92919001325701) (lf 115457138711704186634616894) (lf 92919001325701) (lf 92919001325701)) (node (lf 6912532487) (lf 1080949681804935196) (lf 6912532487) (lf 6912532487)) (node (lf 12819325087) (lf 9298167918430513791028) (lf 12819325087) (lf 12819325087)) (node (lf 140752589652128) (lf 1062946276330831884) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 117110136283283) (lf 9482761497348356702400) (lf 117110136283283) (lf 117110136283283)) (node (lf 129754184655012) (lf 1144016569262653498) (lf 129754184655012) (lf 129754184655012)) (node (lf 647245) (lf 9150621013826612281444) (lf 647245) (lf 647245)) (node (lf 1007723) (lf 792718202181648410) (lf 1007723) (lf 1007723))) (node (node (lf 102815008792731) (lf 3457325) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025196665124454420) (lf 9372080980121890029592) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443416725) (lf 806232304161914900) (lf 16443416725) (lf 16443416725)) (node (lf 7584194641) (lf 999907975236288582) (lf 7584194641) (lf 7584194641))) (node (node (lf 1318945) (lf 3244397) (lf 1318945) (lf 1318945)) (node (lf 1126004373065261234) (lf 8855473075661373751336) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105181121531399715726983244) (lf 8707601867903835865096) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1153058410315284664)))) (node (node (node (node (lf 1138821) (lf 70926889607261) (lf 1138821) (lf 1138821)) (node (lf 123708011454617) (lf 3539321) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311901) (lf 9150485875051465343020) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701855) (lf 990873288056143884) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1216014783430770694) (lf 70927023808625) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 97318121824393) (lf 774711504212951080) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 9371954901322555981888) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 122052099571724) (lf 1892455) (lf 1892455))) (node (node (lf 14429659287) (lf 3293453) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 1080987065200279648) (lf 26941189365801) (lf 26941189365801)) (node (lf 7315628109) (lf 81371846574092) (lf 7315628109) (lf 7315628109)) (node (lf 139104396091565) (lf 8707709967489032486944) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 51131384602653) (lf 3522881) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515671) (lf 8855247889082935050268) (lf 1515671) (lf 1515671)) (node (lf 53332287348809) (lf 108863664291910) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007219) (lf 1153042459476590680) (lf 2007219) (lf 2007219)))) (node (node (node (lf 10000343173) (lf 141304224768237) (lf 10000343173) (lf 10000343173)) (node (lf 55528088969251) (lf 125353654517827) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138589) (lf 9298276000423524368428) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 1153006175592333324) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 5570207763) (lf 116061638510497148659695712) (lf 5570207763) (lf 5570207763)) (node (lf 1342130966965370924) (lf 1080958477897957420) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14228717700) (lf 8855473093253559795784) (lf 14228717700) (lf 14228717700)) (node (lf 6913040425) (lf 1071986461069115404) (lf 6913040425) (lf 6913040425))) (node (node (lf 84628054252200188107210772) (lf 3277079) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783085) (lf 1144050654123114616) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 103366105989132) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332299202606) (lf 90165859713060) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 121508719763613) (lf 3244369) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543145) (lf 9298239962830412316700) (lf 4362543145) (lf 4362543145)) (node (lf 103971162662587912732344344) (lf 140749501890640) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8389566565))) (node (node (node (lf 13355786375) (lf 9445872513900345131228) (lf 13355786375) (lf 13355786375)) (node (lf 125905424130181) (lf 783712106397941788) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592303) (lf 8855301945472603127860) (lf 4362592303) (lf 4362592303)) (node (lf 53332555800609) (lf 90165859352588) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 46731190542357) (lf 141304224686305) (lf 46731190542357) (lf 46731190542357)) (node (lf 59927477755949) (lf 1008905281906409524) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035945575865442438) (lf 8855473100950141190230) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8120770601) (lf 891794095449096212) (lf 8120770601) (lf 8120770601))) (node (node (lf 32437673631771) (lf 3227941) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 8265096191712208519192) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 122052099334156) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 1153018270220681264) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521357615255) (lf 3211615) (lf 88521357615255) (lf 88521357615255)) (node (lf 9150449853405299277976) (lf 9150485872852442087464) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853147) (lf 5903624711100845686792) (lf 14832853147) (lf 14832853147)) (lf 974951))) (node (node (node (lf 900803497552822404) (lf 141304358985951) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15503532199) (lf 1144000076588236828) (lf 15503532199) (lf 15503532199)) (node (lf 17114325151) (lf 9298239976024551850036) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 103359462211596) (lf 15369789603) (lf 15369789603))) (node (node (lf 117110136316053) (lf 3260675) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 1080969473014235200) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 9150666050922397696102) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 84668301574170) (lf 16040943843) (lf 16040943843))) (node (node (lf 8043618171440365453450) (lf 3424565) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 134702591025301) (lf 6641602571436743295004) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721031) (lf 98416626106394) (lf 52232775721031) (lf 52232775721031)) (node (lf 8657969233) (lf 120952453791824) (lf 8657969233) (lf 8657969233))) (node (node (lf 2214830105) (lf 3211631) (lf 2214830105) (lf 2214830105)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 105181121517887267174711324) (lf 891787498916200456) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 2056315))))) (node (node (node (node (node (lf 155653) (lf 17114833147) (lf 155653) (lf 155653)) (node (lf 4362346521) (lf 3342703) (lf 4362346521) (lf 4362346521)) (node (lf 33539064504365) (lf 8855247897879028072492) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218709) (lf 1062924286098538504) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 1269899) (lf 140203773386943) (lf 1269899) (lf 1269899)) (node (lf 15503515783) (lf 810734803673841694) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241712) (lf 9298167921729048674362) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693667) (lf 1071960072789655564) (lf 7315693667) (lf 7315693667))) (node (node (lf 7822230218758660702340) (lf 3547567) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516143) (lf 1026930675532202056) (lf 516143) (lf 516143)) (node (lf 12175328519692063703106) (lf 74770213339144) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 68726792429613) (lf 1153006175592775706) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 51129505521691) (lf 3424567) (lf 51129505521691) (lf 51129505521691)) (node (lf 9002857885867424759972) (lf 8855211860285916020764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 990890335050367008) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419363505) (lf 999920069864292432) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1335431) (lf 70926889492573) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079192) (lf 3441021) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 95509714830349899919622172) (lf 8855401020266358947884) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424395685918) (lf 720660604922314764) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 270345) (lf 70927023611969) (lf 270345) (lf 270345)) (node (lf 828759099802173604) (lf 1080956278874701864) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197695649) (lf 9298276011418640646208) (lf 141300197695649) (lf 141300197695649)) (node (lf 6912794663) (lf 122052099637260) (lf 6912794663) (lf 6912794663))) (node (node (lf 14429642887) (lf 3260687) (lf 14429642887) (lf 14429642887)) (node (lf 4362477615) (lf 1144037459983581280) (lf 4362477615) (lf 4362477615)) (node (lf 6376005711) (lf 135800021008396) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598572) (lf 999887084515360800) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 85835946946058649289785356) (lf 3260743) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564839) (lf 8855274910680699322396) (lf 1564839) (lf 1564839)) (node (lf 66526426882073) (lf 120952453726259) (lf 66526426882073) (lf 66526426882073)) (lf 2056403))) (node (node (node (lf 1351813) (lf 139105067049149) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 864774700667502616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103915996946589) (lf 8855401021365870575662) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051161) (lf 87966299193356) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 14161191059) (lf 141304359002337) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 837765197531136046) (lf 4094042157) (lf 4094042157)) (node (lf 56630687899719) (lf 8265105231896812109908) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016361) (lf 8117261028144852451348) (lf 8121016361) (lf 8121016361))) (node (node (lf 84122774184073) (lf 3490073) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 8264852997332330070040) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223433) (lf 135802974158860) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735783) (lf 1153011673150914596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 990895282651873428) (lf 3211609) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8120639513) (lf 9150593953745941037086) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 738665108095467528) (lf 1794139) (lf 1794139)) (lf 16712114405))) (node (node (node (lf 1677795335) (lf 9445872510601273245884) (lf 1677795335) (lf 1677795335)) (node (lf 8412490009117514285188) (lf 864776899690758172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 9150485879449511854132) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 1153011673150554124) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 83418980840616371656237074) (lf 141303956119745) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 59927477723149) (lf 864793392365174842) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933166964745) (lf 9150612004428334268512) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 1071938082557263892) (lf 1925227) (lf 1925227))) (node (node (lf 50031738740763) (lf 3424553) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 9150548914451132366872) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 135805524606988) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946257) (lf 990895278289190972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122606218076311) (lf 3195235) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341787) (lf 8855401018067335692328) (lf 4228341787) (lf 4228341787)) (node (lf 16846119067) (lf 6051252706886319079432) (lf 16846119067) (lf 16846119067)) (lf 2023639)))) (node (node (node (node (lf 286727) (lf 17114816747) (lf 286727) (lf 286727)) (node (lf 123705863954589) (lf 3424627) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860077) (lf 8855274919476792344620) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520916) (lf 720657306387382284) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 5167620109) (lf 9445881518900173848766) (lf 5167620109) (lf 5167620109)) (node (lf 3288670245) (lf 1026907585788018718) (lf 3288670245) (lf 3288670245)) (node (lf 96718788228420168508112928) (lf 9298276008120105762874) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7852564517) (lf 990900775847247884) (lf 7852564517) (lf 7852564517))) (node (node (lf 1677910035) (lf 3227913) (lf 1677910035) (lf 1677910035)) (node (lf 131403519221927) (lf 1026937272601968724) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 720650715156185096) (lf 1925339) (lf 1925339)) (node (lf 110016824881924623630434348) (lf 6936768493214165762080) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 33537051025421) (lf 3277117) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 6862999529118679597084) (lf 516153) (lf 516153)) (node (lf 1108003719927611542) (lf 98418102501424) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753663541424) (lf 1062971565098647632) (lf 140753663541424) (lf 140753663541424)))) (node (node (node (lf 729663413244969092) (lf 68727329366077) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 319523) (lf 3408255) (lf 319523) (lf 319523)) (node (lf 139101174472891) (lf 9371954890327439704108) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025195679) (lf 891797393312530444) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 663585) (lf 70926889525345) (lf 663585) (lf 663585)) (node (lf 3959791651) (lf 810742500255236140) (lf 3959791651) (lf 3959791651)) (node (lf 9445602264933327044768) (lf 8855401035659521736776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720846534) (lf 999920069864292364) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 48929945346057) (lf 3457297) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362477613) (lf 1135032459752079460) (lf 4362477613) (lf 4362477613)) (node (lf 7449731143) (lf 135800423710732) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 8781641058972081029152) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 103914654638235) (lf 3195211) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023591) (lf 7896161312436369653788) (lf 2023591) (lf 2023591)) (node (lf 48933972287513) (lf 122057803939920) (lf 48933972287513) (lf 48933972287513)) (lf 1728691))) (node (node (node (lf 4764803079) (lf 141304224653533) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044227608580) (lf 1116976278525206552) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7084401006900703232156) (lf 7084387492795500675124) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690018385) (lf 1062937480237678604) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7748434236364146507923) (lf 141304358969537) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3020201997) (lf 1080959577409585198) (lf 3020201997) (lf 3020201997)) (node (lf 98531217821735768159698950) (lf 9150666041026793046100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584129065) (lf 720657309608706068) (lf 7584129065) (lf 7584129065))) (node (node (lf 101715094446217) (lf 3244315) (lf 101715094446217) (lf 101715094446217)) (node (lf 864788446912544936) (lf 8855211858086892765208) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107619411) (lf 16576544780) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735727) (lf 8117414165925346115632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52229017165847) (lf 3178845) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622837) (lf 8855211866882985787432) (lf 16711622837) (lf 16711622837)) (node (lf 8255168603) (lf 74772159496200) (lf 8255168603) (lf 8255168603)) (lf 16980549845))) (node (node (node (lf 92919001325703) (lf 69826438225983) (lf 92919001325703) (lf 92919001325703)) (node (lf 1368103) (lf 1008892087766876188) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 9150548929844295155764) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 96762929217548) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 99516071190675) (lf 9482770506747171569856) (lf 99516071190675) (lf 99516071190675)) (node (lf 130304812916909) (lf 1080966174479351866) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286921) (lf 9298276029010826690656) (lf 5973286921) (lf 5973286921)) (node (lf 893035) (lf 8117288053041151606810) (lf 893035) (lf 893035))) (node (node (lf 10404369013426501156891) (lf 3260715) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 93091568025198314593337380) (lf 9150666008041444212760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482325) (lf 135805658841100) (lf 16443482325) (lf 16443482325)) (node (lf 7584210993) (lf 1153024867290447932) (lf 7584210993) (lf 7584210993))) (node (node (lf 999903581619609754) (lf 3309929) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 138001528627387) (lf 8486529186987256873000) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725987057741) (lf 8707583853505326350344) (lf 68725987057741) (lf 68725987057741)) (lf 8120901689)))) (node (node (node (node (lf 548899) (lf 16846119099) (lf 548899) (lf 548899)) (node (lf 106113677893785) (lf 3424633) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311925) (lf 9371810775139363586092) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135030266232471708) (lf 891794094777597964) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 385031) (lf 70927023841393) (lf 385031) (lf 385031)) (node (lf 89462576903014139050622984) (lf 1116979577060089886) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197744817) (lf 8855446067257749012544) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 1153030364848504844) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268893331) (lf 3195149) (lf 10268893331) (lf 10268893331)) (node (lf 130854635831471) (lf 1026938372113596502) (lf 130854635831471) (lf 130854635831471)) (node (lf 6241787981) (lf 135798813491208) (lf 6241787981) (lf 6241787981)) (node (lf 139104127639781) (lf 8191147090228696973344) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 33537319477269) (lf 3408193) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515699) (lf 8264952078723155656732) (lf 1515699) (lf 1515699)) (node (lf 48934106603593) (lf 103366106153020) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056437) (lf 1153051255569743952) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1409392645) (lf 114852675792889672658288700) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 3277185) (lf 15235080355) (lf 15235080355)) (node (lf 103916399599773) (lf 9150666019036560490540) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699579551) (lf 999883785980035084) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1204243) (lf 70926621089857) (lf 1204243) (lf 1204243)) (node (lf 7181131823) (lf 963864887586111532) (lf 7181131823) (lf 7181131823)) (node (lf 811075) (lf 8486529204579442917448) (lf 811075) (lf 811075)) (node (lf 7584145509) (lf 1062971565098647564) (lf 7584145509) (lf 7584145509))) (node (node (lf 48932092846089) (lf 3277077) (lf 48932092846089) (lf 48932092846089)) (node (lf 7583834161) (lf 1117024657037197379) (lf 7583834161) (lf 7583834161)) (node (lf 909391) (lf 98418102239244) (lf 909391) (lf 909391)) (node (lf 110621361578709332567834702) (lf 846766895268331556) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 121508719730843) (lf 3342667) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825639465) (lf 9150593952646429409308) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769369) (lf 130849266335795) (lf 66526963769369) (lf 66526963769369)) (lf 8121131109))) (node (node (node (lf 4764917767) (lf 139104664527037) (lf 4764917767) (lf 4764917767)) (node (lf 99517413531813) (lf 711654507528044572) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 9150422829054728552500) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332689952801) (lf 846766893925957644) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 46730922074131) (lf 141304224751857) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234829) (lf 837768496066019380) (lf 7315234829) (lf 7315234829)) (node (lf 963883583378350214) (lf 8855446079352376918102) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8121098313) (lf 792714903646765076) (lf 8121098313) (lf 8121098313))) (node (node (lf 828746454143238280) (lf 3391773) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1080969475564880040) (lf 9371729699350954491928) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698602707) (lf 16576610316) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017710) (lf 999895880608383024) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6375596059) (lf 3293533) (lf 6375596059) (lf 6375596059)) (node (lf 12416524441) (lf 8412616109902717845544) (lf 12416524441) (lf 12416524441)) (node (lf 14967087323) (lf 1062924286097981448) (lf 14967087323) (lf 14967087323)) (lf 16443416757))) (node (node (node (lf 110511187370117) (lf 115457138711701987074490430) (lf 110511187370117) (lf 110511187370117)) (node (lf 11342766243) (lf 1116978478823964700) (lf 11342766243) (lf 11342766243)) (node (lf 17114325179) (lf 8855464075059188760628) (lf 17114325179) (lf 17114325179)) (node (lf 106993846205060452603936802) (lf 1071953475719790604) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 99516339658901) (lf 3162371) (lf 99516339658901) (lf 99516339658901)) (node (lf 129754989985965) (lf 954868683447631936) (lf 129754989985965) (lf 129754989985965)) (node (lf 630851) (lf 9150666049822886068324) (lf 630851) (lf 630851)) (node (lf 16040960235) (lf 846761397710192666) (lf 16040960235) (lf 16040960235))) (node (node (lf 6862900449933387776138) (lf 3178801) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916265447589) (lf 6641584557038233780252) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364884) (lf 98416223453204) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584194609) (lf 1062958370958999622) (lf 7584194609) (lf 7584194609))) (node (node (lf 2214846493) (lf 3260781) (lf 2214846493) (lf 2214846493)) (node (lf 9224227824150620029082) (lf 9150620980841263448104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105180088500219139439820828) (lf 792708306576998408) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 1153058410315284664)))) (node (node (node (node (lf 1204357) (lf 68727732019293) (lf 1204357) (lf 1204357)) (node (lf 864779649745649816) (lf 3187075) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 33538661785629) (lf 8265096202707324796972) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 999880487445102604) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 106505) (lf 70927023808609) (lf 106505) (lf 106505)) (node (lf 101716705222821) (lf 783718703467708456) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557105825) (lf 9150611986836148224064) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449927779) (lf 129749620490252) (lf 7449927779) (lf 7449927779))) (node (node (lf 10671546515) (lf 3326221) (lf 10671546515) (lf 10671546515)) (node (lf 3288719405) (lf 1117015862219309152) (lf 3288719405) (lf 3288719405)) (node (lf 6241755149) (lf 135799618306060) (lf 6241755149) (lf 6241755149)) (node (lf 139104127590573) (lf 8781496943784004911136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537050976269) (lf 3547567) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023609) (lf 9150395794262824747036) (lf 2023609) (lf 2023609)) (node (lf 66526963769431) (lf 135802974240838) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 1153043558988234840) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074084997) (lf 141304224768221) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 702645114081869848) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472885) (lf 9372062976718496792620) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161129118) (lf 738678302235164684) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1812127763) (lf 116061638510494949099438144) (lf 1812127763) (lf 1812127763)) (node (lf 1342130966965354530) (lf 1116987274916986924) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15302459524) (lf 9150620998433449492552) (lf 15302459524) (lf 15302459524)) (node (lf 8121098343) (lf 1153051255569743884) (lf 8121098343) (lf 8121098343))) (node (node (lf 84628054252196339615170568) (lf 3326231) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849709) (lf 1144052853146370172) (lf 132503030849709) (lf 132503030849709)) (node (lf 130856783569094) (lf 135802302988300) (lf 130856783569094) (lf 130856783569094)) (node (lf 110621361574202983892762670) (lf 990882084149657636) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 121508719730837) (lf 3260753) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362543129) (lf 9298275991627431346204) (lf 4362543129) (lf 4362543129)) (node (lf 103972048137830297584173080) (lf 140754065293392) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 8389566549))) (node (node (node (lf 13355901063) (lf 9445872513900345131196) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 783712101566103580) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 9298023803242437673012) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 990882084149297164) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 46732801155093) (lf 141304224686273) (lf 46732801155093) (lf 46732801155093)) (node (lf 59926672416781) (lf 1026919680415924276) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 9150666042126304673878) (lf 1646665) (lf 1646665)) (node (lf 13282196226605658701896) (lf 81369766690836) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 32437539397651) (lf 3260709) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482931) (lf 9150539907251877609496) (lf 1482931) (lf 1482931)) (node (lf 51133264076883) (lf 122057803939852) (lf 51133264076883) (lf 51133264076883)) (node (lf 9372022478413690945710) (lf 990888681219489840) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014166282395) (lf 3277151) (lf 105014166282395) (lf 105014166282395)) (node (lf 1531963) (lf 7896161319033439420456) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 666607517010395144) (lf 14967070931) (lf 14967070931)) (lf 974935))) (node (node (node (lf 900812293645844612) (lf 141304358887647) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11745419427) (lf 756691608145297438) (lf 11745419427) (lf 11745419427)) (node (lf 1581121) (lf 9298276004821570879540) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 103359999082508) (lf 15772475619) (lf 15772475619))) (node (node (lf 117110136348821) (lf 3293443) (lf 117110136348821) (lf 117110136348821)) (node (lf 401455) (lf 1080969471201927232) (lf 401455) (lf 401455)) (node (lf 876623) (lf 9298276037806919712880) (lf 876623) (lf 876623)) (node (lf 16846282987) (lf 990876586591518746) (lf 16846282987) (lf 16846282987))) (node (node (lf 8043618172539877081226) (lf 3506485) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103915996881045) (lf 6862963500321660567580) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 84670381948954) (lf 52232775720983) (lf 52232775720983)) (node (lf 8657969201) (lf 122052099637328) (lf 8657969201) (lf 8657969201))) (node (node (lf 35736342732825) (lf 3244399) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026805) (lf 9150368781461153497132) (lf 35738222026805) (lf 35738222026805)) (node (lf 105181121531399715324264476) (lf 8781541966586139164680) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 8523849851))))) (node (node (node (node (node (lf 286725) (lf 16980599019) (lf 286725) (lf 286725)) (node (lf 6510092321) (lf 3482023) (lf 6510092321) (lf 6510092321)) (node (lf 33539064504349) (lf 9297969755648862617644) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 1071931485487497224) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 1946263557) (lf 9445881521099734106334) (lf 1946263557) (lf 1946263557)) (node (lf 8486285992611741450374) (lf 837756401438113822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241696) (lf 9150620990736868098106) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778806309) (lf 1153024867290284044) (lf 6778806309) (lf 6778806309))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 909359) (lf 1080973869248479299) (lf 909359) (lf 909359)) (node (lf 1794255) (lf 98415417589768) (lf 1794255) (lf 1794255)) (node (lf 110016824881924623630630988) (lf 8191345245313766752282) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 15944730714125) (lf 3522871) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002857885867424759956) (lf 9297933718055750565916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 806241101328810020) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347121) (lf 1062970465587003472) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1204363) (lf 70926889492541) (lf 1204363) (lf 1204363)) (node (lf 1008911880453062808) (lf 3539325) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 95509714830349899516968988) (lf 9150548925446248644652) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658223678075989245982) (lf 738675003700232204) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 401417) (lf 70926889590897) (lf 401417) (lf 401417)) (node (lf 828755251310133384) (lf 1116985075893731368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 141300197630113) (lf 9372062987713613070400) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 129749620555788) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7895918115861830975622) (lf 3293455) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7583703087) (lf 1035953267949748324) (lf 7583703087) (lf 7583703087)) (node (lf 7449747535) (lf 87964353036300) (lf 7449747535) (lf 7449747535)) (node (lf 1135039063399366828) (lf 1062937480238071840) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 85837127663781805736280076) (lf 3293511) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564823) (lf 7896107269240841109532) (lf 1564823) (lf 1564823)) (node (lf 53332287332425) (lf 120958292295760) (lf 53332287332425) (lf 53332287332425)) (lf 2056371))) (node (node (node (lf 1105927) (lf 141304224719085) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 1008889888743620632) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100905971885) (lf 9150593962542034059310) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051153) (lf 87966836064268) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 10403111059) (lf 141304359002305) (lf 10403111059) (lf 10403111059)) (node (lf 3288702989) (lf 864786795295408174) (lf 3288702989) (lf 3288702989)) (node (lf 98531217821735768226848834) (lf 8855401042256591503444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912811049) (lf 6493974571253223391252) (lf 6912811049) (lf 6912811049))) (node (node (lf 88520954929289) (lf 3522841) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 9150296712871999160344) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965257) (lf 5369126924) (lf 7583965257) (lf 7583965257)) (node (lf 132507192058063) (lf 1062939679261392932) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302559) (lf 3227993) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 9150666011339979096094) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 792708304429219848) (lf 6376104027) (lf 6376104027)) (lf 16712114389))) (node (node (node (lf 1677795333) (lf 2089087) (lf 1677795333) (lf 1677795333)) (node (lf 8412526037914533249156) (lf 864776894858919964) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 7896161325630509187124) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 846773490995822604) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 83418980840614172431630340) (lf 141303419248833) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 90673421238059478307602444) (lf 900822189384204346) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528713) (lf 9150666047623862812768) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 1153002877057892372) (lf 7449976939) (lf 7449976939))) (node (node (lf 50031738707987) (lf 3162411) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286629) (lf 9371909843336049639448) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832804051) (lf 130849266098188) (lf 14832804051) (lf 14832804051)) (node (lf 62129856946225) (lf 999902477678149692) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 855771900802187414) (lf 3178857) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8254873627) (lf 9150548923247225389096) (lf 8254873627) (lf 8254873627)) (node (lf 1810525) (lf 6493974564656153624584) (lf 1810525) (lf 1810525)) (lf 2039929)))) (node (node (node (node (lf 548871) (lf 17114816731) (lf 548871) (lf 548871)) (node (lf 106113677910169) (lf 3539315) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860061) (lf 8265006130714777223212) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008927827197329564) (lf 738671705165299724) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 5167751181) (lf 9408965512754617893054) (lf 5167751181) (lf 5167751181)) (node (lf 3825541157) (lf 1080950781316562974) (lf 3825541157) (lf 3825541157)) (node (lf 106115691421873) (lf 8486403099391829803072) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676963) (lf 999907975236206604) (lf 15906676963) (lf 15906676963))) (node (node (lf 2080579607) (lf 3260681) (lf 2080579607) (lf 2080579607)) (node (lf 131404458762415) (lf 1117009265149542484) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794187) (lf 74772159815688) (lf 1794187) (lf 1794187)) (node (lf 110016824868412175078228012) (lf 792721500716531744) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 51129237069837) (lf 3326269) (lf 51129237069837) (lf 51129237069837)) (node (lf 466967) (lf 7084360458003596869660) (lf 466967) (lf 466967)) (node (lf 1108007568553853078) (lf 135801497845808) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753663525040) (lf 1071978764487606352) (lf 140753663525040) (lf 140753663525040)))) (node (node (node (lf 1089541) (lf 68727329235005) (lf 1089541) (lf 1089541)) (node (lf 811043) (lf 3441023) (lf 811043) (lf 811043)) (node (lf 103916399665325) (lf 8855464070661142249516) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025162911) (lf 84667764260876) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 663601) (lf 70926889525313) (lf 663601) (lf 663601)) (node (lf 7181017123) (lf 837764098019508268) (lf 7181017123) (lf 7181017123)) (node (lf 9445602263833815416992) (lf 9150548940839411433544) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846502) (lf 1062970465587003404) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 48930482233365) (lf 3178773) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362477609) (lf 1144039659006836836) (lf 4362477609) (lf 4362477609)) (node (lf 647239) (lf 98417296834572) (lf 647239) (lf 647239)) (node (lf 69826572574767) (lf 792723699739787300) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 121506840682651) (lf 3244363) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023575) (lf 8855392004271011168284) (lf 2023575) (lf 2023575)) (node (lf 66526426865689) (lf 135804584968272) (lf 66526426865689) (lf 66526426865689)) (lf 9224480056518695862450))) (node (node (node (lf 188423) (lf 141304224653501) (lf 188423) (lf 188423)) (node (lf 125905424130211) (lf 1134990678310223896) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 7896044232040197341236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329689) (lf 1071944679626637324) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 1220629) (lf 141304358904033) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 1116988374428614702) (lf 7315234853) (lf 7315234853)) (node (lf 127008023060679) (lf 9298276022413756923988) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121000009) (lf 8117288049742616723476) (lf 8121000009) (lf 8121000009))) (node (node (lf 101715631349897) (lf 3277083) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497320616) (lf 9150359763266782461976) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150867) (lf 5905997836) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 891809488611885104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6375612447) (lf 3195229) (lf 6375612447) (lf 6375612447)) (node (lf 12953526441) (lf 9150368779262130241576) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 74772696367112) (lf 6376087579) (lf 6376087579)) (lf 16980549813))) (node (node (node (lf 110511187370119) (lf 115457138711704186634747998) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154452519) (lf 1026906486276390940) (lf 3154452519) (lf 3154452519)) (node (lf 17114341567) (lf 8855446060660679245876) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095008) (lf 990888681219162124) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 117108257235091) (lf 9482770506746634698944) (lf 117108257235091) (lf 117108257235091)) (node (lf 130304812884133) (lf 1116994971498381370) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512009) (lf 9372063005305799114848) (lf 13490512009) (lf 13490512009)) (node (lf 909419) (lf 9445453626350655242266) (lf 909419) (lf 909419))) (node (node (lf 10404369013426366930962) (lf 3309867) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 93091568025198314593337364) (lf 9298275989428408090648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832803989) (lf 140749501890572) (lf 14832803989) (lf 14832803989)) (node (lf 70926084202577) (lf 108857557385286) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 999903581619609750) (lf 3178861) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 138001394393243) (lf 8855464068462118993960) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 6936714436824497684488) (lf 68725987057693) (lf 68725987057693)) (lf 113643749955258445950812216)))) (node (node (node (node (lf 9518817198302440767492) (lf 9372081034554964132026) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938201) (lf 3449251) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221912093) (lf 8486403088396713525292) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 81369229328396) (lf 1826911) (lf 1826911))) (node (node (lf 385055) (lf 70927023841377) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 1134993976845107230) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744801) (lf 9150593972437638709312) (lf 141300197744801) (lf 141300197744801)) (node (lf 16443547813) (lf 5906235404) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671562903) (lf 3244301) (lf 10671562903) (lf 10671562903)) (node (lf 130854635823270) (lf 1026943869671735392) (lf 130854635823270) (lf 130854635823270)) (node (lf 7315529805) (lf 81367283171340) (lf 7315529805) (lf 7315529805)) (node (lf 139104396091621) (lf 8707655924293503942688) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51129505521685) (lf 3440961) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564857) (lf 8412526031313100505116) (lf 1564857) (lf 1564857)) (node (lf 66526426882133) (lf 103362079621180) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 1153052355081388112) (lf 2007267) (lf 2007267)))) (node (node (node (lf 2483134469) (lf 114852675792889672121417788) (lf 2483134469) (lf 2483134469)) (node (lf 1017911383462019235) (lf 3309953) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021037) (lf 9298239971626505338924) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194702) (lf 1062934181702746124) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1543675923) (lf 70926620958785) (lf 1543675923) (lf 1543675923)) (node (lf 1342104577880981538) (lf 1008900883859898412) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15369674953) (lf 8855464086054305038408) (lf 15369674953) (lf 15369674953)) (node (lf 8121016421) (lf 1071978764487606284) (lf 8121016421) (lf 8121016421))) (node (node (lf 84626873552489231146975240) (lf 3293461) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91882494649641645491191848) (lf 1135039056821846128) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14966972615) (lf 96765009592332) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 8781496945983028166692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 103914654638229) (lf 3178833) (lf 103914654638229) (lf 103914654638229)) (node (lf 3825639449) (lf 9298167905236374257692) (lf 3825639449) (lf 3825639449)) (node (lf 66526426767385) (lf 130853897093200) (lf 66526426767385) (lf 66526426767385)) (lf 8121131093))) (node (node (node (lf 10134560903) (lf 139104664395965) (lf 10134560903) (lf 10134560903)) (node (lf 125905692598437) (lf 756690508633669660) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 7896071253637961613364) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555800657) (lf 891802890870751244) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 29139004465171) (lf 141304224751841) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538393350181) (lf 837768491234181172) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035941177416278150) (lf 9150593984532266614870) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121098281) (lf 846758099175309332) (lf 8121098281) (lf 8121098281))) (node (node (lf 828750302635278472) (lf 3178789) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080969475564863656) (lf 9150485864056349065240) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430134419) (lf 120958292295692) (lf 14430134419) (lf 14430134419)) (node (lf 8855513644349823500462) (lf 1062946276331094064) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (node (lf 16711622825) (lf 8486403086197690269736) (lf 16711622825) (lf 16711622825)) (node (lf 14832853203) (lf 1071931485486940168) (lf 14832853203) (lf 14832853203)) (lf 991351))) (node (node (node (lf 110512261243017) (lf 115457101795695841518534718) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745435815) (lf 1116978477548462108) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 9150620987438333214772) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 1153018270220419084) (lf 15504023779) (lf 15504023779))) (node (node (lf 117108525703317) (lf 3195139) (lf 117108525703317) (lf 117108525703317)) (node (lf 129754989961380) (lf 1008911878976176192) (lf 129754989961380) (lf 129754989961380)) (node (lf 745549) (lf 9298240002412830916708) (lf 745549) (lf 745549)) (node (lf 15906726115) (lf 8117414153830718210074) (lf 15906726115) (lf 15906726115))) (node (node (lf 8043492070650799079562) (lf 3375413) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916265447573) (lf 7895963154052764991516) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 135799618797588) (lf 1761367) (lf 1761367)) (node (lf 70926084186193) (lf 1071965570347958342) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 4362346527) (lf 3309933) (lf 4362346527) (lf 4362346527)) (node (lf 1126003273486450842) (lf 9150666016837537234984) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105181121531399715726983196) (lf 846751502105542664) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 136905708437688)))) (node (node (node (node (lf 1335429) (lf 68727732019261) (lf 1335429) (lf 1335429)) (node (lf 1008894837821505688) (lf 3219847) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723570810909) (lf 8855392013067104190508) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 1062930883167813644) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 270349) (lf 70927023808577) (lf 270349) (lf 270349)) (node (lf 97318121808009) (lf 837761898996252712) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728433) (lf 9150666030031676768320) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913024071) (lf 130849266335756) (lf 6913024071) (lf 6913024071))) (node (node (lf 14429642899) (lf 3162383) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688749) (lf 1117015860944044099) (lf 62125695688749) (lf 62125695688749)) (node (lf 7315496973) (lf 84665818103820) (lf 7315496973) (lf 7315496973)) (node (lf 1135039063399416036) (lf 891800692518862880) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 51129237020685) (lf 3162439) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564851) (lf 9297969746852769595420) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 108863664357446) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023651) (lf 9445732885811436437596) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1122437) (lf 141304224768189) (lf 1122437) (lf 1122437)) (node (lf 55528357437477) (lf 711652313336627224) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557073053) (lf 9372080991117006307372) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918370892693662) (lf 792721498568917004) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 5570256915) (lf 116061638501487749844697152) (lf 5570256915) (lf 5570256915)) (node (lf 1342130966965370914) (lf 1116987273641484332) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 125358554284164) (lf 9150666034429723279432) (lf 125358554284164) (lf 125358554284164)) (node (lf 7584145481) (lf 1153052355081388044) (lf 7584145481) (lf 7584145481))) (node (node (lf 84628054252200188107210760) (lf 3375385) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751783081) (lf 6346382606463792283672) (lf 106114751783081) (lf 106114751783081)) (node (lf 7583965263) (lf 108856349188108) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090855) (lf 999889283538616356) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 846764701413228692) (lf 3293521) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8120705081) (lf 6862963501421172195358) (lf 8120705081) (lf 8120705081)) (node (lf 103972048106303450790821912) (lf 666607512983797768) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 8389566517))) (node (node (node (lf 13356032135) (lf 9445872513900345000124) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436549) (lf 810733704162213916) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 7896107282434980642868) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313249) (lf 999889283538255884) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 46732801187861) (lf 141304224555201) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538124849165) (lf 1080962875944468532) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852103) (lf 9298239994716249522262) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160192310947151912) (lf 990873288056635412) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 50029725442067) (lf 3309861) (lf 50029725442067) (lf 50029725442067)) (node (lf 1532083) (lf 9371900836136794882072) (lf 1532083) (lf 1532083)) (node (lf 48933972369429) (lf 122053777408012) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 8191345257408394657840) (lf 1974385) (lf 1974385))) (node (node (lf 122606352326811) (lf 3318163) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228358203) (lf 8265096200508301541416) (lf 4228358203) (lf 4228358203)) (node (lf 16846151899) (lf 666607517547266056) (lf 16846151899) (lf 16846151899)) (lf 2040055))) (node (node (node (lf 7379454317793297612932) (lf 141304358887615) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15503515811) (lf 774706006654812190) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567473) (lf 8265006138411358617658) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 990895278289027084) (lf 15504007331) (lf 15504007331))) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 1116998270033264704) (lf 7449485359) (lf 7449485359)) (node (lf 745539) (lf 9372063014101892137072) (lf 745539) (lf 745539)) (node (lf 1941613) (lf 999883785980477466) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 3522869) (lf 1286173) (lf 1286173)) (node (lf 134702859460773) (lf 7084324429206577840156) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 135800021450778) (lf 48934106488855) (lf 48934106488855)) (node (lf 7583965233) (lf 129749620555856) (lf 7583965233) (lf 7583965233))) (node (node (lf 4362346525) (lf 3260783) (lf 4362346525) (lf 4362346525)) (node (lf 35738222026797) (lf 6862999537914772619308) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890978005) (lf 74772696924168) (lf 123709890978005) (lf 123709890978005)) (lf 8389615675))))) (node (node (node (node (node (lf 548869) (lf 16980599003) (lf 548869) (lf 548869)) (node (lf 88521357631641) (lf 3359091) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860085) (lf 7084387488397454164012) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 1152996279988125704) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 3020005381) (lf 9445881521099734106302) (lf 3020005381) (lf 3020005381)) (node (lf 1384489) (lf 864777999202385950) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288176160) (lf 9150666026733141884986) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852630117) (lf 108857020432396) (lf 7852630117) (lf 7852630117))) (node (node (lf 7822230220957885309060) (lf 3178761) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 1117002668079775816) (lf 7449468967) (lf 7449468967)) (node (lf 1925327) (lf 74774776741896) (lf 1925327) (lf 1925327)) (node (lf 110016824881924623630630956) (lf 738678305187987488) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 33537051025429) (lf 3359035) (lf 33537051025429) (lf 33537051025429)) (node (lf 9002839869819446395028) (lf 7895990175650529263644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 98417297195044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753663541484) (lf 1071977664975962192) (lf 140753663541484) (lf 140753663541484)))) (node (node (node (lf 1335435) (lf 70926889361469) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 8855446056262632734764) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025195735) (lf 792718200033984524) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 663561) (lf 70926889590881) (lf 663561) (lf 663561)) (node (lf 828759099802173576) (lf 1134999474403246120) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602264933595545776) (lf 9372081002112122585152) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526567) (lf 130849266401292) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1253401) (lf 3326223) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 1080989264223535204) (lf 3288703017) (lf 3288703017)) (node (lf 663631) (lf 98417028366348) (lf 663631) (lf 663631)) (node (lf 1957999) (lf 1071944679627030560) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663781805736230924) (lf 3342663) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2023615) (lf 8265042150715703230492) (lf 2023615) (lf 2023615)) (node (lf 66526963769429) (lf 120954265763920) (lf 66526963769429) (lf 66526963769429)) (lf 1859795))) (node (node (node (lf 73735) (lf 141304224719069) (lf 73735) (lf 73735)) (node (lf 88255274378863047984037892) (lf 1026904287253135384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971869) (lf 9150666020136072118318) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329693) (lf 990879885126008844) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 14161207443) (lf 141304358969585) (lf 14161207443) (lf 14161207443)) (node (lf 7315267629) (lf 1008901983371526190) (lf 7315267629) (lf 7315267629)) (node (lf 98530627489893313900199942) (lf 9150548947436481200212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098341) (lf 6936696429023057936404) (lf 8121098341) (lf 8121098341))) (node (node (lf 88520954912905) (lf 3162395) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607917) (lf 7822194189957278826520) (lf 132504104607917) (lf 132504104607917)) (node (lf 7584096337) (lf 12013142028) (lf 7584096337) (lf 7584096337)) (node (lf 132507192058031) (lf 846773492338098224) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214846491) (lf 3277145) (lf 2214846491) (lf 2214846491)) (node (lf 12416622761) (lf 9298275992726942973982) (lf 12416622761) (lf 12416622761)) (node (lf 8255152219) (lf 846751500762972168) (lf 8255152219) (lf 8255152219)) (lf 16712114357))) (node (node (node (lf 2751668233) (lf 70927023726687) (lf 2751668233) (lf 2751668233)) (node (lf 8412526040113556504708) (lf 900805696709787676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575611) (lf 8265105214304626065460) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490593) (lf 891809487940616204) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 83418980840616371454885892) (lf 9482770506747171700960) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915728511141) (lf 1008908580441292858) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 9298240000213807661152) (lf 5973352521) (lf 5973352521)) (node (lf 7315742819) (lf 6936696432321592819738) (lf 7315742819) (lf 7315742819))) (node (node (lf 10404224882845128286226) (lf 3195179) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 9150593950447406153752) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785941) (lf 130853897093132) (lf 121510330785941) (lf 121510330785941)) (node (lf 8657969263) (lf 1062952873400860732) (lf 8657969263) (lf 8657969263))) (node (node (lf 999887088878043286) (lf 3211625) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 94905178124558541550665754) (lf 8855446054063609479208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 6936696422425988169736) (lf 68725987057749) (lf 68725987057749)) (lf 8121131097)))) (node (node (node (node (lf 286739) (lf 17114816699) (lf 286739) (lf 286739)) (node (lf 123705863954585) (lf 3252619) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221977645) (lf 9150449846254446313516) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135030266232520860) (lf 792714901499052044) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 9887797121271134789636) (lf 2105473) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 2751766537) (lf 1080950779504255006) (lf 2751766537) (lf 2751766537)) (node (lf 106115691421857) (lf 8855401031261475225664) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789605) (lf 1062958370958917644) (lf 15369789605) (lf 15369789605))) (node (node (lf 5838675991) (lf 3293449) (lf 5838675991) (lf 5838675991)) (node (lf 104465417232550) (lf 1117009263874179139) (lf 104465417232550) (lf 104465417232550)) (node (lf 1925259) (lf 98415418146824) (lf 1925259) (lf 1925259)) (node (lf 110016824881924623227781164) (lf 792721501253402656) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 51131384569883) (lf 3350935) (lf 51131384569883) (lf 51131384569883)) (node (lf 516119) (lf 7379508363183486566428) (lf 516119) (lf 516119)) (node (lf 9076798001593970114710) (lf 1062947930162167856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 1153043558988234832) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1409359877) (lf 68726792364093) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 9150611975841031946284) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862863) (lf 84668301131788) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 5436088333) (lf 70926889394241) (lf 5436088333) (lf 5436088333)) (node (lf 7181131821) (lf 864785695783780396) (lf 7181131821) (lf 7181131821)) (node (lf 581699) (lf 8855446071655795523656) (lf 581699) (lf 581699)) (node (lf 1108012517094375590) (lf 1071977664975962124) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 48929945329673) (lf 3195157) (lf 48929945329673) (lf 48929945329673)) (node (lf 62126769446953) (lf 1080990363735162982) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449862223) (lf 135800692178956) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324271) (lf 8707655926492527198244) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 103914386186389) (lf 3260747) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361316282518) (lf 8486466129995403804700) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526963769417) (lf 129754385449040) (lf 66526963769417) (lf 66526963769417)) (lf 2007157))) (node (node (node (lf 319495) (lf 141304224522429) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 1143997877564981272) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697948) (lf 8264979113515059462196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690018337) (lf 1153009474127265804) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 15944596496403) (lf 141304358904001) (lf 15944596496403) (lf 15944596496403)) (node (lf 4094009357) (lf 1116988373153112110) (lf 4094009357) (lf 4094009357)) (node (lf 118210990497927) (lf 8412724221582542372950) (lf 118210990497927) (lf 118210990497927)) (node (lf 8120999977) (lf 8707583860102396117012) (lf 8120999977) (lf 8120999977))) (node (node (lf 720660063086346376) (lf 3293467) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1080961229026328744) (lf 7895990173451506008088) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698586323) (lf 12013207564) (lf 14698586323) (lf 14698586323)) (node (lf 131407143362735) (lf 96762929479728) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 2080595991) (lf 3244381) (lf 2080595991) (lf 2080595991)) (node (lf 12953526425) (lf 9150395800859894513704) (lf 12953526425) (lf 12953526425)) (node (lf 6107586587) (lf 990866690986311688) (lf 6107586587) (lf 6107586587)) (lf 16443547861))) (node (node (node (lf 110512261111943) (lf 115457138711704186634747966) (lf 110512261111943) (lf 110512261111943)) (node (lf 6912548903) (lf 1035913685531148316) (lf 6912548903) (lf 6912548903)) (node (lf 12819325103) (lf 9150593965840568942644) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668512) (lf 999895880608120844) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 117108525670547) (lf 9482770504547611443392) (lf 117108525670547) (lf 117108525670547)) (node (lf 103365905588388) (lf 1135009370007896122) (lf 103365905588388) (lf 103365905588388)) (node (lf 13490503816) (lf 8855473108646722584676) (lf 13490503816) (lf 13490503816)) (node (lf 876643) (lf 738675006653104154) (lf 876643) (lf 876643))) (node (node (lf 10404369013426501148690) (lf 3326251) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 93091568007182266614972436) (lf 9372062965723380514840) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206549) (lf 140754065293324) (lf 134705007206549) (lf 134705007206549)) (node (lf 8657969261) (lf 990900775847329862) (lf 8657969261) (lf 8657969261))) (node (node (lf 999903581552459926) (lf 3195245) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 855787295844221082) (lf 9150611973642008690728) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725718556701) (lf 738665111048454152) (lf 68725718556701) (lf 68725718556701)) (lf 140754200477940)))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 3506553) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311917) (lf 8855337969871575646252) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701911) (lf 81369766199308) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 647199) (lf 70927023841345) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 1144001176099864606) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171377) (lf 9298167925027583557696) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820260004) (lf 120952453726220) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10268893319) (lf 3260685) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 1035951068926492768) (lf 1450033) (lf 1450033)) (node (lf 5436448781) (lf 98416222961676) (lf 5436448781) (lf 5436448781)) (node (lf 132507057823917) (lf 846764696245076000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 33537319477261) (lf 3473729) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515687) (lf 8486313007608072929308) (lf 1515687) (lf 1515687)) (node (lf 48934106603545) (lf 135802303152188) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007251) (lf 999920069864292440) (lf 2007251) (lf 2007251)))) (node (node (node (lf 2483200005) (lf 114852675792886373586534460) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 85771235647516) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 9372026947921477763116) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 1071941381091704844) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1812111379) (lf 70926084087873) (lf 1812111379) (lf 1812111379)) (node (lf 1342130966160048162) (lf 1026915282369413164) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15302557896) (lf 9150611991234194735176) (lf 15302557896) (lf 15302557896)) (node (lf 6913040457) (lf 1153043558988234764) (lf 6913040457) (lf 6913040457))) (node (node (lf 84628054144109948558278664) (lf 3326229) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 97318524526761) (lf 1135043454868357240) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714439) (lf 135801497583628) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567638062) (lf 891802891542118436) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 121506840682645) (lf 3211601) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639541) (lf 9150666010240467468316) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297584173128) (lf 135805658841168) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 8121131061))) (node (node (node (lf 11208302727) (lf 139104127525053) (lf 11208302727) (lf 11208302727)) (node (lf 125906229469349) (lf 774704907143184412) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 8265006135112823734324) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313305) (lf 90165322481676) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 29139004497941) (lf 141304224751809) (lf 29139004497941) (lf 29139004497941)) (node (lf 59926672416805) (lf 900818890849321012) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789254) (lf 8855464093750886432854) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7583899689) (lf 8117414150532183326740) (lf 7583899689) (lf 7583899689))) (node (node (lf 828750302635262088) (lf 3195173) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 434227) (lf 7896161310237346398232) (lf 434227) (lf 434227)) (node (lf 981902380739747986) (lf 135804450734092) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372026984762365821102) (lf 1071953475720052784) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6375858207) (lf 3162463) (lf 6375858207) (lf 6375858207)) (node (lf 16711622809) (lf 8855337967672552390696) (lf 16711622809) (lf 16711622809)) (node (lf 16846135515) (lf 1152996279987568648) (lf 16846135515) (lf 16846135515)) (lf 1040503))) (node (node (node (lf 756688309476966532) (lf 141304358985967) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11342766215) (lf 1134992877333479452) (lf 11342766215) (lf 11342766215)) (node (lf 17114325167) (lf 9150666023434607001652) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 891816085010481164) (lf 15772459235) (lf 15772459235))) (node (node (lf 99516071190661) (lf 3227907) (lf 99516071190661) (lf 99516071190661)) (node (lf 1062952877965025444) (lf 1026926277485690944) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876621) (lf 9372063007504822370404) (lf 876621) (lf 876621)) (node (lf 16846266603) (lf 891797393983979546) (lf 16846266603) (lf 16846266603))) (node (node (lf 8043618172539944263818) (lf 3391797) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 101716973625493) (lf 6420241642551826022428) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 806232304564568090) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926084186161) (lf 1153030364848586822) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6509830175) (lf 3342701) (lf 6509830175) (lf 6509830175)) (node (lf 1126004372998078618) (lf 9298275998224501112872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105181121531399715726917660) (lf 891787498379329544) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 140754200477880)))) (node (node (node (node (lf 1138823) (lf 68727731888189) (lf 1138823) (lf 1138823)) (node (lf 8265006124671624773784) (lf 3391869) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570745373) (lf 9150539918246993887276) (lf 68723570745373) (lf 68723570745373)) (node (lf 105784551419033653416149022) (lf 1071938082556772364) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 401421) (lf 70927023743073) (lf 401421) (lf 401421)) (node (lf 101716168319113) (lf 1008898684836642856) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728417) (lf 9298239982621621616704) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449927751) (lf 140746078945292) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671546503) (lf 3211535) (lf 10671546503) (lf 10671546503)) (node (lf 3288719401) (lf 1135030260728823904) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 98416625664012) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 87966836457504) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 51131384569877) (lf 3211591) (lf 51131384569877) (lf 51131384569877)) (node (lf 1466535) (lf 7084387479601361141788) (lf 1466535) (lf 1466535)) (node (lf 66526426882121) (lf 12013207632) (lf 66526426882121) (lf 66526426882121)) (lf 2023635))) (node (node (node (lf 11074183301) (lf 139105067180253) (lf 11074183301) (lf 11074183301)) (node (lf 55528894308389) (lf 774702708119928856) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472877) (lf 9150485876150976970798) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 846764694902669324) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10134659219) (lf 141304359002361) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 1135001673426501676) (lf 1417261) (lf 1417261)) (node (lf 15302557828) (lf 9298239987019668127816) (lf 15302557828) (lf 15302557828)) (node (lf 7584145449) (lf 6936669407425293664276) (lf 7584145449) (lf 7584145449))) (node (node (lf 84628054252200188107194376) (lf 3408153) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030849705) (lf 9150287705672744402968) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510223437) (lf 108863664209932) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735787) (lf 1062939679261327396) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 990879889489084564) (lf 3342673) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3825541145) (lf 8265042151815214858270) (lf 3825541145) (lf 3825541145)) (node (lf 103972048137830297584074776) (lf 693629111150673928) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 7852433461))) (node (node (node (lf 891803995751907463) (lf 9445872513899808129212) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 6641602578041397330052) (lf 810733699330375708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 8486403092794760036404) (lf 4228341807) (lf 4228341807)) (node (lf 70925010280529) (lf 1062939679260966924) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 83417800140907063963435012) (lf 141303956250849) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 59927477723173) (lf 1116991672963498036) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416071) (lf 9298276023513268551766) (lf 5436416071) (lf 5436416071)) (node (lf 13282196226605658472488) (lf 999880487445594132) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 50031738724379) (lf 3326245) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466531) (lf 8265105198911463276568) (lf 1466531) (lf 1466531)) (node (lf 64327672078421) (lf 135804584968204) (lf 64327672078421) (lf 64327672078421)) (node (lf 7584211053) (lf 891816085681651772) (lf 7584211053) (lf 7584211053))) (node (node (lf 122606352326807) (lf 3342687) (lf 122606352326807) (lf 122606352326807)) (node (lf 4094124059) (lf 9150539916047970631720) (lf 4094124059) (lf 4094124059)) (node (lf 14967070875) (lf 5903651732698609958920) (lf 14967070875) (lf 14967070875)) (lf 2089207))) (node (node (node (lf 900812294652502150) (lf 141304358756543) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11745419399) (lf 783713205909569566) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567457) (lf 8855301948771138011194) (lf 70922862567457) (lf 70922862567457)) (node (lf 1053968771944571042) (lf 999902477677985804) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 7822122132367603810436) (lf 3326211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 1135012668542779456) (lf 7449485359) (lf 7449485359)) (node (lf 876611) (lf 9372081028500401651824) (lf 876611) (lf 876611)) (node (lf 68727060930661) (lf 1062934181703188506) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18143888236565) (lf 3359031) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702859460757) (lf 7895981168451274506268) (lf 134702859460757) (lf 134702859460757)) (node (lf 52232641372183) (lf 98417028759584) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419363565) (lf 130849266401360) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6509830173) (lf 3285391) (lf 6509830173) (lf 6509830173)) (node (lf 35738222026781) (lf 7084360466799689891884) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218715) (lf 990866690986868744) (lf 139103322218715) (lf 139103322218715)) (lf 8523833403))))))
set_option maxRecDepth 524288 in
private def p38026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ec1b64fd787ae3f5a467c08308d604840f244ab88da233c2554bdd804e006400f850902322f72861c3d70fed430659c889316610f9e1ac815907cd42fe1ac83e68fef1f743fb50bd810642ee1cc839503c942e63e38b6494f742dc447897d119a23245428a8d15221ff420083bd0f62120c4cc899b144a20c436a86c70dfa1c0453d8a8b14fa095417850b788ae1174542897d152d42d64c890b39452289a858c09d015639a2857d04915f91fc63ee83d50fe142b63e287eea15717340e98168a1532b1c1548ab48953085c25450a78fe62c8a852c0b702d13d667e689ec9ceb39d40508f58a14705a47de8910a143048484fc54d0b15427623a830f0752079284dc9a1141e248284cca1512f1425e06d836c930f28a44c3509588ae1164561509384ea0c3c1ca82a2a12311d41875089a1122b02847ced30142383a846c0831c92074c711508b810610c48045089955e227455d508784f21aba19ec46904ea0cf418750858fba1fc2838ce9b05963cfa82bc7dd1fad41463e4871510b140ae13a83149fd31f741ea8fd696333fa458c8b31116a2be27f4d02b1fd222c457a4fe9916622d458c4fc78f924142591cb231fd125861c88fc712c12c5e3e6902684df09ac137826d162e41c45634b23a0ae2c8a841c187033642060cf8e30a0a7009c00c9053204e10dc131507f94d6229c53b507d91522b4283dc7b10f6a2c42835c8a5157125f6239906a9207240c4be436d86ae0db283cc7df1006221283bca63116629c2766c0cd01063b340419076a0b3020c10b8439037904ee82c813aa0ef06440bf81951c6141d606b8a82a0e70d6c21d83c50f9a0e1259acb351152229457c4b35966a22cc57f50718e8611dc18a506f86764152836c0830c62079a835c08320d30d7440783f6a0cf01dc80d4b23960222d45915065932a284e50a8a12a0c7418c5918891163d418e453889b167541861a09054a0bf009c00f87430e960a1282ed05d1632229c59a505d914a22c458f505b901e221a82cc633142d0e261ad8388a0af226c44e8af4a0ab1d2c188504381060d74821505386b60f141c2504f87fe413a828c71510b5413e0ac8ee6a09b2b644538ae0a09725dc5085049a0922c7c4548af4a093229c45a8afe9daf2ad44538abe83d7045423581e483cf079c1d281ea9d9b3b340ce81891c4508fe23c823e9d7f3afc0c68ed6a08f0f7c576504592062662775c0a11bb53b360418e471d9a06147754941942a2502821c46707dd08fe0418121047d41063ee87c3207a0e5c3f84a078fba1f1c1e587f0920b2414503878ea07f14340dc860c927f25dc49f503d8cea1aba7fdc3911ff6120281dc99312ef28844bb5039901e22224bfc90512fe0e424b1ca1512c51d1e14087470d6140de4a08a15132940be817809b1c8540d6687809b1a8d40ce3e89026a0632644240502f9bd202746e5501ba03a406a816c80310b20bac42e502b95fa22dc58d4901920222b44498b0092032bfc4508b3a8c6724044a1423f8c6607ba11dc23f047a08ec56d423f956e08fc555502986b60e0a813c35b070d3cae1828f2aa04b009c00c826504c611141794f2f9e5e0b2c1668e70a0472cdc59c889715f93cbe79782d31ca140864578b36a037406c80fc0ad0142371280ec09b014e0294734501b9b96027c6f950198a3a0b4c375870a86270c4c80bc09b014e395a80ac803110d404e1899013059a374a809c2cb0627370c1698df086230c441d18312a02306dc112500f87a6402a806c11302a52d1e5a685a7168d402e08c8152926727fc49948638bb205d21c0c35b0701217e431879310bd40261ae880907e9401e3f181190a9a1622802c7dd0f862f7a801c7a10d2d40061ae83ee9ff31f747fc4fff8f9621827fec45909120e447fdcfc713212d963ee8b64895b1f8413e867d0d59055e3c987a30ae5053e0ab8399029d12a6256839509513fe61ea87c50fe933a664c8ce9116633b27fbc3d302aa0ea41524ff5872a0e8c1524ff3993a33ec44b8cfc9fe306dc2b6860c981b303444e8c2a9fdf05544f5c1e1075d23f647e89ea9fdb0f443fb4feb8fba0f543fb4fe996722c6c4518afc93cf27bc50e89e697cb09e43584bdf87aa1fd25eec115022618dc5edc50d00552d665ac8b5b16c616445b34b6587ae1fd22cac59517ca2fa42c88bde8b2b2d945f0859517b92d962cd85a717b52d665ab8b5f0b2a2d625abc59b0b4e2d5a5aecb6f16ca16545ae4fe7850219d43564fe58f861fba4b2ca1b12c93f8e2fb8fe1922e27464ff89d092db23f44b64fdf828e03f24aec9dd12b93f762ed87ac92cf28744b34fdb923a25527dccfb912cd3f662ef85109faf1f043f94fd580f601e47e9c3d305453f465108a089f9f25547e6ca1b13393f2e4ab8a1d12113f2637587089f8f28a44bf4fc5853a01ea7e1c965143624427d8c47910063ec248eca1b12393f06349871e9f7f05141d74fbd9436251a7ddc9491f73287448f4fb793ea277448c4fb5922a25665078958871f0e341c784849f67179c3dd88329f631f7c31888c311113ebe29c87589f5b1f8413c83ae90e711cc40783f284b31cb44508872849b093412c802a9f570f4c08c858b1f42054c29a805900ea13527d4cfa719f21b2c5f94fa78d661ae45fa4fa58d661adc65e4fa384f21ab27d0c1190b113e7e1d883fb0905) (ReplayFast.packedGroup 6 0xb9c1a54f5d93ea274a24ac49509460eba789c36106be00aa788cfb70e15379675586551d452ce659c8de50c9619547ce4de596723e243218f8e9673193432f86571f052c067d683af09aa135c13985090a6a00ac2aa8588952f01042b684b8951b01ec03c83d302a12a0e01e84ba94f71474019808f1f6e1c224fac9dd13e9297602184bc8e930f4c0aa463d8c7a141431c473f8e921cfc2884a279ef602847514999823a16224bcc7df08e640e2444c7df1111250e3fd87d711261cb443748cb86b603cc1e483848feb020c1f7c35d07dd1fce0dc81b50ae510368588019004a05f420688cb0fe60dd407e81490296379471e47f3881a0fe410b90b10fea1fcc447897915062a1c54a90b71522121c4c88a29144e250c46f8a7b151a2a5c3eb87fb10de1c9c3968a5c9287085c3fa90b1128605f4286899895071fcc3fa894302fa085c858850d167626663078221167125e63f987f51286085c3f28a8312f22a1c0ac8b3b13322b8a541c7f30fea250c10b8a9502b22cec577899992fa23aa4bcc7f3111e10341fc90b1077a122c4cc899b144a265450a89790fca1fd446580cd1286085c3d8836d160225f44758b3b15062a5c1bd842d0ff629f441886fd1e5d2cee8588b3b1672074c3318f129677199c3348b35031a074c7ae4b3583a639ba580c7f3111e1fd44658943081a0fe40be821721621144227837b05e21bf441b88310bca06342f687fd16722b9c54281d30cce39ba3f9c7f51286085c73a87f313660564568897d15c62b8657788a915d92b468118b3515fe224458047f3919610340be8019004a1f743f9837f0f8a04123fac40d1196085c0be90b112862b4459c8f1120420dec570847907460e9c1bf8b3b05461fd410b8019003e23ac10790669677085c206817d15c2232c858894315a22ce4788902108f20e9c1bf8e750cd6429a59ac89d11522cea57ecb3515fa2cdc4568b30a09315a43d64ae1881a232c10b817d2162250c5688b391e2240841bd8019010607bc0a08ae09ffb0c047fe502181060064012844f01fa11c40a081ee9e2342c44a18ad11672232c206817d042e020c0f08f110f321e4c1bf83f7089d3c467888f4b8fba1fd2788d0b112862b4459c81df03c2232c206817d042e143c00c801f0a1200947888d331e9639d47858631041e39ac07e901b06f601dc8498fad0eb61fa43c590c1166d3d2e465817d042e199c1128147203a3712788c943031a434a785d0af2092408458d4b399c7a06347884ad182fa42c4286860f15a219948664ad18a1a05f4465860f081a020c00c801f004a079c10780fd06f62ce40f783a315a12ce600c8ae1803e0ea4568d01b15870a8c03b48cb928610340be82172162143400c801f119638f46998d371c1e062405b8e6d0c1e184432086650cd239ac7378e7503a617342988ac31366083c80d807900ee2b441c383db02de25444c789df09da187c2bc8e66870f114422782530fa60e1a568c083158f0e641ca81ee9587020c3e287f307320e541e581ef07ae2b1a522c08307320e541e581ef13672a1c54a88a91521232e4a18185211d22ae332860e912b26cc281440d8106232c858840d1c7a062c785440d8a1a05f4206860f0cca186410b8083031634cc73783df03a6225420c8a9507de2bba44ac083150e2b8c1f7c47107dd1036206818f031a3992206ce6d03163d2a1c1caad02b229f210bc40d219e006400f901b2196225410c8077067a084410c8217010622ac82184a7073a232c4f08019004a2b0c84780fd01fe1f4c1c1825314892b0e0c281871cc922ae10b821113c208640418019004a22ac7138ac301fa423c0c48e6d0cca39bc0e98ac7a0ea28f2561c427086e2916864809502b22b0a455c2110432085c0418019004a02840448ef1030a06348478f5101fa199421b8f5303a629f244ad01b2196103400c88950fba1fcc3e287c3097d225680d90cb081a39d4867889520c641744be846d20aa129c5228aef15a20aa455f843d086e22ac1068095152922ae5708a770032009452680fd1155291680d90cb081a39d444a906308da129c82e905512fa433c00c8025114e2b9c854843d086e41fc8268ac7041a03f452288ab81ae423a44ad01b2196103473a850d166e2c6c44a88ab16722cc44be846d20aa2bb42538acd21a2183c83f85ed1cda434e0508f50958f229c8318a8920aa0254563490b941e242a868c43d05522aea83fd07f14e529fe3ee8fec94bb0c4453f440da19e127c8218619081a2bbc50bc08307be232a30cce6501423d1a206d0cf093e410c30c8209041a10341778943081a006400f8025203601dc12980fd211e061c530840714b91866867849f2086143c00c801f0c32103417782f3142e0864472901b0e3a095403b4a17a19e186424f90430a1a183c4a18a170316063c7364a1787be2982206c40d14c2102c52b440d881a107c55649e194a2025452c49438106232a30cc49f0106085c10986191197389c0508ef08c33410c286850913c20f7c573894315da23844658aeb0c762bc42a386191ea5250e82189e10f62250a4f0c3df1509250e3ea9043111e42c41ef8ae7148204342d983c30fda285c4f08943203a04f26f2c09b1bc9433e85890cd9c7a028478650cb8032007c1e783cd00ed432653f8a7d05522a12863ca1d13dd4276041909ca18b)) (q (ReplayFast.packedGroup 6 0xe464c18390927326041c841119272044247cc93b0221005647c801491eb23d400a48ff91fe005247dc8fb002923de47b801491e723cc00a41e78106079a7ebc7dd1fad250e2328942a10f1f8484349998aaa266280ac7df20291d1e3f08746a07b1f8481e48638106218a7f2c7dd1fc92f7e3ee8bde9fcf1f847f34be58fc22f920bbc08302ed05ce041817282f3020c0bc417b810605ea442c7df11090fde1ae83f687eb0d741fa488d8fbe2232443c7df110d05d604181748fdf1f743f7488b8fbe222a065c36101950e161ad83848d5f1f8435746ab8fc21aaa7d1c7e11f451ab63f086ac8d631f84358423586be08d27d0c7e31f41161e3f185868b1f1f8c2c745898fc616222c6c7e30b1945464698fe8a16f116c85b4913922639e24edc9ff13b5428e0c290a2a29f05f40db8ed50066428e05b90a3011d244e4898f5f1e8e45366cb8081227a452c02c84ed007a2a0c03c807b097215ac2b286970cea3eac26b514b80b200ec14e914989da01ea8a3c3af02920ddc07e5145808615ac34a84bea28714dc288514190ce33f2891c5d7224544fe150829903b607641d7513d80b2051c01c913b89da01e24f7cf6709da27bc5414913922639e289cc14d054201da897c5790a06131c4d58a1d133d44b6282860c94032774500511989de2a5a864c4ef097527be340899d8dd60b4c53d494790ce1cda489c99d1e8e02047b3851d0cd2129402884af1b2e364c01e8f61224e244c0be8221044a051c0a681451daa061477985d903ba076c306860f1eca44cc1d7856b0aca205c41d857905320e143d684c700f608cc4cf84b5143a09944f78f3305c21a2438749139ec2147402890c9044208940e281471daa00cc4a3899f1342287450789131242023c04c82bf05c20be4799829d069543267b0851d036e3b54019912ca0b7051c8974fed82fa365c6c985750af23d942e986391de6061476a8147007244da31cc08303ba088431b863902ee124429c905a9a77128489949e58d3e3da24cecf671a763d1c73c8081224e39e44f2803d0972156489c8051095e131c4ce8a1b13823d840be8f6b0fd202242db86411fd9279601e8e7922723d840be8f6b00a212bc26d84c7133a1fa450d89c113ca432432080891fd9432601e817d0b7e16dc093855901b212fc76a868101fe1b8401090c89fdb3dac7b087e91b2e364c88c8127044a12442508fed226601dc1a18349186544ce02a9132a23316fc2de864d0ab244647b251399ec205f42ba85791eca174c33288ab1fe218343e58ed510b606144018ef303ba18f2894c491061a0d4a69dcd3b225144de10e822500ee07840ef84a12267015c1d7512fa25e03fa895c6e50e6d34ee30c84db00a212bc8998e791d0a34e469d85151cf644ac3f48549137a26d44ee8a1b146a267426384c90aea15e434f8e7f1d06174c33285390c6a219445c88bb102e11ec30590ed0ad61fbc785513389b60284040803d1ec244cc28e912d928e44b44cf51358d3e1b6a4a3c51d00a212bc26384c90aea15e434f8f651ed2174c33285391fe218dc76a81c503ba3bcc05b89470132247c896ca1d122644b24a3c51d05a6023c4888a1b11e6251c00a82b102cd44ce01980351daa3ccc0db81470ada03fc14e912ea26314e42e986650c6d44be0108076a25b0b4c0475129a2523a1473c851500a212bc0538dc7150639ec89584dd0a9226d450d899d098e15e473f86651cf634ec7f287e9196144ae73c865f1cf544a689480a11ed544a60508081150600f425c91291ec2365c7f284e10fd22ea43028cb0a25300f425c8a831ec2365c6c9864d1eca174c3208fe509c21fa465e8ba9160e1e1c304853921d9449e26f84e11ec10206050809b1be901fe03f8017010144963e4885aa1ab20bc2fb4fd187221e3c7e8898084d313e486a426184d2007413051238baa1eb287fd123032e43fa891ce4303163ba2890c96d129d26161c8899b1309437647690dd11dd252650e8948a23f447c0c781991dd1447e79081811df5447650e8912a237010c25d5075810641d2439c35d10e544662e9860c9e0b3c14755818f1c653c160c581a11e09445e4068888a22b20bc3855113807201da518ca31117944463f48ea287e70d7423883f2a18313ec27c84f1105e4302887c7a10df61abc3ad510d86ba0fca1f8c35d07e1439629690e4a217195c7b0458b8fc6162a884c54d0f594306860870a941328243c75107822a11d40f2510587be3782881c3df1e0544060118262a1ff060471650fd8be643ee4e689b6a1f327bc50e89b6a1ef156430850f5921224be50e892ea1e7049c11150eda1da182a878c56b0aca439a877c041097d43b62b590eb8aca43a2850c7e3214124c650789309157174c45550e9a1ce144284fc7e3213d439e37d86f90f59435686a83df12d625340b550e58a4e438e04f8e86a073199c81c50e1910618ea86fc87b0ead43763e08860a1b720241f850d98c8e17da86bc56d01fd435627d90aea1a725944f650d1828e01e24c5c9ff1315246e4c7891a939b28744e650c9850e01da860c9f313a217da857c3df057142a62e9863aa14f174c43d86630c7541fe04180c110c541d606085df02e9419e3f187df0c7d418e3f187df0c6941760dc8224929b27fc4a6504d8f061d5a81cc87b0c75408e01e807ca043016427684d49f3b) (q (ReplayFast.packedGroup 6 0x17248b4816894cb002c7b3891114ca28ca8aac5c902d529960408f630a3a45540c68ef30dd629928aac0810a3a1bac8aa445b894a1e0c1a9402d9ece132c005845b14661474169809b1bea3d8c8b38ed5028e45ac7b5802d02fa40e48b8c66b043900b6411851d22ce3b54047802d000e06a477985c91ec2195c2fb916f939645b6375893aa2d71474169809b1bea459c76a814722921294111821b0cce05f40d48f65011e3bcc0018007215645a64a686eb0a05459e0ce8033011d116e22d8a32a2cb0ddc89951638d4a19fa8b0c5010bed3e7e0d48f9ea2bf1a3c34a87ac9b2b177c504445b8996002c7b18f670a3a0b4c375845a9b23205c4118f6b094a1e0c57dc87b11d92a3e3218f608f730514522445b862e24644fa891b03e236446ca87090e161ee4411881b1ed612943c19149112a12cc2588a8f15f61e3c22d915da08a121a8a4c5c30b8a28247b244cb80163d8c7b38f69099628cc372851d1b26365c8a4817d031a06747798ed503b607640608089013637d45328147007229144f680770e12015c8a386891e65451e01f9146a2934524372851d01020b4c0478001006600d476a8f33028e0a7403f84db09da3d7c34f84c9134a0c148adca010e6945560e28a2914ca3bca8a4c1c50dca1474488809f1e8e02045328ef3031a28a2532cd931b2e07740ed81d91eca29142e2893b095e3d7c529c03d00b24522514cfbd0b9245540b444cb94663d9c7b4800b1ec6364c6cb84cb1452294c016818d033a3bcc76a80c1013637d40a38039043603fc07e849109421f4c856829d205100b628e8d931b2e0204169808f005a00cc01a8ed51e66051c14e821b092242b2529c3170dca14740f88d911b2a246448889f512da0b4c384870b0f72208c40d8f6b094a199c7b285c51276004c25984b10f1e4114529818d033a3bcc76a80c120ea05ca529ca5314ca075c24351598ac23d828abcfbd0b9205b48aac0111275454e2b085faa29f02dc0b64a299ece3da4372800b1ec614740be821514520204169808f0002001c0168033006a3b5479981a9053a3bcc03b807f0b92016426d89831ebe267c8a6c69f0991444e2648735221f28044d24a2982fa19047b38f690dca002c7b1851d1232244448b89f51f7a2744514870b10463dac3338f611eca171449d85f3002215848558ed503523bca870c03b221d2ed614e83548997002c7b18f67176a3da42658f5f1ece14740be90e101020164169808f005a00cc01a8ed51e66051c887c29d00ed43860be8f691ece1b940058f630a3a2464488891513ea25b44988a290e16208c7b584a50102088c09381471daa070c7b080330ac20384059800f002224ec2e1817b20eb0f6c15d44cb9ece002c7b184cb176b026c6fa821d0442051c2528ed51ec23dac42f819d1046195c5da5039831a067477990751da93fbe0608174899714746c98d9702fa132c04082d3011e00b401980351daa3ccc0a3829d044601dc69dc4911a75132e02884af0dca147448c891114023f3449d85c51eca1a7c39984cb10ca3e9e2ba863c9f4b051c8894913808215b425f400b9466002c296914d1ebd002e7b38913207228cc7d3891300163d9c7f7809b1f4a37d27f7c913146b28d47b34fa58eba14741698fa51b26365c1128115028e053476a90db148a3fba86dc1c503c2076c7b28ef30b9a2852856c21b214f34ec03b50a3830a3bca829c14102920eba7d3c9131ece3e9c81cc66916ad3fbe1d7830b06a53eae29b84d29f4f027c7b3800b12263d1c1108fa5894a2d5a489c09f12253e7e06080fe93df17542eb868f0f591d9633285d30a7218ea005cf670a3a06b477989ef001613e47cf877705b61d947b5914f1ed207144cd85311ec93e7e27c875d035a3bcc0db8ed50a3a364c6cb8f470a6614c404d8f691eca37d47cf81c503c208240ef8a15148a0afc1aa400b813e3d1c040817d1ece14740db8ed5006627bc169808f12223ef448e891912da1d740d68ef3016e364c6cb90ab1eca1bac7d281c503c208240ef8a4506a60be415b800b01313e967b3875f1ed23e7e4cd8b578ede3daa522c29905420eba51ac75f1ed127be4f78a33813e3d1a4f7c17d036e3b5418b89130a5a02044f78f5e94530b4c7b34a21822a3fba50fc79b221d28763ee90ac943715347d54a158066428a507c88f210928361e28a4494170f14829425988ba0962504c5392071281629c90e08fdb16cc5ab47d58faa1fb2438c7d710e121b63eb886c90eb1f5c43a486f8fae21ba265c4af0995131625784c4899312bc26449ff8d6a3e9a4f4c6b51f490dc61ab837086d70d5c1b5436f86ae0dba263c4af098d278e22b8f9e93570d7486d499b8a72429a4a2c99b1289263e50a89aa872328541c848f9931e23e247fc98f11fd26364c7898c92df263c4b7495f931e257a4a8c98f12a124de4c78936924f263c4934673943a19ca4c1ca1d130523d650e88f492af28744ab4971940a25c2495ca05125527765108a0893af288450f49539442254a2e8ca290ba127264ee8a34822327fc08849c793fe28ca4e2c9ff138d23de50788f69363283c4f449af941e27124d0ca0f134124ee50d893a91e7286c47949ad9436275a3c7ca0d0f1d26ae505878e8ce7278c33945d193921742281c9af0a0526a64d68502930726ac28149819362140a49dc9a90a05) (ReplayFast.packedGroup 6 0x1bcc3c082cb0c011c6e01e82e90d26451414e826104c60e141e4802300ed1b7e01e8913028e15b4389802501fd18067b0800b05661b7c25a856b0e3a212c3008f6b0fde14443f48083214629ca36fc00b0566364c6cb84bf0d1a1a44389912301061844779871b030a295a31cd19f1ebe01442968f61007a002c73c82b31b26365c28291c51ed214ec34f88ab0cca13244258ff10c1a267c4d289a31ed63b542ac8565125e23f44e287670fd200cc36f8287226e049c0a285bd0b163fb431c91a701c147162828f5f1ec200f400582b31b26365c1a785391eca15e426389a3138a471c8e28559238612fc30881470d1a1a4441f80ff01861eb28e3cf611ebe3d942bc800b0566183c3068851109615943f78f6b0b0e1fa43268cd4a38b190433485b70fd23daa8e1ced51ec2002c1598559097e183434886410cd21fbc1c48f6b0fd216fc06c80db173547063768982a37f260c4ec51bd879642128ddc0c30aad46e60148262820f1a4c88d4101820e006c08047138d1a1a4425a91230c221c4c28851b78bc21eb28cec71d10a246728dac699099142960c290a4a31b1bcc174918ca36701e403d814d028a2c041d182a2a363276430f51af807a44ea8acca4500ed0ace73c82b31ebe456451951a990961c728ccc4ed0d262a0a8acd19f0016364c6cb9159232f1e0429b86f300b200f4276913b097201ec269814d028a401c5808883061a1d5a8acd19f0016365c50dc059007a13b489d8a83097201ec0a3868d05321ab450d42b39cf2027c1598f46869f0ba41a742b38016014429684af1cf2467c8cc817d232e3ccc01a8229235e3da48d48f630a36023c48c891112da24747de88f322b23b540d48ef30b9224ec8d882b3012a05aa8d8c0510a5a0ad40b08098a2b346640be8e790016467c8cb8f33006a3d8c28d808f122e274437980cd22b2070c0418fd91eca45dc7b051a9845200d402884af233205f40db81ad1daa3bcc05b88f311ee24444a5808f09ea13dc0b48095235146be02884af0dda0c148d45197807a0ba4349829d232e12fa8d4d19902fa00d411482b712d2259447b89112352023a8d6c75d0e3946ae0218693097d46a628d8f63036e06b476a91a7816e3bca8d2c473101e22328d1c6750d59468645f885ca33f020473c519da24614428cdc6f3231b1e0438f50a7a31a39e21a7c03b0f020a741a7912906aa0c2c8538fbf829a3efa8bbc5c522ed286e50d84d6a33339e48cc82c51e8d466673c800b057e0b2c79980430d2612fc040829d232f098c13080230fa6232c03b51958c3e464e4ed89a2a3231a4439187cb097d08f636f823d0db5463e3e5885ca217014428d80430d261c8c38f84bf0976205c3c2855909b63dac264899f139a442c2fd518d85963cca8c5cfcd120d46263918609097d002e0058e78a30f21ec31a51858e1a460e4fa88fa823f02dc0c481688237046c08f802aa303205c386517f81323ee415b517d8a32208c3bb870ea2f7008403c517984520ada8bbc6430be53f6629c8fd8a2eb170c2e285110a723d928b8c4b922d71f3c34b5149806e45227ddcfbb0131452612580e70d02156425f4f6780b200aa6fac9670dd60bec4c18013056d3646375822911ff23fc44a4a65935e273a51ac12701c113e627c82b68dff272c2f944fba26601da27cc96f112900b64c78a2c80173d9c0058f63005a1bfc53285331ed20b4c0e284fb09f21d7428e852d0a623d7c7b281dd1de6063450a8ed5229228d45194a658dfe00b43ae800b1ec63d9c28e85331ed20b4c53291671daa14c48a4916b1ec929967b3802d0dfe002c7b185331ed213ec27c852d0a623d7c7b287731e8e45ac51a4a5d8a161d4251ac91713a224644fa82d30a3a364438685f90ab2297237fcf670a3a002c7b18a3505a629948b38ed50dfe00b43ae8d931b2e026c8a48df502fa063477981db03b2030451981470072291403b80572266451c25082f506a9299653286ff946a3d9c0058f63005a0b4c3ae851d0dfe026c8b38df51daa051c8a4817d2072027c7a3917122a7129410d5149813637d40a380391b26365c047809f006a3d1c799829d225201dc03f83778042008c899837704ca2d5e25a81028dff3d9c37586fe951f129411146ff922e274448c89f5146a3d9c0058f6305a614745ab8f5f22921bfc3868a5d0ab217e42f8817d20722a3c7b24a5d8d021a247998a5d09da020237fcf670a3a24440058f63146a245c4e88b571ebe452449d8007002624644ae802d05a61bfc040805909da00f43b98f4700f60a1c14e82471e65452628e85c30b9245247798f6b22e6208c76a819d1ec2195c8a94b579ece14740058f63146a244401684af127645245ab517383523fba51aca35005945a618282b6805b002c7b18f67005a13ec299852d0a623da47af8f6522d228ca8b5c17d207145a6169851d1b221c2c4fb891b22ce026c76a913d1be944ee02c913a9b23208c6c886671ed500b60168a32899708bc015402d9ece132c169851d005a299404d8df500163d8c8b38ed5028e00e46c98d9722d205f40c68ef303ba076c0ec80c11eca291407f807700ae016489991471ebe427c25082251ec219ac2bc878305ea308a8b4c51d013637d48b38ed5028e00e40e28d931b2e023c0018007006a3ccc14e80770042047c02b91691de6076c0d49146a2d3)))) (q (q (ReplayFast.packedGroup 6 0x23bc47687c117bd49ce40188c310b149c63ff90be8f771eec2f78832a4df1fec43748c1918211dc3a59014a4db225c22e8484a49b1ed42d6889d249a1f526f3c0670406379a935c5a70fa9232e3e688caa4d3036c09c5267a4ce2f645ea86b517a5499e93386cf0d8632ca933ccbb0d7232da932c8a9077a1f548328484a4c71bcc39052619006222286cc5c521b1497e2e9925d8a72144290dc0432435487e257921ea4b719142a446dd8d3e1b727d7c87b1f5d1b7636e88fd1349223623c888ca4b3196c3b68548a4af205c305525587b60ae28f3d1e71fdd494e23889aaa4a306b42ec860ca49f142c306524da0ca120a925c663230d41262b89048a49315d48c3524787b649162ec8178a48717244e785f2a30f14e48c35075a0ea05e2920c503247f27442f8523d835207747f7523b8ba63fc2853c7250e3e20148535235a46a02046e35239859608a404788f7122948ce0d69232a46f131c2c8859d01c148d60538e78a467077411052318c1648be37b86f50ad648b62b287aca45708a447a5229894a0d52913c927137d489651489b4a44724ec4da4d91816e17246c85221859a14543b886eb0d121c2490b895f92be27da90fd14d0dca26a290ec84b0c154636349918ca4371a4c8645219923224444ae8fcd09921afc3598246a42f08a412352158a92484e4d089b8a42317244c1520f814248360538dc6a41719e433a802b09ae135429a8998a413198c30752078a6a401a902c53509a9480e3798756a40312e426985650b11456e8ad8980a3ff44840b651eb8dd622544a8896f23d5470629591c0a3fb008408151eba3d605a28fdc5dd0bb6477a8fcc6eb058e47de38489f5130147d62ee8510935326844d451f38b6a2f0a8f8c6eb130547be29b90e8a3db1bac15b51eb801e0ada8f4c8230cba17ea407c80f08e6221a8f3c47102f1476e34489f312b6268c8ed51e58ebe1c228f1c30522fd47862f185e123bf1a3434887aca3bb274428151b1929246c22c8c5a50b22131a8edc4c9048e1afc38451d99342252a8ebc4ed152d475601c856d122603fc08287d1029640a28e9c1210b191bfe7de86fea3a31f2434b51cf8a5e24ea8e6c3c9070924de49b89d4a397159c85651c98aaa162a8e3c1b1018205e28e2c51102f220441f851c3818616042ab425184a200aa8d3c1c90b9a05a28cfc6ed056d465e02185e30bc2457c25f514d8a5645328c6c2e904c13c5e85685109cf339e4159809d1e2d44ee239880f07e1449e0a59132a217008c13250dba1ce3d827b2c5611ec93f6602e83ae9ed702dc0704f65825a03822b7c8510ade18427b1c6f31ec3020c7ec4f5fa3761eb276ac6932319365e34989129b27191c2f84cad87c60f947e84ba98de6450a5d3c931129528ce0e98a148dbf15e4885434f81fa1f4c07f42b3869e467c73c800b1b26365c01e8a830d1a1a44656814716ca0acc50d8a3285673d8476a800b0972041c1598f5f0a5a014489386df1ec615cc0ce854d174a2ea42bc87e90b363d947b58667174d1b7e7af912700160acc6c98d970aca448c3d686df107e22aa50dd197143532b673c800b069e041c8cf8a830d2200f41598cad146601fc03c82a1004240a407e4cad9cf20d3c76a8cad1ec6146c519800b020e3ccc8cf803d1cf20acc6c98d9700fe01e415091330922086c16590da995b002c1a7919f15061a44346803d09720acc6c98d970aca448c7b087ad107e22ac30786691ed63f943f4913b1eca3d847af85870af2449c65651758af245dc81c910aa2d319a4307510b8a561a7c26250ad8dee429e37a87ac9ed303f407f8ef38fa640a238dc7d10711180605b818521550d3e73c8a33069e39e43008f630a36467c2768f5f1ec200f400584db0566279479980350e36051c8538f690de61e0416590ad1222272c047818d1de6020c06091751fb203fc7b28559096a190c38e88170be142b600587810de6014429682b31b26365c48e8fcd098e13242bc86991eca1d443aa888305f242b404c50a7a33e13b47af80510a5a136c34f84c9133e259c00589e51e66429c7f6471b9cf2002c8cf89e51e6600d41a786011ec6146c2768f5f00a214b47b0803d09b60acc6c98d971daa06742b0871b0de61e04165808f1222245c48e8fcd13a213248bb86991eca1d443aa888305f20c2c04c8fbf215b0714856833d04351c6e7af80510a5a1c6a4f2c03d0d260ba414e84bf04c2098c3e9802300ee051c0a68384869f136c8cf84ed1ec218047b1834f1e66142428385051ebe01442968e79221627948ba85391eca15e432184c71346276c30f81c503a645cc77949e59cf2136c8cf84ed069e3ccc01a851b1ebe014429682b31ed214ec34f84c9133e447485389e5011d442e7b1851b1ebe3d8426d8ed5033a158438d85391eca15e48bb84c7207326844e7471b9ec63b5428d8f5f09b63da434f84c9133e44741659166869f141c7af919f1cf20acc0058d931b2e027c7a3834f0e3614ec4f2c18d20720774779471b8a5a467c73c800b1b26365c174834f13ca442a300ce790c0228ca36fcf5f1ec23d948e385790c8219a42638f6b13461fa44e291c30b6d18e62bc84c68c03467c2768f5f00a214b401e800b09b639e41598d931b2e18e436f8ed50e363ccc3008f690d3e132489bc99f12ce428e1658fed8dda08a48b446018016) (ReplayFast.packedGroup 6 0x3a8473d860d0c1e111455349e1810638bc74a8e170f662a549ab820f042a2bcc332866726ba282c0c489e115fe01d42768a55140e1de45398a710d861d1c5374aff8792006400f8afe95e71ecc54a8219042a083c0418e2f1aa6385c9ab81450792006400f8a2703a629440c481871d4239ec3348a0b15e62bfe25c84bb00f6095c3874af386b6143401284ed140e16344d98603162e210c2ab92dc8f6702ac57946538792006400f86410f6605445ee8a27152a194c579c09d1d292a5672280a11e3d1ece04187b301e629a40e18443152a4d5c553c3c90e1e009c9358a8300ea098a54ac7b3010603cc53481c3088e084c1e49359152a3d2c78588f114152a563d980f3079207c4109820714d2020c0e1844708864d64813842f07f24d5c9ae814526ae143c1ad8f4b1e162a54505829d052e095c47587230fbe4a9c3c44a959e162a5483d8b0d0bce2cda54acaf3152a2afc57f8aef166e2a9c230832b0772120483287d4a6b31f4425f4af38bce2bcc58690b724c929a6079850d079206e41c288cb0fa6182a3d9c1f10a1a0f241ad935926ae1ecc306860f0fa61c3c83983850442213c8428a0b16322c8c3ef84791f7e405414b905e94173e040508ea88f674d5c9ae8027079229a43e9870f1e960e141fc926b150601d41318a0b088a0b9c21687b3081a17b4553832d15fd1ece5398a6d0f66298c53b8a6108ae4992935c257096a01ea534cb110f9a422c8398f4b070a0fe4222935b14d229cc5308a6314ae1ed422b88b5077a0cac935906509014d767bc80a11d414d6e04185e91562022470b81891c5d2c469ad85e90bda2c429adca690bce29da9acc14726af4d546e680a71d294d56050809b1bf922fe45f9056a6a71f145b2535190fe078431d534f874a16229a6d0c31fd601fa9a5c92713bd4d2601d8373053e097a9a3c8550f594d165b28224a687439c92f532388fa4c8a9a0c8db04490e061e48380a67f1bb411482cb0e6a280c15b52a58a264a9299ec05122994cee1ef86ed22ad4ce62b085b8a1f743ec2fb533785ba023a911d2230a914cd64d789b8a203005c8805333804612b426a533190ce33b2997c735140725bc501532d8cea1aaa995c91912da428a87ac06921ea037a8c5d18b00d14ca63208222a64f0714992c12704354c8e4138422a0bb126c82e44ff83b6086a27ec4fd002213fc98e83df2643253c98fc96d05754c761ef818f02d94c6e06281d902e94c661e38380a62f0dec12f5315836a127c22a5313817e050c0815311807a12f2987c3b706dd4c3641786e51e214c2e1df806705254c261ac846113094c1e1e480f902a54c1621f885ea60728b4438437d84c60984118837d0f594c0637582d107be140c4c0894d12da05b4007927ea5ff43e438452fd902e1c1297dc68d0d224be6891860aa1ef205c87b4a8d82322a3297bc0c90aad4bd639192f38f9615ca934c84d0e49487624b829b06a90e362e98663243904fe1da9268826f04fc1c681369fb30edc3ea405b80b63f625d0c3df17414bc600b910aa5df00a413252eda21601da8fec03923fa01da975c03d097d4ba62ba92938a5a4a4a973c1bb02014b962d687b50fa94b8e30187cb10b14b863188479111548162c592050b114b7e0568e94a5bb457c95ac043097d312e20a841b0812312a5fec09b1bc12dee5bd8bd916f20fec5be4bd996f60ffc2028bfe97ab4ad45ec86bb17a92dee5bd8bfd0822301a956d2ad1ccd4b6e1148e52a5b306e42284b63822a07ba387c0f916c5044e08b811300551c1e38384f70e1d4b5e04f80ad1a954b560db856d00820412969c1b925a3213c30952cf85162fb2966d2c31b154b2e145836704954b263bf9262a58f028474052c58142394a80fd01d1be7407c6f94d8b9b16028469952c3813e02b46a352c1823a00aa95fc6a509b12d8e3e9902696bf211c73880ad1d35211e04f80a11ea9168642387cf0c25167e2cf85a116be16bc5b145a18b6a16c466a459f8b32167c2d08b669207240c3c752bd80a214b404c52bba03a372a957c5230c9615225e9d2af17a54ae616d82d705b2394a512c50b0efe1c7241bc7bd083a0db441b890314494ade3de8830a56b1b5435f8cbaa5671af436986d717e536766ce84df09c2367a6cecd9909ce3672958c50b0a0a37e63f087df0ea1331e01f80fc998702fc07e4b5996b2330c27084e51bf9330e5ac8f6d09d637da5acc4df09d2139c6fc47ed96b21fb4661859d0b2e3322661ccc70b5233523f6c5ad0fda168c66152afa55e4ac436b86c917dd4ac69578bf50da233ca957c6d30db21b345f64bd397a64abc65a86cf19794abe36586d5196d2f4e5eb8bd90d8e2f4a956ce6f0af239aa955c6e50a4a24ea826c87b20994aa60e28222a54f21f41d752a58b8a148c4c152a380a21322950c07900f609d47e9525382f2494c0ba529f90ce188294ec3d305493c4628e8f11011d4a6e24d8350a53307840ef8a44a52f06b443152958af24a4e02884c6823f172408f52918ac245da947c09704d14a3624f8224a5170f7c44a896f05714a26488808ea50f05242508224a2b3051c01c8491093612847b49133017e4562942c39702a54a0e0a5928186ea03f293fc6eb057549f62ef817684f700ac789827b075d201640288070a2149ee232886ea4f3005c0118266a4ef40147fc84bca4eb)) (q (ReplayFast.packedGroup 6 0x13c3d9808314d638bc8458b3714c20f7c73d404f810629ac71782130032009409b804f087641cc73d80ff031e15b4750404f830604dc0418a6b1c5e084c0278181044a3912027d08b0f66020c5358e2f042639ec2228a3f156a2abc55683bb0402013c0ac84571d52121453e884f132a26447508941216606242f48139156204240878ab3047e153456085890c2a4d620c1c137030607ec09b808314d638bc1098019004a061c0c78e171dae3a820fdd08b0f66020c5358e2f1cf61114556815914fa3ec40fd8ea9109a23647528ab90ee23a520fdc88f140e42220c1c137010629ac71782130032009421d90731cf603fc0c786031d4104de0418a6b1c5e084c09b8187031e385c86b8ea0826f04dc4478a07141e1ecc0418a6b1c5e084c73d81831c8a071c0fd8ad120da26ca0fdc43703f228fa0c1ca6b1cf6283c3d980831c5e060c213843704220e0a0c1c1f114d639ec09b888f140e07ec50780831c5e084c568897d08a241bc0c1909515c205644d989df07760ef452449df90ca19040418e2f1a9a354400f8509038a4b84318823f08f21d0c75181ef09b214c42e6862102123a244ef8051124e026417d83011ff5060e4478a0715a241bc4be808314d638bc6a9821306b600645718ac502b20bec4d98e6b0c6211e41a28a0d09f64d5a09bc1fb141e1ecc0418a6b1c5e084c00c801f1d52284446688df153e39ec0c181f10cd23a840c48a3d026e2abc96f93571cd60d1403b4a3d949a290c5278a4908ba49920fdca0f0f66020c5358e2f0426006400f802514e23aa454f8e7b1422060c0f886691d42062470b834f03f628fc5268a43085a290422b935724ca01dc5ef8a4883f729ac5388e9503e239ec3d98137155e2be496f8e6b05d61dc4752413794d63a541dd92df014e122c81b81368307020c5358e2f042639140c181c71d4248240f38a8703f628f2508ca6b010638bc7548a9f1cf61ecc109842711c610dc24f8abf147e2aec5568e4507861ec43fe81830faa20cc4eb8a10953f06040c78e450cd23a82538c7b3010629ac717888f140e2bf42138a71086e39ec1ef8aeb15da22945774a71957e41ac55d4a0f810629ac717850d0c1e3a840c4818f03062a7c70b8e7b1c8a1f4c1ba8a6b0f66084c507928d1d51283e5078b111e1528de0338dcc8f6729ac3d98ea5059a39641638a711cd509ae13583908f6729ac3d992df1cd51ece3d982bf0a1e28dc391926b1513084c5864a3794d64d8c15f8a89154e1e0475386ed060a14cc74a875d140e1ecc70b80831c5e1c5422388571d4206242e48513146e29cc53686b522b52a9e5038a6b1d524d8c3d98e17057e020c717850f0e4241cc2238857154e0624750536394d639ec16182c91cd63964538c21326c91ece53582130032007c9b193691cd64d9c7528a710f023a9c18287b326ae391403b90e1067e396452c82c9036a39ea538ca6b26ce3a949b48e6b26c60afc287872126d639ec5448447087629c4754536b8a1e0afc53593671d4a1c8484587cd0e3e020c71782c907be3964575825720f62a7436a8aeca6cf0b441669366a6d30b0416193679cb20dec73d536394d6084c9b18e7b05860b247358e5926cb007c8709356a6c729ac3d98e45042605f415f837b1cb20b341608ea51cd6126c54482250436084c86b8a6b1aa6084c1ad8019003e4d5c3359299a53201da7dacfb504913d1616582d31e8949963d89264a6c3199410f507d95fa2b4482a8ac520fa2b32588c43708762c42904c50d109e48229afc84f0c1d435e00c802521ad4d6e1d483148383143404181bd038203ec30553598ffe21c2953c607038149ae1e387d104ae409a7a4c2c5059e3d22538ca6314e222cc5038a72a37b1f1c83d404f911e22bc45a8abf15761f348de404d809a013c1c84fff82ae3ffa83dc3cb1e9541de0df85e5106541961e587c720513b5e30180fe966f111c2228a56963f110c2178aac96233b5c55d4a6b813e028453582cb26ae3d3c109801f21c23ce2553d07714e529ae9ab80a1013e3d3c00c8213003e01dc14380a1154e29ac1b190e11e72028404e8229006a090c4aa895d12ca246404789e109ee146c15d83db152a4d747be849b10ae0bac96c4aa7954e2c260508e78954f0b3c55382130032007c5888aff16112c465888b1787be2ab2588c0830fea400453e846f012a2aa2586c019003e2c2603b935695ff143c1e3825305de0bd481483450fa21f3438e4af5a0020fd41ca879320512a9e0418aa695e70bec7fe4a6b81062a9c535818d26b929ae579856d14d5109e213904295e7084c0be8025003203fc535c08314d60614553c0a11df129ae0508eda8427084c3d98a6a953f2c4458f85ef16112a262878a6f8f0a21343904a6ba6ae051c54a48ffa1f21c2a157c46f20010aae15582af11fd29a632d8ea88ca7215c39042138f662a54329812706c6020c10980a1013e3b6c77c8f4f006602dc0c280df125a24cc7de89170c02289c537851b1ef219945348a6a94df27847be9357004e006404782bf05963ce414e869304c52786169826f8a3a023a109c7b3152a194c9ab850d010614246a88d4d1c2e38bc96f8e6b13c22bfc03a8a9f14de084c1038a6915ea2a240e190b70772074c0e783f9088612045138355132a18ec137839094df020c717850d0032007c5358189030e) (q (ReplayFast.packedGroup 6 0x291c1dd83f90902264c4eb8995128209c4155c20b147d09c659583f915ee291c1dd81f114da086c22787bb047e0d6c1e38b0b16260e1c08780cd0269084e2248fb10435070639688a10ffe49ea0d1c97d086a2cb44a18b2a80172bdc5938333010e0afc0f88019003e2a8421c83b906a6002c523807700ce068c1fc82e703822ba44be8435086610b45968b2b14da2b6c93680d70f7a43120e0c1a307f20be41dc833303e2020c1ac8457090226540e08dbf1b96374c6838dc30eea14f4375804d0452375c8bf866703a637420e0c1a307f20ee419984570902265417c8a3903820d640508e031a2237bc0268229006a47b44b4896d11ee24640ad89e08383020c04b41a381060244574808501020f7c04bc0a117f902160418dbf07be371a005c2f915ee021c041820f042a2a2c85b8a6d010a0b9c0488ae907fe056400580a11c51024604182ae810b2bdc1dc833303e20bd41fc8481132242cc0d1808505ea0afc51c80830136024405080971dfe3784777814704523b048f6896912b223dc06a824883470ee419982f507f212044c890b30106025c71687711c69025e0ac81d315d225f421a8b2d146e2caa043c02700322adc18d8213010e098c5068f2f04320d52043c213147a2a2c043833d141d021e55b831b04262c9c04b808706a1025e5af82d307cd021e1098a3d15ee42dc5458b27156e0c6c0f88275010e2cb44508097164a068c18a87270ff20ec41de83bb15b62ca485c8a4683470c6c0f88019003e0e942378ae907fa121c4c88987216649c49ac81590c2a186c5368b13042a16342c48a47099a15345818079161616ac9ab4097964e2cb4450850f0a121a643958751062a11bc57483fd0ffe0704243408795ee11dc18a874d164a021c1d883bd15b62ca44648a06810f2adc57b897d15d20ff485b8a8b04262c9c18d864103e228e404184811322264c4c38953010e291c10a8a6d0112056471781a3034a38d471690bf0ac21bac28c87010a7a171c920408783e22bdc4be8ae907fa42dc18d8481132a284c3ec8359151628e4093810d04360e4413880870e022cac30392730f821f2c5948b0b11664b92043c99712e20b94043808da58e39e2043c087011a020c0dc81b501423e147708eff012e172405b82aa85cb020c7408e3505ca3a6c0da809702c2058c2a08e1d006e0aaa51ecb27156e0c6c0f88211041e082c57b8a4714da0eec20a808907ce0d4413a8475062a1c9c3fc8b2d12fa3ec459584510e023a023fcc08308ba22842448991216621bc3fc87ff07ee2ba21f3cb5f0ee239a2109cab706361904041875d07ce2d7c16986eb1cd2389c735878d0a2a149c333866911b2139c2a482131cda103491243e7956e0c6c0f8802700320d0457b8a3d1542098c506834b0772083c10a8a8b216e29b420a8089090226444c390b307ce18543338a4f165a28dc5958fd716522274528cebb059a398a527c97d11822ba459581590ffa42fa1f3c3e7165a23343a5847711150f9e5278ae90ffe0f9a527c08308de0fdc3d188091f422cac589861b146d28f61a08ab7067e2b2451e8a4d841e28fe04a8a8a947b2bdc22c831b03e2291c1dd80951516082c5368415090226448598a3d147e2cac3d0c7a1165a25f4521c2a915d11e8622c8083112e49bc15487270e622ba4592847107ee09e43d086ac947f0eec46c91511f6219ac5948b2d0c0649345854a3d8c2a18c4333862d165a2c4c51b8b2b22a22ca444e85a3141528de44b87fb10e10d061a48ab70636009c00c8263141a3cbc106834114232a2c507c0951591283655b8a47004e006400f8aa104c601dc033901293bf11bc1fb49b391a22ca43e38bde91a3166c2d385b316262c2c52380f900ea403a2f4c7af046e009c00c8adb076217a413382f307f2120481d836a8f5f3cbc1788ab68bd31ebc3db87f11651108618b832306222b22198c027003210dc132833d05f62b22192c32506660cc4210448582ae4b8a21cc2f105e6009c00c8265204a110c2068a6c864f009c00c8a071fd6099218dc31b06560c9c210cac915ee0cf455043839cea1fa4735421381062cd471342019d4e02847bf41fb810610d480441c1932242cc4374139806e364209bc1891c2d013e53592df14d6020c717813707be013c3d98e6b02723aa450381c103f625f48458ad083f72ab45718aed15c2227445a87cd15e22b9c303902c838329ac0418e2f026e0f7c1fc87b30426006400f8427155a290457f8a9d00ee28da09cca6b1cd6020c717813707be0fe4027817d0f660d8c2878509027210844c4818105f20c1475387830eae25f457184a5118a23440e0418192ca3ef415c82b50a02003c0b64139826e0fe41098a6b1aa235340418e2f0f660f7c44781810271060e51790450911060609b83f915fe2a2209cc083147e2ab41dd90010fea11bc53e8aa9038e073c7fe4137809e05f43d98a6b1cf6110c59b8439163e2afc5578457026e49948de8aba826f084c3d9804f14d639ec2218a3f0872080c557404f8f66020c5358e2f1a9a3544109804f14ae28ec09b8a77027239ec21b8a630406013c3d98a5714d635446a680831c5e084c51d813714ee04e473d843714c610b4530845724ca46f4539413981060fe41ef8aff14c229544be842720021fd41df8a7914c611bc528889714b2071c0e78af2826f) (ReplayFast.packedGroup 6 0x4d5c2d98a470b362c4c2d38b0b02324c1c0ad8adb156e0f4c807816101ea2bdc536840f0112483473c415b95b61edc1db831703e20fe424d8af7116a122c4ca909906d60db411d80cd201e2a82049c08720364d5c0058b1501260bd40ad8b290b5e16cc2cd85a71606291c5898b0b023215342c584cd164a1b0c35d8aa1068a2c9a0add01b09364d5c0ad83d7034700647a587c5097d056e58a8a47044a16742d48b13161615343e287f28127021c0058b15004e00640498b2902b646f4132415b80323fe425f4093a0364d5c01380190b5e16cc2cd85a71606291c5898b0b0232427c98384cd04ca2c941a286bb164d021e0058b15010e2bdc0d1809305e60bc40ad83f9046e094c14f8adb076203540d28b29116a1edc3ea904b06d5069658a87f717be3fe44248b0b207e2cac2f3935c81ab04dc5818075148e16cc2d480d4826f16bc2d280d596523fe458540938346002c58a80270032007c04982e7053a4384132814d028e013c1c287d30665024e18b81a3057e021c57b806100162c540f88a3905ea0fe406a8093088611242198adb16562ba41ab83b1115e1ef422b87fd13c626544c88997132642644c3892b13ae0dac1b690bf016220c441980b7006e151c29f865504263544026409381aa068c17a808715ee01840058b1503e214340418a6d044a05340a380931c2a38b40c48e970c1e213c82b8e9f116a2ca2049ca6d07f20c5c15f8b151472151c29f8b27068a0cec5508ac9077211641368481132a264c4b189530526024c0d28137034e02dc01b830504263ae475287830cbe3aea109c6eb0452460c38441378caa04da0d2c083034a195471740d58142068c17a8317010e2bdc0058b15042600d406a8341089206e45958f850bd60cc4155434181063bfc5368225030a051c77040d5806a0fe418b82bf15ee2c540f88a39010614741558147066229b41a0881703f611145748adb08ae0ec42408995213203541b68ec10f6e06345948edd109e3f5a06ac3590a3a00d4041818501aa35ec3758229009a46121a0ca6d162a14340418b2b0c1e17b477d81851db90cc609383f9057e07c40be8443089210cc103808f15b62cac57490b7122a0ec445787bd0ffa120449889951322264c84c898713ae0db485f8fb31ed50aae01a82bf0032007c112807702fa0a1c047891912ba485a109c2f5057e2c540418eef1e7e14741098225044641740da81c51e763b442e48a148427020c7778127028e3b440c280b7006629b44f08449037224545958f3b1262179c07041a380162c5455b81a304260aac19882d320e10cc605082ab80162c540d18213156e021c57b82af05562a84506814d028e0cc43d9870f204e0cce58587c70b4e2ca2198cab7162a143456d823b081e3964962865f0caa398c72d82e583724d7a155cb150a862c0c2a38b2706362bdc0f882a105562b6c1d8840f067e01d45648a470446116424089951322284c85987a11656454459488b50b661edc7ec42af9cae0b3474d42ab8032007c3d989b3160601e42d2870f1615084e0138019041b0a7413141a3956e0c6c01380191e5e2d7c133826305a61ecc73489b30a862c0a043c0270032432c0438ab7063605847978b5f042e099c16982d1087639920b0cab700162c540418341094a126c59390430a8e2ba473c840b22062cac45890571651021e0058019003e021c545820d0425021e0e28161004e006417982f1259a10dc21f848f087a099410b821d052e4b5c7df400b8032007c043800b0432084454581a3042701dc1a182af05e210fc19882168347406c0b0c339141d002e04381f115ee002c0318ac908b20c8c0b08aa10772068c9ab8213111e237c46c88cd09122ca45958b2d13221fec85988710db21b0c5818b2509de1334589861b0b462a2c1078a4684272a8410980951516083c523806704e3381c0508dd684272bdc013801904262cac454889716522cb4503897d04ca0bd4155844e842702545458fb1165a2274594820b8f821fba0d1c1f1010e2bdc00580631592116419181610032007c526807682c30d14178825315b617a43c483b1111e2364466872709122cac0b08b2c80c72bdc19d906f05e60bc41888b2d07f21c9c22e815b04a6018c56d878d08920ec44478b2b24da058685a926e82b72a84196843880c70cec17882f304ea094c187878d08de2364227400b95ee021c0f88083164e0ccc0058063041e085454590b714da0254564833705e2406c12980750bd22c0c59d85451de102061fc8af712fa10d40d1890122ba28ba032c337141d018e005828715ee2c9c199808703e2006452383bb0102018480e9357066e04bc564845900c60bd457f823715b612fc7fc8b2911661edc244903b261d018e57b8459148e018c032901d07760ccc15f81f114720fe41738481202e26444c390b303462ba40e08b2d04262cac3fe90bf0562485c4aa88f302b60584536820b1515020657b8a470776002c5938333010e07c404082af07f209c4564833704ea0bc41889091061e094c39390b7043611dc2f4848108922cb44478991165642cc93742af85e60a7417a408195ee2c9c199901f066e2b241388aff15b6020457480858fea28fa040c3fb01020212138caf708b2291c1dd833303e20fe424089912166068c57481c1165a084c59587fd115a084c0f88af708b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6c57483fb012a0c145458f1b029e1d5a026c00b0a1e020c0f8804d06860d141758af70e3a08140fe8b15254e29b2026c1f10016143c38f87230f0a0d2457b820503fa2c5453686070ce1002e005804d01262bdc040806300ca07d4101820503fa2a2c5238b1514da079c85e811503460544316874901ea2c4c14e80751616042c58183450b262adc7a28e5880cb018c18b8081001601340688adb01262bdc1d88087066e0d140328ac9164e2a2c22c81e7029e185459687d71142060c12c4087804e00641338e3b004e006455b8267010d018e005804d01262bdc86783231592427454581f500c6027c8464063801601340498af7219e0c8c5648325164e10843a5909d151607d406880f30a1a1424031863a81e7009c00c8ab704ce0c6c7974081801601340498af7046e020417887af06562ada040c317046e002c02680d115b6024c57b83b101e62adc17a8337068a0fe45648b2708b2042c040848115d2264485981c1165a28fc0a7c08303ce08fc23c906d1626079458a8bdd152a1674523410b964e2b24287850903ea080c10281fd1516291c58a8a6d03ce42f408a8ff720da18b40a88075165a1d5c58980f516061cb41008593161503ce165800b009a053c0498af7003206941018a4700ea12ea049c0d1004e0064079810b156e099c18d8f2f06921274593809314fe2ca416682cb1d4a1fa475d414f85960b340d280a31ba5024e0498e5f0ede398a085c0d101e60fe419e8ac9079a2b6c1a1843f085210f41788b2b042e2ba453682370ffa0c9422f8b2709562cb40858975130e42cc85f82fd02b221d4545861503cd042e59587bd14da14341b58371076e3b345948ff90c2103ce19e8ac920862ba4079834305e503460688af7067a109c5648ae902162bfc079410b884e2ba419e8ac9086e03ce1548ab681a30f1c02780d107f2042c0798a6d029e2adc1298445085a0bc45958ae9062e0cdc1a284570ffa2b2459388ad090e26444c989872166275c85f89430f7605645968b0b151608fc387906d1626291c2ce8b14829f03cc53683c702160344027831b011238f40d28e3b053a0dec0a78dc11c1604bc52340f3878e042c06883f9009e110c2178447156e2ba4595831b02c20dfc07980fb148e2c2c2d6907b165105863fe845702fa020c0df85e502c2291c1dd84811326275c1548ac9034e2c9c19f8e3d1e2a267476241a78e0222b441a4161810606fc1e3804f029e054403a811916062c4c2cc8593162a1814585410b83ea080c0fe8a8b148e29b408a80f302a103460418aff156e0344033820303fa291c53680f30379034620b83fd1656422c57440679c7e0b4c78c404d8016020c5508161034e2bdc19683b900ce2a2c85b81f5009a034459581eb021603340de8a6d083238fc0c28ee683d70fe4216844309022ba453689910ffa05644c390be821705840d38af701a22cac0858ae90122283a085c1f5010607ac2008ee71d8e05640798a6c81a307d404181fb088a2ba40f588cb209e29b2026c00b02c2069c57b8067151607d485b8aa107720cb4013801915b6099402682f507f212044ca8991132642644c389d701a2042c59681f306da1edc3de8b2916560f5c45f41f395b62bdc0fa81f3111e07dc59588a921862ca20fbc88f08923f5c5368b2901ba3b3445a8b0b0c062c520f9c0cd15d2020c0f9844914da0564766884f1dd907ce57483f915b6020c595844f0f7a1ff483b410b81a22ba41fc80830ffe49c40ac8a6d08922cac3de889706da20cc06685e5037d03461fc897d086a10cc5968b2b14da1ef43fd889706da20cc2f28ecc80cf002c0b081a715ee020c0f9806715d225f42388b2d03ca117408a804c80cf002c0b080270032069c57b81f304ca0bd41fc8adb03ce185485e8aa107720cb40418457009a04540f2815108f20334596806713c6223c44e889716523f5c5954067932a264484c90b306da4d643db888f0fee2ca2026c161004e006413282f507f22b6c1ab8aa1034e2bdc1dc832d1472007c0128a4700ee080c0338dc10902378c6858deb0a3a00d44ca804d1282034409a8dd9021603f40be923881a300d406b80d1247107ce0f3861515420ee41968083009e07cc1fc8445085a110c5958ae914da115c0fe8481132242cc51b8b2d20da08fc23c8b15162607942ce8115148d07ce85e87f515d207ac08a815101e629b40fe83ff161238fa0f5caa10106006400f8a4700ee080c0338de707be377a0d3caa10106009c00c81a7046e099421b842705e62ba418b833906b22b24136845f012a2a2c467846b03ca2c4c08481150fb6291c1df89612615069e17882f5067210dc214848d087a2b2456d8ae914da09b422f8a3f07660d5c04188cf03ca2c4c08481150fb625fc523893d00ce07e406b813482c32a8404180270032098c5068161034e07ac54541a7956e020c0d380931c76071c71241a7956e08ec16581a503ee07cc58a8a6d01e641620b0cab70636006401382631e5e283457b834b02c2068c54581f5059606961668e4a8347020c8834161956e00640138263012638ec05582ae81270274043c2d31e11002e049800b1652021c1eb83d51419021e00581a31651002e0498ab7010e4d5c0058b15004e00642d9859b0b4e291c5898b0b02324c1c1338161154208ec189416180162c54043901b0126) (ReplayFast.packedGroup 6 0x11b62e68a3288d7145495544638a4a496222fc5c926390c9e7f2832688b3199c9a84443802613f2220c52d252910f69598bd4887700e49414439896619ca217c039262510b629692a2885314dc95f44278f8a3d2a210c66925a5105e2319270881b146c8b3440b83ba3652049c43b01250f9e1e4870e87ab1f8c4cc43cd8f861fc21e0c5070e410ef637682ba8773126c1aa43b78bb206b43074391841e4a5a1c3c85706250e0e2e2861e86e30b2c27c436b807209640a381a9055e34ec27f43578072051c7cf420d807608321a1c1db092208821a0c6751f450cf62e983398cca1832199c03f262d0cc60d8907e865700cc0cd89e0864b13b4541431f9aca02846d9431b8bae477a189c5d903661842159c1ab07d2076c0b942af855e01e43dc807a855f015c02a8fbf148a01fa149c1dd05250aae6dc80a11ad90a4e2ef81ab02e909b632785790a52187a12cc03921a1094e0e2823f85f2026211dc14721c1085e01d8fc484234c6c1d742058ac217ca101c5350a2107fe4ac896881d703ac01541fd8bfe14420fdc17f1ed507e67ed921683ef15942fe90e883e712bc2e28529127507ae31888888383010486441bf8bbe48f20dec4bf231e1c720d3c03d09da12e20d1cfcb0485060e02884e1243d05862a6858682b7137c8a6414f8dca479209bc7590a0e1d4a07dc0c102e503e602e84ca81e714a431c40d582320542068c88b12f211b422840858fa603e48e6406387864b92027c95d11f5013604180f28017020c005804d009e021459480d115ee018c06a8ae901e740041fa83950f263d2a06ac0d50efe108408540d58a1e1c7446a80f280c702140318b2881a30214594800b0a1e020438e88e100c50216005804f0a1e034438e8b2b009a021407d8af72036432c09b877f11ca0c4458a8ac9063e2a8406a82fd040104de253846b08d2284207dc0fb15d222a421084010efe019207dd04301222bdc1918ac8810b2cac287871d042e2bdc4548e750efe042c1888ae9010a2b22068c04f009a002c0688719156e0c6c07d8af711b639d41c187e91e91042e50b861881f71c6455b831b0106402457483fd0c310346041900915d22c9c19290b101a239d407988dd11862bdc59683bd08ae1ffc2448991216607044378ac90e4e0c42079cb27064a2c542a38a171e8d034644788b311322bdc596846d094e432c80d404f809a002c287804f01a22ca407980fb164e1c74192843f1cea22cc57b40fb81e60bb438c8b2b01f62bdc4548e7506460cb45649093154103ee38c8b2b0f620fe437e8217085210dc5748adb0ffa0edc80d90cb01f620c417d8a231592426419e836b05162a8207dc891114e2cb458a90610956084450840f38dfa143c286888f109a1c74595877f01e62bdc21e88e5086e127c536860f162a2b6c76685ed076e20da079c31115922cac3d883f9077a108422c8483081a264c53689d7086620c43fe8ae881a3013c1fc804d00161bf42878063111e213438e8b2b11c2237c3bf88c715ee2c545968421040a11743fd840d090e29b44c9844313ae4adc56d40639fd6006400f8063218601da031c04d2035013e005850f0e462134429804f0fde2ca2027cab706360134005850f0e46213473a871f009e2bdc2208a6d01120e0a027c89d165a25f482a8ae905522b22026c00b0a1e009c00c8317009a2a84027871f0e46098c3c2806307f2215c42987ef16520f040688af706962304596845d113a282c24189951322426485980f321162ba49ac86150cd62ce458a40f387822b6c11d87b706d5034655b849b08761104338823b14da2c5404481ff1c75018e00c802704c62adc550808320122ba40318af701262b6c11d8403258a3cca031c08320122ba400c802704c62adc550847b07fa0d2c73c806511824b14596823b113a4194594404f8016143c04182eb05d2013c38e8b2b0f0a1e041a38af700c60194200841315d22bd456d406580ca39e2031c89711522cb459487ef0fee1e4c1ca8886809f002c0268aa10e32013c57b808100c62ca2049c3c5010f1f34814408191ae0f4482b40638daa2c9a027c00b05d60ba40fd8ae9009e018c73c404f87f62b6c3e69065009e2ca2031c00b0e32013423d835305f207ec574845715420ee459382e905d60afc18b8a390a8e14f42a08b1500c62cb445087ff010e211446a8b29009e4b142418991130e42cc938935910de1734114872909f1013e1fd83ff15b629b4027838911960202043ca0b00ca0fec1ff8adb14da1f34832838911962ca4040c0fb148e16b4585406581423a12031c547162a11dc46190150e9a1afc592404d862e002c2878083009a018c0328343066e0d141758af715922c9c38e8aff2012116456d8ae907620fec24089912166070459682b30a8e2c544618feb165202844598e8480cb002c28780830e3e1c8c55b833f15920194287800b0e3e0d2457b872322a22ca41de833f159211643c2919b00c6013418b83f910ae210424089912166020458a866b0c2a021c0f08a3e810f020c80a83f7165a2ba444e9358810322d4505859b01aa04dc2d98b131606291c468815a80c70134005850f00c61c7c391919b156e1e1419f8a951592020442b8f2b0ce22c5406a8655205d02060418065a012290a031c04d0016143c041850906860cdc1a282eb15ee2b2438e8aff2012)) (q (ReplayFast.packedGroup 6 0x8a41de504b86ce09227dac19b06ce3ed40475045859a485a6b2c2d11ac940fe1ef8c80a077348c68f83aea06f3a8c3f48eb69bcf00ec6f3502f859239da816c2c91a713bd6499895a95e7061477a407380e62bca761c4a50cd2089275fcebf03160684761501f85d6407a6a8c2eb0f0a3542812c17b02ea06ac1f8501f8f0a37aa809c8571565404617086e50ebe29ea7fec843268d3fee2098b84981b30346144ff7836a0dec2254fdb958e086a7ecc567018603fa7ebc43d197a32e43618bd69f93023c55a83df1232244404a896d1f7a3f160b3816b001e140415d4fb3956a0f7c7d8c09522a93e767af87d68bcf197c2f34f7f85f20f6c15a4f6b8cae179a596c29d22020984870836316593d7e14d8295075d3d260ed83e914fd3d1e11388f28eb306e424d82eb10ae11543ac926b07713b2e050809d1d953d161678e7884ff03240bc427b84f609fc1d74f33872e3cca775c09b1dd52cd60e28b349e6b16b42d48c2881033f5c04082249e670e5418a4f2b818206a40bc4f1b8ade184441f8f5e82db05b400782ba9e3306840474f1585d61c9442990a68673174c0db83389e1706d424d82249e134c6c2c64eed85d649a2773c50b0c212cae0a38b2b22b13b5e23383529d9b209c2fd4ec581823a160d480fc886310c40824e8185963c22732c8570e453816050809b1c0537ee29985cd03a64a7a625c03900f6449c03f476d989643e43b649978d32265a12ec25d1cf1378e1858de294db0d845364df5835e3fba6f5c49d06a9379e1ad835f04bd378e18683ae9bbf0a3c90b4dd98eba0d426d9c2e708a1365617381b30fae218a6c8cfcd122135ee0c58d6587be49fc00781669aa312741a84425904a11fc2124d4d813602746f448618f221e6c3ef88609a1706840c58efa962706a45894c4b904a25c22c9c2e70b25302624d8f9c97bf19442a44bdd8a6224ea5ecc82312e1250e4a1891897ab27442fc4b3b80b2135a59bc7a310b12cd617c92bc95ef028457b4b2d824e03a2595cd3b21c12ca6372875f0e092c9e4128706964b1f7c09b4b1f812a188258ac5c50be1278e1bd89e2803b00a400e8104961b00e45864b138182451a4f1c9e306652c463b086e516152c360db905a961720940cd8f109607197c3ba854892e31d844b84aff8142026c6f74afd8336023a57cc2f906952bde04d8e04899b0b9c2664abf89362afa57ac7dd0fbe23ba579cf131f7d2bc6112811504411ee617387b895df15e41c14ae985f20a1c22d4ae38dca1d8c3854ae18dca1d8c3844adb8bd605ea4d5c9ab227623b2564c1c525792b160a3901095833efc27d4abf85ce0d52255c1a109552ade186887d026d2ad61ef818b03024a22559c5d90366183a3ffc37b0ffd2ac643f88ee955f161c3cb854d028610bc0da9028955b334c10c8c8e954f1bac92a4aa187be060254fc66521512a2e1b18260951306ec9684a8785f2235a53fc1ad0ff129f60db86128127024c0804a79833a208c78843e187c20f761ee8fd094ef11ec9944a71846200aa536c35b020529ae1b983ae94c70a043584a6180121322523c525148d29664e585f894af04bc0c480e094ab19942e98a04949f205c2274a4da27618ea523c6e50e69290e7ae8706947f0f1410d4a3d933e03ca51cc2d9105e1c1a51bc6ed22b528ce417818f0bed28be291925a944726e49574a17909e23c2302c03b029a1812509c549142343e43834a0f809603ca506c949234d278e0148cc693af1b942958982937f0b4438549b38b8a47c24ccc6eb05a2230a4cbc2f9026d26562e19248932320441fa498d8d5213624bfc2310cfd25d615a82b707c21bbc4ee49718dca1c2a4b1c88110292586082802904cd254e320854890c321844744835906a15224a3c9b5255d250e4fa8706925721ec33188ee91f3031401547f786b60d7c132457f87320a8a1bac2c122f108e634f87f6839708e447a41438072050c05f80fe8253052c1ba92e680a702d40298129039615fc47c4901853e0a5c1d748e587b60af2470c1af02f120ce2bc883291bf04541d748d78dd60b348bc48d18b92063c98048cf830227b2466c5590b6d1fde37687f6919700a412f48c9a69238fa463c2d92229230e412870a91830f5401548bf858e3f22457c6eb242e257c38648a7931a27da445c00f01cd20de1b180e8906b11ac4da48338392173430f4831a6121e3a3ffc0c1035e331a3fcc5d902ed1fde17e87348fe717648e3425d832e066c765425184ba09423ebc01b23711f360bd8361019242b23dec19703423c823ddc5c9031a17da3dcc37b036a1ece24d84548f63142c39047af9816151c604476d8a4a1db432f85488f430b2c1678f348f3b14942908dfa8eb30bac42b87248ea71f8426c474b85d6194a3a4c229233d1cb638e850b0c151cae29287690a911c662e6893a8e1f171437691ce8b270a6c2c947018b92171477e467386b60d74229463986c20d740bc4605853e01da2f6c0c1035e00fc1bd81048bd7178c8db45e98a161c8a2f3c7e90b8116be4b789be8b57215c228459386e609822a2c7d1205114fe3f18121075d14f60da90530435141e42b81b9115513fe297894689fb04540a844cd86f609820c1c52b0305132e0c7933a89570b8c98644a7806e4b2a244c79d2415120e01a923889030b1c6fa40d1a0f2034223bcc4b17b1) (q (ReplayFast.packedGroup 6 0x47608e91c89aff349c6bf4daf802a36ba656c08323890d661ac8cac9603016c58050f5805e43d21bec7f706f94a7e4058510a52b23f448748a78062229a102c5130caa0812942c1a7064a4a0e3e78572a4e7074c2e6864b155d49c62ec80410ada0cc47f8820f1f3d426e84d842c94bb1a642ba887b230e14e452e51eb8c864ce2523c2fb0a62074c24091eb123e003404c49a98ec6291a271c4e31351413629c904c9cff39e40508e7ea4df21f44764d5b8d4a356a936c7a70d2d3f2e0348fcb1bbd4996182910ea4b71e9c3ca8572a4b33f9450e90ee8e2b1c548e843cf843a08841e78152a2f7006c8bd5257a122086a92ac80907ed49360a381b504353f8e0ce8fe3081949263f484e1197948f60d0906ca21f4cf488792398ebe1a7c372852b0e6948962e48643243f074c55752139f9a4a4a8bac4e122e930663f48c18a41b006c010807aa41711d45b14d01833a4042234c46908ea088a67fc8b31fe622b645988ac9127224c7f988b32415224e44c88a11126328a456c8ad1a0122ce459889d19fd482e44c8891193d33fe4548cfea3ab17640d8860c91c3178c47051cf864a13b402c84891719464e8918f1a84db03cc8c9826ca33f00f406081b10ada4754218c431062546569098440a2d3212c8b45151a2a2272a8c5c2e3033629ea8b5c03d150612e43e786770d2d459e29c875b0eaa21ec3c651618a721d52101c5df0106080a885d22f0a2143c629a90a180b213541a0807aa05b1eb42b485569f6315b419c4c9983ba4a5a57dc66715f53256878925e973f21349644b8d864a45ac0d347bb8a361eea33ec27d0cfa1aba5c5d1610e1910c60dd80c108621fca5bdc56d16190dde01c82af028e08ec14e8376955f14c42bc9195252511de557858c86df0ed406d836e881f405c6e143fd96f611dc2078b8b07fa2e32207c40f08062e7a45bcc99116e32544508cec916f227c45b8ca4993322cc458889919313e6e01f837b04cd3e6673e8e11031238a2742ce851f3219147c04f979e9e02847354f7b81423d12742c6470ca23de26c2cb391f363dec32d8f969ab71bd433f4d5587524a1268fd1df064925be2e991872142266a317c03b221601f2314c62f0c5214424a8c7c5210905b64a8896f02d9345e00a86fd1a4e1e943cc835d06b6126c8e782e7037221642264c6592ca49fa536c03914d92b4e050858e802b028400a858f814e341200ac01501423582155c36707be2b4a00acd27259a0d741ad8527014200546c2849b05d6482c6aa844d231605f40d58513102e0aac68f87790cb617242fb89d1137615242738d4e802b349c96680a1007a467c1cf839d07261eac1d08d39002a40ec041915922ce3d9c6ad858f1a7e29b468b83671a2e35543cc87ab06b6353c2b985610af23192536c35b06c2051c74240159a4e4b3401e80a1233e40b469c822906b60d841ef80151a2e4b540a38a6d01fa35542ac817d1a9e144c2e48655189b17cc4e58ad59f7a3ec40c040159a7200f43cc83930f560e841ae835b006e02dc1b3818715aa2b4c8398f67008a00546a7858b1e9624cc6268c530b46037a7efc0391fbd482e1ae835b09360bac2254d8585d636128b3c5df06ba0d848b352098a72437a8acc1ad22b147b6379925e94db051c53651cf86ba0d6c24d82e70895467e8cf8d2c854f0e7c1c99183239e0ba4153518b86ba0d6c175918aa3cb0c541a551cf86be0d6c3498264a2cf07740bd4d8586ba0d6c42b81b908a50b1616282cb1b09360e1628d6080e301c4035802a9aef010c17691829ae30d748b381a1031635c46c187f31aed471e209840118a1349e05080ab1a4d46e628085f8a36f256412151b18452412e01b904aa34f01042b68a6c8ce706ec339519f85d2460a8c5c84d089946161748de6a3070d7c1ad869304cd460634487710e11379e14e8de6a2cf05f40ce81851b0645646bb515d939a17ca339c8570ce5456e8f8899e9ecf0d7c1b08f66a2b3176431c51519f7a117a8a3c0ff07920412235c00d08d5449e34091810c15446e34085590979238606083ed11c142360cc908ca20f213c73c510381c2003c8f650e98caa1522868cbe5265a12b413150cf859245e2865c513254a26dc5174837a35620dc8c650c9a27618fa862c4c1243542fe277911a906f156441b509d8f0a427285cc2e90d261e1439250b7a28a010c25f86810d1e1c148919256a1670b246e34a17893a285a852c68125f9118e28984628637175418d509d90961c92212c0b70905064e0c9836705be20942124bd9a246198c30588ed0aca21e43d643bd85920ef2507c0c111c10ef61ef83bc935312bc2e289a9141d2de628c8bd8914f1394025828f23164532212c425114e1c1a59ed14d1eb21c221c0cb3d07022de209cc519027142660cf85faa12b067c846c82f0bf533563f4857919a9422e8568e64a11324544988b2ca0ef0b3483b507f8b9a46c4852507b833a10347f09290a0ef1bac344877125fe1522839c03d1e2541c629588670c9a15e4311506f831641b601a93368b57126c17585aa86e31bb41148370847b1cd411e89b113f541ae3f48ce4a0cb28a44e54a2389be1da451186dea0c31a0497546df89c21b7a3a4c6ed265e1d2282dc6cb04851b5e36486d7242d288e4d08a22a0af156497550558f46216a808c6892021413e08c858c877b) (ReplayFast.packedGroup 6 0x1fa43b7835f8af2336a02fc05f1a8d065e2e28aae80bf017c69f8ad3002a1bf483f405f80be00f4569405f86be130400a86fd000a1ea43cc839f07260e84696858f00be1abc34b877109be1a2465a806f032d163e1af8d2d002a3c4c1cec6fd0f521e64344869700150d7e00a8005073e0e741c983a106ba1dc41af8f1301062bac81d83df1a720b9c6f3858e86bf137c00a87710f5213041cf86af0a421454002879907261eac1d0805f1bce0a7415f87f70d02353c2c58f4b0dd61c2421e89f500da12d44de89530fd90b164498cff194d065e7a58bec800b1adc0cb835f000a0afc6b882c48d6f0d7c0cb80050d6e0b4c6c746b786be001416d8d8286bf0d7c6b08197000a0b1c699435f8dfa00546a342a786be0d6c021825e832f00140cb82a70dfa00546c382cb1a8d0a9e0cb8daf000a0a9c1698d2c854f00141668dae832f065c1538daf000a0afc6f382d31a090a9e0538daf000a0b4c6a34197800a0afc6f382a6800b2b840028d4682cb0c1434f8748800b2b846b38d17259a1d741ad8305000a361c01a90a312da259448c89ed032e05946d78d6d013a278480c8e791afe05f440b87b282cb065c5708d17060a4b341ce8165073e0c543cc83930f0a42146dc8bfb0fd2367a0cbcae11a2e1d749668d67060a00146c390a312ca27b44b689190a661d2434c80350f320e4c1a38345032e36bc3c28717210a1a7c35b84ed1b31065e1ae835b0dfa278480c82f502fa293a002c6ed230a0a746f38daf0fee0b9c28e86811cf21c244f689f712ca246c15b82b9000a0f7c255808f1af236948ac81969adb00d468b875d06b60d842558da5013a35fc8ac8d7925aa062c8088d729acf40d4570cad3002a1bf468b92cd1ace41fc0508d3f0d12056c7ac8ae09acf028400a8d2d229634fc6ce926482b701440ad4d1782ca328e6da80a11acd22fe34488be9187112411247f780761fda3d2c35b06c23f7a31cc0a11af105967f98fd70eba1e641c98daf259a1e0c84288c31a8e1bac28e907f1b3212bc028852d0f4a361c344803504521c2410989ed13ee259449d891b0576170c0b2808f1af205f431c47a59b7236bc3d2879906ba0d6c6f382e7068e216c73c8d9f104a1fa463d8c8b07f6328a461c0a10a4e1bac6b6851520fe34fc26f908120ee152469689b71a2e431c4618d38a103197c6a7507f8f52452c5c64ff38f024b32509c689142504e6257852d02713f5e56990349f5313742a44f178d223c5a03dc05700f53e667cc8ecb9d96382a7cccecb01563852507c5df141d3cbe773865282ab05540a84beb99e22faa782cf4105963a723cfc79f0ae532de01d8cb69d7f06247134d85858e3cba6a6c273054533c60508d4c99df143c01541a5834a38ea65dc5d90baa032a65bc297045d1b2672380ab1d2d1af636486bc996714343064c4b84621eb25f9c0f71d2d2fc630c81a1031e389a5f7cf051cfd2ad61678ab495e70c746c2498d80ba14dc4c6422f845e098a366c6cd17de3afc0ce8af297df1b347cc4beb97d6390c0518dca97d7029c0558dc093d3028483f46d9a1fe39e20aac155148a312a368cb3b09a614dc25646c58fba1f7c473443d8d8a3f5c21e86c10db22fc2362cfd7087a33e43628bf48d9327a43648cbb0d8e32e2366c6cd0da238240c78e188da3061c84046cd83363afa35bd26717d61adc36886cd17e52fae5f586c10d8a2fba5f5cbeb0db233c235eccb30d7a33bc3698cf08d7b1b0435e8cf2996732dc65986bb19691b2636486cd19f12fb65f68fa919e63fcc67851e988ce0fc213bc7e919d503de0568e6c81d703dc075427384ee09ca41ac5151069295e017856114ad1bfe28985c92156191437f404f8452013c90b51e7864a01ec2a684d3167614dc1a050f1a1e2479a8f1c51923d119260e686490b8a474e2708aaea2431bec28850d38cae208c3dd41c98c9e07223f7c7ef1fca1f0438e507f815638fa139c273005503b6076900c8aa7474c1ea85870aa605ea405c80b1109400e2bc864d0b6d3ee68af92dd0f5a1f4c133424b8cd2212c3094245849600141224a0da57a3ee415a48338dda478a0e4c5cd03921384294883304da27640048a0c992f1e4c80142358cf208d2638cc7107f6325a316c62d23a52e2e4e690c71715377e0188dde89c71bac114870d21a60aea0f4c52909c5045608a863103d1411693a83529fe71afc5f74bed9fe641145f686b517e1411636786c319dd3fce36a86bb0d8e2faa76bd00108de3b5a45fd04512be22fa78bd1fb1e2d3f9e2b48571214d3a160ef81e11201316e379925c980b05b444a4bff83a641fa565d03925212a6e1668fec8e9b0b8453d448b816e061c07041fb825a07ea09cc0510271121e2a8854f02f1107e8aa91210569105612691c88823104420a841f0836316a20ac411182210745ff4411882a10642088c0486531d347f3432189160e2c243431d8c2a2ce4742431986420c6454d831d15450c66194831915950c8655c8a9906422aa2459c8931fe622cc65051e780b213b401e91af00f6401c1a08b3aa39f00f48e751c9807a13b402c807c9127219444942a780860a9a83dc51b20f52b8628a8ae095c714545714a2f8a2628ba8e2c2e72439470625791c0a30703048f34d718086460a1b7c7bf06dd065e0cb8d70a387176c8e14eed8f0a3bb252ac1e114a9)))) (q (q (ReplayFast.packedGroup 6 0x16436848a1914222b2536c03314d90f5e1eb900a80bb14dc02e4213859a084a039c06d00e53ed616e8fb49f67145483b4b0b80662c2a53cc03314f11db628a876c9af70b4c6bd48ad8eba22b27cec51b1fc53d960ca8f6492df198c4b74b118a3242322f3c4e70bcd29b61718b1090c31f7443048c78a32231a4ebc4af13ad1f3628587cc86d729b41b544a785aa129a7b3c1b90c1d045623c820f022907ae23c81ea88e711cc8344f2f88f240526b2c94912ce3592789c3df1f893ba689d90a89d9b1f841d383ab0fbe0c3c3ad4b9d801e090a457c0a71bad1f5630091d90881168e2ee912087870b34457413b821e0f0c2d1813b0fa9176e01e85db15064a0c25c4b7da32a4aba454ce2d1c2a062474b42ab85562912208cb9b173222945ce4381915201942088b7d1ff60e0275fc19b20d93a0604185d91751388e3cb90549bcf17240c482049b7319945624c3b835630de0ee927c9857196c7664c07853a01fa5efc52317bd2f263bc8e74913f359c81e875091332f2444f8c2b113230a2458c5ff0c0e494a44fc89f116230ea5e4cc33186e226c613432f98162f241978c069b4b0d5480d4d9d8fd21984658467b8d5e1ac433d88830a721d5a6c9d1bd1ff2040a6c7c30d2099343e295911286df0f4c1b74b479a1e3afc73645b3968e16a42d98c1e8c5b15943068557034e18b26c1c2d31e4923e6041805511f135e627686ae9ae73b4c0db8f5082270f4c089807102a520d6292883491bb237410e4d7180b61362261cb9709862e426b6c025003203f2140c7e105020eba6b3c75105021d5a6b0c67d0055012e025812f00d1303e01e84b8948f173452348a9981e22a26a7c84d06f60bb498a436f84ea0dba69fd20b044127be4898ff1228a27ba625c56d14f915be42b856e8ca7175c40286108adf194c2b78f2e967b210442991ab0d2615a46258b3c817f0b9c3dc8ff7017e20242b888588197061406580969a73071410d46138cd24d7a119c885228106463e29344819702840c280cb013e3bc2065c19b014239e46878191030a1adc77c8d7d1af203340be80cb1dfa08cc77b86131e0615e4270844113462714677c7e92006036466a46138936213c3094233943634e2065c03d1df2126c6be8d790ba6199428388ab05ca1834112822115e2020477f8f030aca05340f087e90ede3ff406591331f7e0abc1198cef096a00ac33f8b310d4e1e1a69cc03d09da01648a591af239e051428492008c2719a411086131d8615ac4558b6308f22d94475442988521a5a244c1a70aca15ac192805909da00f4282850d0bae13447b384890f5934ce3a188ea9a5b3f9450e84be9a2f127c57d4d0f833a06140508efa9a0b13842204cff8fd2400a268c7e30fc2134267cc31b0bd133563f4864d0b7d30f63c0926298271a944bf4c11a24643aa1b6c0dd06d9303e6098c111122303a609c89d112e30e2454cc3d182622a461d4431808215b42184cb589ce19543954ca7a3f6316a629c5d30cc625bc3054bfb89821a7c9968cf897bb1bac1668708967b0bb47cd4b098b8a208c6c945cf8b9e453a570c3f7089d0b962e982e495a717145ee4a5780a21d62527c0b714ad27fe2ef817493d32c2473d499383621764198918303d925ee01e90f08c6748bc8d4448d8dd6488a0d2c633034902fe1bd8041003a04147cd8333018602fc8af8f5f091a0fac22545678186159a4bbc58109b1159e01f81bb06f6159c082456f8a1615bc8e549538fd232f249fc64d19a9017602e86a909a9238e28990fd0a910bf634f82fd0e9110662e29177083217c246fd23f13e51ade35b8ee88fef044c0a847ed91060c343ad47c78dd60b4488a47ab893a23a23d4c6f30f021d2a3acc6e50ebe138459e41f78ad607da38bc7e915751ade0508e228c73010425f91c31e2d18ce1698e808b2b03147ce44758a721dfc86f43d187a2238c4a843ef93d239e21b7c47511bd04fe1b7893f027d09ce01e827320450e3e1dd897b12ee18cc4c9838f026905c60b883ee87971f1c1e590268247048c96043a18a9a48121cfc82f15c50e762528afa86bb1b94299889486b7362c35b805f80be0284155805f06b6369428d835d1b0e46146f3829d0fee36bc15f82e70d0239e437581a1105e1c344f689f71f7a246c4f08003013a117c6bf8a6d1af10d7602f82ab073a0d746bc439d94da0e821aec05f006a0b2c155835b1b4a063428d808f12223ef404e8d7f0f4a06d47d98e7886b70d6c1b092d507410aae01e805f000a1eac1ae835b0e2e35cc1ce8daf230a361c1cf8f67250a020c2878d790e960aac73c439fa30a361c16582290f320e4c7a58d730066367c002835d06b636646ce839f122225542068da507421d648ac8e790c720d9c82583df04861b3c62943a1813a35fa1cfc051095e08a401989651f9a23cc85180f3016e36d46d58f631af10e763cc83931e9600143d4839f0dfa0e8483f86af0fda0e745f6869705ce379a1d0c6fd0e2e39e483f805f0e2e35cc01982e30a3a066c04789111f9a24644fa86fd0f320e4c7a58d9f000a1ea41cf87ab0742162c6cc86af1b3a014421680f31b561bac3f6839d17da27fc25a87090e1a1dbc35f882f1b7216543318da4873b1c5c037829d20e60e746c347ed800a1ea43cc843d0d7a0a7434b47178142017a35bcd8b00be028404d8d0e8b1f) (q (ReplayFast.packedGroup 6 0x287a97fc7791d754bf641486870e094be61769268a13338742b0909898831dfc620522da28a010c25f897f24594b263bf92c8a5df1fa466d52e58cbe2b9a58ac5130c8a2c52970c1b5020128ce2e48a32a5bf06ac1f68176a5af15948d5521b834a486a96ac65f1d614b4e00d92eea3eb1bdc8fa52d182c2334a965c84b0cd21294476887d007a4b2415747e78fd61f9c7e84aa58b8e2a92937c03d0f02357c75b884b25921294334926f055d4b264258c410cd21a4434684b525f14b1e3b4877d1ce548c629c863f0a161d6a7d7c28d0fd61b823d8c507035a3eba362c84b0cd21ec436292310e414b0e2b291df10ee239c47692b189463d2a94dd2752451464e348868d232549a63bf9268a52f33e4308528d94d23a82941c5150a263ab2915c43b226536e60db87a51b712ac63338785156147fe175929a9563124c55851b98ada10828b9c5d90c2545c6897899b036e3f640ef858aa293205c4e685f0a277431c4e6882f118e067c8dc50cf8166120a83bc6990ea13d1e05b8f46a0b3032494b504b838a45ca23ac6f308e93f7651688749f5f326433281dd24fa047489d863c9107220c3ab4e4f84fa35e2725c367006e26dc4da89572505392616686892361391e37582cd2301391634f92aa9c8301446948e3f91f6140498f4e3b89ea47fa705cca7233537ae01b819f05aa0d9c5ce82d506ce4522695c037245534a60c380b704520f7c47b894b229d349e29c91709a4b4a3473a4b13a6362c4a2d1c5390b4533463c18fae999f049c0714cad9292259c7e24c418de646a23edca0309fd1f6616f882f03322e2a1cfc2df073d13163ec87db09893086060918319592f8629c92b120c52a963788982932b14e440288c892eb0d9c07141fb806e07ea464c5391bf23f74288406780ce028472040678142019a3a7c781258518ce09385e6834b00f414e92c4832f12d431940679c7a14840538d271b8234ac26f92c7032e392c28a87711c8a2df472480670f060694375829d0e9e097c72392bf1c7d1d3e29c85d310f6198c4b78635216e15d41b4d21313d9097e1738dea80cf39140d2829d1c961bac3b8851500a2137c01e8d2b0a4212bc6938e4f0cbe2c0c3f49223136e26f44da85c3218e27247e6842d252603cc2ba8e490a720da48a28d2d00ce4d0c2b292b50aae1a0401080290186031c382870921c2054441282bf1191019e0128027160e2c6c55286b90e0a1c240058817104a0afc03384b504be0ccc308855720b2457c4408ad086d3393c7238671104618d443288b8834b392c375851509be14842578e3b034a41dc4f686410c96197c7e6893b1c92393c4ca9292832f38f49638781032e1d3c727877906d11d3e71e92c71daa38ec3c086f3032e1d2c71f82c90452029c6e084df2592267c4ab8e45109646a462986811c92412c9398e0b233e1ada1b4ce450de6393c3f7865f0fd22cc467291ed0cdd065e71e92c70f02137c76a92c9134226e44d189db138a267c4b389571292391471d86f30a42391c87486550ef2393c5378e3f06d21d3c17c8095209a065c724474f859208a472287810de6433c15a850107b60f7c35b8f630aa6392433685790c3a33446108c4110ca0cdc3a7889f17c21b2c6674369859208a46928d290d461acc35f86bb242e0914001836906ca117c35b8f631c9215e42e28aaf03aa075c2db80951272156c4ba52c99c8a1bcc02884df085a03cc34c8e490a721d4443d8e4f0fde1de432f87e9166218a467252c789be393434f87692557014495552c585d246ac3498565245e1c8c41f911e834b392c71d81a50dd64602961c2eb1082498a59ec2ed167a1c8a951c6eb2546235a960c87b0cd91fce1ed83df0fe61ada95fd0e9256f43e43e352b385f22ad2955c3050dda343a953c2c91fd938f605080ad1c794a8e4b289ed230314548c0529fa3621ae4121505ba0b646c24cbc9651f9a45e44cb842ca50b1a243ac52839f9a46c4933c2430d7210b292ec4dd24e5487e2e6921ea49724dc07343f590260fd290ec44311a143a628990e8a41713dc4aa8965057548064978957229147a64e7893101c5472e4278c52a3431a043834b258fc22c928cac2c9236145c643d889ea28317542b292f6a25f174c92547258d261c9286ac1a121a944860d68610a23f098c13082310fa61eb288bc1a901f5444e3e983c7204d021e2228086a21309e481e488b9262222a87fd17115051bd637a8510a1fb1f3c8844b8b8a322e2a878c6c70b8103a67b786431ee1038e074800301c543ae07d91730bc647a286fc80f23da25e285dc3c704ae151213ec27d050600aa854d117253e222284bc0330196023a846c4af0b8a44ba842c1d30c9a2aba2edc5d30bb5420602b8284a0ff14740a74d339a6623c2839c4df0a420a1c95785790c9626d44dc8fcd135e03cc26280450d8601dc09385bea0d3192c32a8e6f24be39b282ac49f11e140ee88f8e7889fb42ec27e47c190061f048d0442b9012119c21583f0a06b1e841648e60a02b4b5c69b80a11b19402e7a6869f1ead3fee3ee87df11d13fce054809f1c853f8e734809d1e193ed62e281cd155d2cae01b8fb48f4b1e945954b0b85c62c2a309c1b90c2532d62898cb496131464584436d8f7e0db23e3c5190f8d3f7e3c1839c94df0bac53742e58cc60b927ebc3b5212d22b6961835a8da3) (ReplayFast.packedGroup 6 0x51c01e8335194e009453384b501fd0cd608582d517e60dd40a38e95084a06d44029015259a353471685c91cd237ac72b828b00a214b46a28d49007a1bcc25f855905f608a41e884f722f245fc4b58965038a27444b9924d0bea11ec40b91ad06690f462ac85c9036a13840a380510a5a12bc27c85f30dde1bc44e5891d1f9a2b5495e84c9252611840e281cf0d4615dc926821d0fce126424783d11712424c27d48058c82195c112849f1d3d109608583751d2a138473482d517e637ac0a38e57051600f49669015155220142128ca7003e0bbc47d8fa4884b3a540a38e99084a48941ab8e2c900b00f408582d517e60dd40a38e9509c22aa47348deb10092aa673c817d031e38b40df8ec5263a3a641e285c50c86086c54cc1c5155d201625f8e9509c2395c734828b17e6109429c880494770be4564863c900b395c734828b05de201454c88fb85f6424c55444259d2a130474c8161244a15e471681a91d8a4c741e38b7486eb042c72b8e690516014416a8bf3259a40542578e15006e28ec2128e950ac2404c1ba92eb0d024d5c74a84c11d3248942bc8e2d035647847848baa86eb39a45f98e571d2a404c6b384f709ea385401b8051095e2e1c7b18e2d016e0bec11488fb12da0dd25c3ce951cae39a414584c11d32058491286430af238b455781ab012a2dd48498b86a6af3d8c71680b70582013a809ce150ac2014425786f311523d8474c84410c8615e44cf89a3138a16e40678d2a9acf385474a8561006e014429684af15963a647b18e2d0b9202dc1148d2b11e6267c49689cb1a4b48dc2f94a3b8216395c70a8e690516014416a8bf3007a39e46b3899f084a3a540798e991ec63902212c4e11d29042e2128147007a0b5496690150a5a014404f8f2d1ea23e5c01a851b09c2042c0da8d4d1de206342e492251ea6349451d82cb011d28ee48889171f9a274426385f30ab2165c9758a3b194d042e04f8f9709c2146c7968035259a405473c93650342023c48889171f9a27449be81bf1de217248098ca702162b52809c6f3097e15642fc881705de1c8a212c2d50de6027c9af8f2d1ea2067428d9013084a3bc47b08f5324272b2c7cb44258a36067402884af0849404e04f84e11f2d35360da81470072020c06082b30876353427d42d5a59a4054260937b0efe00f48c982d50a0e404c74f8e951d3214b402884e10fd24d8c2bc84c7070e268c2ac89c52005404e9bd877f007a130480a92cd23260b542839379070e404c2ac8641013e48067a98f971cea15e427087e9242627042db4b1782c24baa16ace79162e39e469684c105aa06b42ec931b268a16349008e571c2a3a7c74a93571d314df6028809f1ea603cc7cb537ba59a405426086f3007a464c9bd88570372141c38e86910d1a448c30986110c1e159425a91df26fa0fb49228a7f041e45ea9bed3791d2a138484251939f62464a9bdce7926f62c5e7b18e41013e2c5a9bdce7909820b540d685d9263645a49a2858d240239a472b8e151d323a5474f83670af21dec6345201813e4d7c7968f531f2e0d9c0cd8b9085ab4de47348e571c2a3a647168e9505aa0a2c0c380b706ce13842209201133d15762ae85631fa14de604f935f1de23d4c7cb937789c21f529bac50524a61c725cecb9d01cd38fe3798c4124be4212694c03704520f7c1648d29016e38fa9b9c4c10156019c0508e091c22385c1ef92731c36497c3328ae70a8e2baa9b8cddb013638529b7c0cb0849349632086571a494db679680a51bdd4dae28d83df20da2b54488536987be2b52720ce411c593f8e7f98fe2a6cf027c7a9846d1de14216842809f26cd42167a98ef11cea42147cb5367a6c63a629b2c09f05ba3cb29b1ce2d1d3e3a54842c5cd21094d7e70a809f1da54d666ff8dfd0a36171432185f6a6af15e43f4836718d539062578e571c2a00dc05b83df04520b247205351806a00cc7685347831e38b25c8c57917214d161c487d310a21842923c0b3248d4cee065818b1d814ce62ac9002a66f03645d85193807a051c0db8fd90ada244c2c39192a4273d3c2709212962f1bcc92f8a550a0e3d848008e791de20bbc7a28b16864f0c9c583532f82461632994cda11b3e1eb298fc1bf1de14c7606081a91ed128160f08a049193168c46453179dde3cf479c84e124494c560e0868d00821bcc29c8df9113e220482484ef09714c4e37982eb14de30f4703881721b14c3e36785b695972b2c22042118f020bac1dc81ab23fe466c14c82a1061a478410848058de6464438f87230efe20123ddc6570f751f063e08beca13f195c32e8f1e9bd7351c6a582c10586395c59e8e789acf24bc4ab8dea88eb11d443d8d6721220c3c31e83a5213d4c3604191e10a214c2e5d3811e8187030c8ef53098fd230a2402c80510b949a674d92691d3d3f0637982ed1f8149e6309878694e3020c060831706b6010c173837b0bda29c43479278a2e3063404b436f844208941b7835087d73ff43d683af07d6114a7dcc29d18110cce2b68332998f0dec0da8cc686670b9c19945ed91c241242f64b3da35615c42b490ad0d262cf26cac14722e11b6e0a387fe88731b6c21c87e690c7176402182e70366365443181770d1e00a406483ed1f71436e2e9808321b6325497b4333866606ec1bd801c9ccb0bb473253078de61dfc3a84a1f9102))) (q (ReplayFast.packedGroup 6 0x267c4d18957138a46c4987824283ab08a41648367006e11042bc864b133e268c4ab89c52362090c34086cf119a12fa09ac6f3016a3d8405085211042130403081f1095e1c9c7088e0d1a2a346470d84df059208a470b84410af2192c4cf89a3134227344b389c513b626e42088e190a26171455292a507060cd430e86ef012a07540eb8e2110de0ad42528a2d07b625042a984c3083216e462a83b50269130e2af855b131d104670b8d1b0de63d8401e8781035a1764965931b1a5a38842c683bb8ef24bba05ac0a1016a38947068e5309be02dc72c92731cba0eec72d83e1a2a2379a1ddce531c4a0f7c6978781259647b452a86651cc60e7680092e4816b028402888210f0212bc37980b5006e137c1ce92db1c5202dc69588f3123e267c4e59293085a15d434c89e924e6379c73f8e7d0a7244c459a8754873b137c3798781016a028402884af06ce0a241ce908303862e643bc85410a8e2e4c6948e311c722b2c3338e32873b12bc028828906ce00f43c08d291a464b2c6968e39051b1de43f48c76851334a471740b5814214847048e1107be137c1648e1724e6386c05a86cd1c32144c2e48ad50caa272c23085f71c42205c1ce40b58142382470b92731c364dcc52a9000801f39e4410803d0982042c3c086f3001e3d841dd80b51cae385474c803706ce0b241148e950af211044cf89572362090c34086cb097e058463440b5904239e41dd86f31ec24d447a280b51da23cf40cd82891e7641ec79c42898de63d8479e8d89007a0c5c1ad8781098206b42ec92cb1e724c6c6968f430af202e62c687e9176102d63798f6100a239e42608781095e10440cd8367083a130c114842509ee146c6d18da71f0611044cf895712ce34ac8d88243057602d405c868b0d0a0a2414683e08987066c7bc851b0452109220ec03d035a17645cc91691a5a2e6c36a86c70d762dcc5ca9109172d10463798f611cf23b7c11484111dba146c0d0808f12223f342208eda88231bcc7b08edf1aea014473c803d062e0d6c2608781095e06b42ec92cb1db64c6c6968ee5088215e42c687e9133e2ec463588f5083a02cc9298cde8777138476d8f39006e3a540cd803d09b612ec34084b90ab21bcc7b0878106ce10dc28d8f79007a136c25d868d09721f3c26081ad0bb215949948161098645a441f904108223e02007c10b00a239e43c086f3077639049a88f450e8e20140078eef07be3f2427a84f7229e05b44a789a712da4a4c2168f39057215e434c82f922c23cf2007ce791e8a01443a3880526a212bc007851b0c5634a477d462b9cf20d9c7a2935100a2208401e831706b61e04257862b045234a46be92cb1a5a3c0c3f4881918ee2f3c36586bf23623f3c216482187121f4c34892ea90330a1c98c824315be25548f68fcd08823bf2007c36700a212bc75f8425122224540078fcd1262037c94980e70b2e18aa402d3511da23b041ef82291f9213d427b851b02da0aec76e89a712d64a4c4a68edb0aea05ac22081c522623b7a3a3c4af09c23b6c79c862b9a523be221bc3671d7e2cac4458914884b0d9c01b808f16562464488895d1f9a499a1ddce79267639021c5c0951f890b5601b8367094e3bd4073410b89824054966810b084a0b548c980f70a26137c0a380cd007a148403081f10e4e02b46988d351cd6195421b8e6f037e389c2e4862907a239d492c87790fd20cd44db89bd136a26e44e689c91f9a26bc949842d0afa15dc34e838b0ab2165c9758a49194d0e2e2f885c1104220644c78905145a24f409a838b077621d445d46298a72144c29084c10de618645f884611cea1dfc43d9307113e1a6425f842d0ab245744cf44618a26209c87d8334886f051c2e29225155e389c0e281a91a9a3b1451f931c863705842c385d50c210b56212810b095e01440568e51211e00dc16a84370c320c6c7b18e271cd602dc6f389cb045223ca18dc51309be02b42608e6f063619142e2817d1cd64ab42208b7d155e268c3bc81c5138a39d48f5849f264910de212810b015a394401b8367033e0c6c7b18e271cd602dc6f3856124950c6e28984df015a484c73742d58216109405684df211e00f4966901517e639ac16a8507063639bc73a844124e61fa44d18e27138a4ce41c342d5815a394402884af0c320d9c16a84df098239bc95692731c4e06b42ec931b22d24d142c68e751a5a1fa463544258142042a1e8c77f109a345a1bac68120ad0c6e620831b0c250cd632d87790a910b567b18d291c4d042e966901505aa00f40858bf306ea051c74a84e1084a06d46a68e2d244a3a6419a8ca7004a007c07f84b504b10cd619a810b05aa2fcc1ba81471d2a10940da8805202a4b346a68e2d0b9239a46f580510a5a395c01e84bf0ab20bec114846107a2205c42685f11d3e13dc3bd87e922f245fc4b581c5138e493423d88bc87a3042c734842506ea0bec0da81470de61c7439183d10efe35b474f9259086e41f2230c9d3139625b448e82b502b24af21e8c375007a12fc2b49015259a15c40858e9509c20b545f984251a9a38b49128e990b461eb462d8e6905f6051c0da88051cae0a2c26086f30e3a289474f92590fd20f4484987471f4a008c33f43d1979a311431586290c4e493491884990d4e0a8a19ac10b06ea3a5427082d517e6405496684251a9a38b49128e99036a) (q (ReplayFast.packedGroup 6 0x22a0dec18b1bde4dac6ff410b881e372c74b8e2d00620a3c164822907be063c1238ad512a9022e73c84c103821a0402084ef152e12e40b0810b1e8a2d64085809b098213bc6fe8dff1c02022c0d0857903522e92085c40f1b963a540858e9900620a3c164822908823f3c12341a3801e13040258781062e0d6c98a80a10082130427784b90ad22a5c26f81c1014e37346e88d091b9e49cc32585c523be36fc55785e32095012e3c0800f0de6012c175849b23fe29bc6d2919b06164a741e681a3098213bc5ac81d5013637bc6fe81bd1c0d07566e58e151d2a3a7c09787e916a9068e26084ef09be02840d141bd859630620d1c0a71b9a375c3f487791979042e2728dca8097003c260810b16b239e402584c109de3d1473c84af00a24dc404d819b1bde0d9c1148d29084a378428d8dff0bb206b49a28b8e8097103c6e58e151d2a1394025410b81421bcc007810b09be1304277840f095e13043798051241e029c6e68dbd06ce34a46df8f610bb206b46e89345263615e42c68c5c82170284085840e80970a3c0188367059208a40d1804a8217137c29084af00a2483c0538dcd1b9e36f469480b51b7e3d846e8400f801e051c01c810b062e0d6c3c086f30706003c0eb81470072042c1948e7908323d140de84db097601fc8bd90bb05423da4762817d09c23de428d8ef91e7200d47e441bd8216075c20c800f06520c5c1ad8781037a3d1473c832903aa022e2a084f509ee146c0458efb1f063de41ef816d134e11020eac14700720d5c76281d5237a10bc490820500fd15062a08f3b1df600d40c58fc88a83068498b803520da24447e6854108823f2477e4541a6d23be220cc10b001e0ca40eb831706b61e0474a8e9709c206f474c8441244a269c716892703a90eee444889e83af003c0a3803902160c5c1ad87810de6075c1c1c74b05d647fc537874f1e160ee48c8919b0cd60de6150812483af028400781d70653051c489856d036e2dec85d810083af003c08584df0a42051c01c831706b61e0437981bd03ae27a45138d531cb23a8428985c50c8a0b2411483291c5e0f7c0c781d315aa118450689cb1d520be42f985f7094a116c2ac8817085e0eec975432986ae07541b58559096a247c8a4871c83af137c290872703ae0e0c19441bd828e00e43c084c10de614e46fc8419037a10bc8948fa509f6007c1bc85a3194e217438e442f854242ec77984be837b49643c086f30a7237e40a38039037a44a47d284fb1a760f620dec7810de614e46fc803905320a840de830d066e378c157919b096a10ba0dec5390de61d5450f903d0379106629c86f3094a199c826887b04460be498381c50d32426c95e4329828e39fc6af8e5d1bca3aac5f78e330592144c1ef85c915aa11844aa89b513963adc87485f30bee12942ac881725d61a041dd8363237a42ec12288e91dae0d4c35f86d5065232121ddc42f23fa4014522887d11d10e0e0a38039037e0d5c762931d03aa357c8de82a112420dac102c9a1096a10b434c8bec83af14840a384af24e611042bc864b133e268c4d389a1139a276c49389b903aa34746908e310a26171455292a507060cd430e86ef038a075c71c886f22a628b40be84c322ed07560a3803903523b1498e83c50542086c59a8352801f042c18b835b09821e04379803d001e1d2c17591ff14de1d3c1dc9191233630f4186830b0542442440b8235024a22243a88509018e07546a58d891b5235d46d68dbb0b8a0b2c3238f9c83ab042c18b835b0f02003c8ff874f05d60ee415086f314de00f48c887f103aa0c5c1ad878123fe1d3c175919b07720a84260830b046a1bcc884830d14de00f48c8812511121d4428480c705f2126c3a580a1077608146a940c7861a00f4063420589ba110433589a7124e4af40e2822102fa06ac10241258d1a0c2c18687810de614e44648df9004a007c6f191df1f7e077c2c1812487770c3401e87810de622243a885091abe031e6f191df2266031c0154205a4e638c42898aca83ab466c185823501420c3401e87811c42346c3bc8de323be44cc70b80c70fd22cc401541358b1a2e4205ac64b0a26067c2e285612522238c4e9895d0821003e007882102160c5c1ad80b5026a042c2608205007a06b42ec91691a5a1bcc7b0931b0b1a02843c0841903aa397472c83bb1cc5106673f89e900ca0eee2bc83ba83ab00dc01e81ad0bb245a469686f31ec2028426f808300a2148418b835b0f0212bc1b381d5144e3aa416482290ef219447258c770a9213dc20c895511e6265c05990df2489106612186cf049107561b3803d0f020754146926e840b028426f86f31ec208147298e5d1cb2106472d42058142137c3798f6100a20c5c1ad8781095e081473f89e91cfa11042bc8513133e268c5658d2b138a033c8f54205806e028426f86f31ec20144290803d095e08146a98ea1144e144c0cf86450b8a0b2411484611c963aa4517841112aa256c4b28fcd11e62744949842d016617cc2fb85750d32156440b92eb23c2155c8ef8877102a3dfc09b44198a260f760cf8aca840b0d9c29082c90452392c0ea8d5d1ab237947558513033e158487483b50afa15dc208895512b625947e6893313a210b407182050bf61a7435181310a02171c41683dd0575104611482c906ce00dc82d43b584520b241b380372526) (ReplayFast.packedGroup 6 0x8467378e271c1e02dc37f4045801e01140d1c12502db13b48d78a5300ba3f4a092c0c721c63d32063c0a1015a399a022c00f018e017c0928e871e6e00f41658f6f0a3600d43c086f3008a3d8c77b818d1f920de473c412589da14dc2688a1a808b031c00786f31e6e3dc4743853105963db483d8ed9028e0e0c007805f1d0e146c79b80351b361e043798e790342068c77b836b0089031e02f8781007a003c379826d1bf2286c123816d042206fc1da82eb0e9e47fc06381b52322466c092802508750ed629380a10a2638ac73b8e551d12172416483df031e139c32a8ad508c2272c74985f7102e3f7a108c00f00be05b40a387810de609b46fc8a1b048e144c293804504220e0e537866b1e1508462938727070501160a387810de637e401e808304224c3498e83570352144438e84a1054244e42ac821b044a170c40b8353008a071432085f105f2272c48e809882db1e04379826d1bf2286c123803d02da3d8c1da837985d61d3c8ff83b923220de48cd43b5848e02847158e771c263a241cec0b707c105b63c086f30a4e05b4175874f14de022c1dd919a84db1c9c28f85090a7214dc12382c304da031c1c1c0a10a2638ac73b8e8d1a7a39546a08e890452172416483df031e19140e984e708862b540b584611396253c4a6894922ee17dc4b6850313b2157c2ad881f056a1bbc310823593ba28ac93d40c78f020bac3a791ff0772466c18582a1046a031a136c537058614e428f87810de60844136836b81820d5c0d4836b096a4dd2161c0a11a8509b6108816d814239dc72a8e8909ce05b2123c0a11d1505b67468e13016a3a22007c00f02da0b0c76a8fe282db003c5f5800f058605b47f141c980a20734136416d801e13041ce86f30f021d2c1f782c3007a05b404e8e95048e15b4489919f0db238b41ef81c91d3214e48f6838d113e3a7c696897d0fd22bb2123c4e1013a0e0c7cc8e411ec23a6422085790c9e267c1da89570ab241848ca416d873a003c161838304521bcc3c0874b07de0b247218f1f006a138420c8913233e1fcc34086d90d6e3f2427a84f702da0aec4d38969085a11044ac86991e46091c29c91ed0d7e1d540488aea8833003c161839d1e3e138402884c107061bcc3c0874b07de12bc7cc882106ce34a435b8f611e4611042bc899f12ae46542088681162e31a21cec39d001e0b0c1c1800f1fc60c5c1ad82eb0f021bcc537871f187a205c20c8f9924b219c4212809d0d92352c74f8e950cba13841e687e91d322c6c65344258ce23c847218f291e3e0b2c84f93088833014400784af0de6106404e86c91d3e197474a86711fca15843f48cc9096a13846ce4419806e3c847218f290a360b2c0ce808f0906245c05b89d10d6e436421243838706395a1cec00f05863f8c161800f0f0210641ce8781001e10641618383006a39e43de82cf0de6146c04789111f9a014404e81a31e3e1adc27080f3084b3d847914419801e0b0c73c86f31c86395c3648e950a5a014411482c9033213841e68e990a723d8c71681c707be4554506894b05f226848da8754879b19647da439d813a3c821c1c09d1e0d0b0e00784c104cf02ac0334205861a21f42499044807f00fc1bd81b50282330a045c30d09220d42007c00f011643120ebc03f06f606d48298cc283ab062c0d1c2cf1f91022e045800f020e1a4c8d58ed500761bcc80a92cd03aa0bb459e8e6525f21c8c8c88cb70ae6068c102809f040a46ac37982ed23221a4c7328ed5202a4b3459e85730a9e4be450e87231e9e3bc48478e7526f206140eb4205a3561bcc17691910d26399476a9015259a2cf42b9854f25f2041c50e872309b61bf474a9269115242140ebc7e918b6009c539844704cd07560458e79040a075c04f800f01163b5473c820503ae041c26d91ab0ab21a4c2608f4f03aa3bc4167838303160f7c73a8a1d0fd20b0c7a88e3f14aa400457642c38a36172432b8c4c83af39e4007810709b61a4c8d58ed5098239a47168e9505f6075c1ef8383143a3a7c3f482c317e638fc576809115990b0e161818f26462a844c443838a721bcc3bf866708e9081604586f31ec2075404f81d7801e3b549669015020e136c8d585590d263a6474a844105f615e44cf89a3134e27344e28927257a07140eb8bf3259233fc74f41d78de6190c2e285b70b721fa40938e9f0efe1c7440b85f502fa237410d41d58116003c08384db2356156476a8e691e9e3d4c220899f139a07547a8851b034245da0eac00f1daa022c7a98f4f259a40548d58559020e4b24900864d1ce9022e056808a838317140cf88e281171bf400a8521001e041c26d91ab0ab21a4c76a803b0de640547cb808b05da3f0459e8e6525f21c8c8c88cb70eba423c73a85730cbe068c5a380a11c4e03dc2e488e28347154404181ab1ec2121c15980730cd610ac112408b801e3b5480a8f9701423b5430c808b020e136c01d8e2724e60f7c73781a301ee172432a862883471bf400a91ed2592199452a839d1ce9022e05086f31ec2020c08384db235615643498ed509824ab48348e6f2526267c4d189cd138a16dc3f48e7518821dfc07b804b8e3a205c58a400f801e406c18b835b0f02003c260804b03821a3404582eb093647fc0da874f1b4a0c2c152929d07360f1c82481008117003c260804b0f020c5c1ad93150346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33a4672889d1925030e05088ae817b224c16288b31142229465240bb8a7e016c7d5409181220e54233903308a902462298451078a40ca022c81307e1006673a865b0cbe3d6a00bc47924c1003e0078103008a405c6f7400f801e040c00b8e87008a026c6fb4017808a005c06181031cf20b240818045017a372c0238e79051e00c400b8e811c5a352c6a3853720362fac3c0809100323a641ef85cd03a614c405d8ff52002042c0be818726e22a5c489925902aa2bb4389410b8de632b40b5891f129e02644ae82f9242e480c34092610e3902f600b8045017a030e3d4901a817b011480d8045002e14dc37987811bf20c5c1ad8091020639e416e80351d022ff40c5809b1c0244142e681d304523f240b584f7264102ee29b86f30f0237e47408ed722522a740d190a90d4a1d4200bc045203614dc08180450de60c5c3c0835b1bf206f46e58017057e466c34686910176329c8fd8e95004a13ac1648e79173e1d3c0aa87ef0f5a2c1c2c0828c8177040c3798537062e0d6c3c08df923364c3471686811d2e01146e58e99008e14c40e98beb0116042c73c874f23fe126c1fb82f90616369404c82a5078e247c2258949036a047c70a4017820606f40228dcb051e00c474b85370de61e046fc80171ec23a54716804709d6172405e8e790176063c03483df17d6042c0938ad50d0226244e5871d056a205c2fc85f5084613c4320847b2552030a05ec31706b61e0437982eb173e466c0aa87ef1576329a05dc90912ce255c4a48907051e00c46a28d491cf2063c11483df1bbe2a8422f824305761a2c3428301060602ec05e836507dd005e08181bd008a372c14780311d2e1e0474c85c5008e14c45f580171c5a074c06182eb23fe466c17c868103f20262061c1031c5a01146e58047051e00c46a28d491d2e39e40c7810b04520f7c221868b0d0a2b540b58cad12aa253c4a5891f048625b447b809906ca0aec05d80bd06020c0c1f74017820601146e58e970b8a0a3c29b86f30f0237e418b835b01064c3400b851123361c7426d85e305d6205c74a8e790452190c0f382b50bea067c9b890ef0186463a15ac5590ac243bc9b841e7808e00c44e989cf12ba242c121806906c60d9c09381e726e106f629b86f30f0237e418b835b0206011401a809b05960ad47008f611bfa2ff40de82eb173e466c70387ef0e2e329a0dec045037a39e215acdff0a360ad45fe81d3031a023c48889171f7a27448aa9313220a39e215acdff0a3614dc37987811bf20c5c1ad930d056a466c4ea82eb12363c6473c43ef8de23f4215acdff0a6e1bcc3c08df9062e0d6c986919b0e3a0bac40b8e7903424d62146c4b50aad079e0208ec4802f14dc3798df901064c34288871d097612dc00b87cb09aa1a942f54103808a040c050840e82070114053800f020602846e44103808a406c05080a7008a0cdc053804501421bf400a81030a4e1ea46e38e811b7e342411482c907be02446e881d30b9a079c17c82b512d625b44a6892502de002404c41e79d0236fc3d48dc70dfa005429b83df0f023424379875524061a9443981a3150a2bac57281e70ef24b246eb41a38a6e1bcc5d4919d0d22448a048c7a90f021bcc8f685d307de107401280910d221a340d1883f12c5006662086910d1a0a348918019175110761f791ed004a14dc3798df924061d5444086a50d22068a1f7d1ed004e009429b86f31bf21c74428883f1ab6068e2e987ad0b0215942ab4103808a040c0d180a11b85068e80b81038142068a061c10301850f460e290f2834701140d180a71b9d068e022901b014e0fbc02281a31ba2149c29b86f30f0237e437e80151ec636fc6e684e70caa02ac6e083d11bae1fbc3bc84190fd2371c59882eb1c1510662e4818f08c10f467b18dbf0f0214dc3798d8f10f60f443338fdf20021d446e3884507be1a945738994834701145f581a3066f139c6e641a3808a191430a86f30f02068c19b86f314de42ca0d1c04507de191430a87810de6068c19bcdd70ef237343f487ef0cd633920d1c5270dfa00543798a6f1b8e08a40d18dbd016a37320d1c6f314de371c29b87811bf2030c17c8103261a36fc0e9818f0345040e3798a6f0a6e1e046fc919b0e3a43bc19b883920921a943e093068187010429b86f30f0237e43aa875708b61aa43528877054a4a741e390490206030c25f43ef808a003c1bcc0a1014e37220d1c3df083d055674a87e91d3d01161bc853700b2011400786f3034e13b40d191af14a63eac268878100be0f4c08c8155200e378c44143e1806a158421b43bba03e401447443b5801e04921c9c3931caa0b3c7984393859640ba1bcc045001e099c743809d1e390dae3be8bc886330d8c22a40d781ae1702136c36703362e72022c04504da13b402c8537034e40842448fab00ba1344740856517520dac1c1850714aa0bbc1bc830f1a3e0e4c0028d8b05460c621c1d0070b1215fc8e44379907e1bcc17792630e8620543fa90010eca4d3a1b5c05f143509b6007826d03450a36620877f259219a44258691258612e2136c045007a003c379878100be1d2c194882104da3cdc7438d9b1eda39e476c803505964b2c114836703363ddc696841d0fd23bdc63b83df1f92482c208426d81421e04379874b0652208401e8d431caa384c7448e7725960d9c696828d1d25) (ReplayFast.packedGroup 6 0xafc06d8147049e027c139424f9d0e12447b740db84b60afc402868100c207c41278fe51e96128c15a83f901b616b41c7c5790825036e5b08cc518d2323c2a980db071d104e29484af08790ad673c82b507de15e45b08cc518d2323c2d4841319a6235466e424f857e201412785990b5b3a1c7b78f6d20f64b8476c4599895e14a4151843d8fe63de2127ce79049e0ad67438f6f1eda03a42e28a3904a33d74316424f85460fba091c06100ea401412a8257101a0b6c74382a31d29042601e81f102c2161c2c687a7075201546bc84bf0b0e1e5c2c683991e960f5409d8109165e2a8c3618b3082131634084904f07aa05842ba82370246094412782c70fb6300c5a587ef027d04ee1268255058e2ae207ec74f01fa04ec15a44098cd2213c82a43c799b61ad466c42b585ae0bc46168c230d121ea209dc03d0b1a413c1cc83a900aa2b0a07ec06b0e9e12d4078858701fa01d409d40fd81e2161c07e82b482770b5c09d42b581e2161c16b874f02770bc45e58c2305161ea207ec2d700c2401407e80cd05e230745a58c3318461ed409d42a38af22d8466d85ad198903f680282d700c249ac40c40f18f2e49b2035c06b01e203f498882a326a62f4a151c62f237a2f4a07ec06b01e201fc34a803d01f909ce74a880b0af2331207ecb65103d03c601e8a8324ee095488482c7182e1024618406b80d6027c078406b807a01ac93b80fd1fa609e435e406b905a1e5433a806b04e62d9421e427380d601fa078ce871cae3a5414584e117ad01ae41686750cf2325c34082d70fea45ac01e855b01e22a5c25c855901fa05140358fd302264a841d180b31976144429d81371112184c2cc8e791d2a3ce476d819b05a903f601e92770e9e027c2da40f1905a00f42ad80f1028e496c25c40f1807a49dc41687a705ae1fd42ad8c0f24b603f407883c704e60a8a07ec0cd0b0e0b5c03082b505ee06d48bd80fc8b6b16d474385791d2920b601e90fe903f01ec21e481985e2203660e8b4b1806036c15a480b9d2e38542b08e948d93076c1f486c8900b147428c8e968feb0bc455c47f38b8a47e23f8c689259d1fbe2c387970f4e1fbc34b46dd8dba1b7a3f7d04f0b1a0e640918f4b049e30cc2d68b4a8fb73074662824f118101ee81e910900f5109622584248f9f171428c8643105e17c23e0c967045234ac923927e8f7b401c07e47b7902e0eda3d4cf370af23ce221bc19b086d16d674a803d0b6a058425c477d8cd2334a2daccab16c216d466d42d785ae0b6c72b449189223db23a7c74f0efa02b43a747a1a1ce304a3c0c4e7257d1dfe5468faa8efb028473745a585e2305a2ccc6690c264ae417b8c27182e16642d28c1c8b3319a430982f72572305c61385b10b322d2c8038c228ef728e44af82448ecb16dc2c885f88eaf213c8a28043093e184c21086690bae175489188f122be08c48de8ff904c91d561798c348ea7051c663474f9ea6027c74c472d862e0d6c17491450e591d1e83d8ed28e27223c38986cc8e5b1a4c96b90a68e4b4bec396471f864a12840d345458d26151237fc0a10dfd14fe29f87a11d051c5e05080ab1c991c4e7f483548dff029c6ea46f3859e3c4a378c80b110a203428846ef857e1c821b8c30506e11b3e37683050fb64a9a360c0a11ce508467078e6d168e08420d1c0c9034516ce37683052146280c39b441b8a66074c6fd934b013110263608c3286e716cc1b944058a761442201c4031706300c2028c0a8807100c20d840918a1100e5d1840317311b3645b81030d9a22d44518cfc8d9b040c45b8ca11136327213fc1ab04fd1b2e05080a71a111b260d581768d8f2bcc33581028d17141426c436b86d61a2a35dc09f1d391aa617487248d171d9c3bd8f5680572f6c015904310290116022900101061442342ca1d235519ee0da814713c50cd628983348ce700f472742398ed608e232ec51925f906968c281a48c8f13745be462d8a324352315c519243918a628c88d08bd706a4875453f87f240d217ec6730a7d0b0616082fc84c33f9413045b78a3228ca2c1cd77167915fe3f190fc8adf0b34951455f8bb244822adc0ad1fe5155e3c18ab68a2f145c94145538f7e3f5a1c0c455070115467fd8bd88a831c9c5fd453f837615ba28fc6fd1b090bf63b582fc89ef1d8c41a44f1801e459a272c2c7148d138e1d1867a89ab175431644d18a2630aa25dc2cd09c512de28a8b0284e7015c13944a1896a25ea249c53310650c3e1d5830e892341ec76c430f874e0c3c592411b823607ba243c02704c911d63a1897e876b25e4237813682d7019c78e400f82d6003c1da446783e22faa230c3a90b122632229ce2f030e385a130ca071fd609821ecc53117fd0dce5a48f35183501f629b805907f601747df807c853f0a7c1b98499029a0f62223d1bd11d110be73c864b1cfd10961fe8e78883f23c496088e8883b006c465440183f239e2152c2a518fe31642038c9e8177076c05d43fb8fc61d4a1f7c09f1d290ad65a58c031866308c3db813a801f003c8cc82b4878b0f146388c82878b0f14209840718f90f16627840118ad0d967f182c5815638f215ac16b20350a968e38c7907f63222146c1bd1cf107e60fc8e97033e38520fcc1a103363b720f3c20906a906f668593471d2d068e2f5817482d73b54007410b90f6199c4774103916e)) (q (ReplayFast.packedGroup 6 0x199c7f8455b8cce0e0c24f80db0aa622a21c1c28d037e1002104c2391a96351c29c82090706102c6a58d470b5a22a2104c2390ab625bc21082088ab7102c333828d0ab622a211cc5b50472187629a803d09da428454145b58472352c6a385b5093e042c57d884916ca166a2dac5b51d3608e43b9840b0a6a352c6a383831cf23a6c74b880b038620bc5d68fff177116d611c8d4b1a8e16b60a3859b90f6016433384ed23923eac02e92750b0a125211cce9b1d2a3a1c11c85999d3a0bfc2b9c4e1221d156e24f80da84733a6c743852d095e199c2058e2d0412127c57d80db102e213c4058e97100a17248b785f88413102c716887b0cce3a6c73c82d90ab63a5c4cd912f14aa077c08e858b0f46443426a820905e608e22adce79081638b4743852d095e18a474d455383ba06ac110434186824722297c66703ba32640d683b7023a0884462863c8707266c52a81df007a13b4810807d0d4a240487f432f8072365211cd27507be0cba06dc1470aa5018e031800f0e3e018c37e8239002a036c0078383015a39d47378d371cd64ab4334884b258e192c29741978e4a065c657452fa5a21c921c1c23901b6018c0078383081339cc7378e6b1cda399c2898a22870702b411c404b8ab212d4025423981b6018c007871f04710bbe0a3838284733a640078e9d0a5e39a474a82391d0d036e050806301b6102473a8d8b1b1a0bba204c06301b610242ad8f8f1b5636b476f86691096064439283b71cf2156491780cb1dfa46a405b86810d260b5479e455b80c6003c38f80db00c604942b9852f0ab608e636f89a5140208e2177c669109606443628725245e46a434982ee8ae710240078f951b6e36d477186691096064439283b71cf2156491780cb1e0246a405b86810d260b547a0455b881236847c08d9f1db619a442581910e4a0edc73c8559245e032c77c91a9016e1a0434982d51e71102648981471b2e15b48eb91a7036e1a448c9810107361f746dd84092051036e031800f013e3d5c7a98f4f1ea2146c2e2864301b63b4c26b819d0ac245d47a640db9ea6003c7ab852f1e9e051c1c1900b1e9a036c25785790dbe267c4d1898313b61874394872f19b2298c62144d7807a13b40d3832500b21a448f3857287534cb4355925b097d0e0e27681a7064a47248cc80590ad21a347d184d7240a0ea41c140db82c246ac06d45238dc61bba274c9a703db249c95e4093836207b2031c09300c6211c738409386ca406c3a784e90a46024c0318e750142156c0c88e6d0b8a191473584ed0ee214542738b050919156e0318e75012613a4050855b032239b22adc4e90e9e018c73a80930142399c24f8e6b255a137432285c524ba2abc2208e27038a268c0d5924d04362714707812723d504f602c84ed007a0e3c1bd8297027a3eac26b91a3150513a61b284e92035154e0da822489d3018c73480931cea1d3c25181911ea1128e7a7847709da016412c8ed309230b4c83d44779e9e3d3428e841589c2043e294810e84e71414309409380c639d43a78093058a105433480930c3211dc735864b05a209ca23bc2d31f2e192c139c77104e511ce3f084d6871f0c94276803d239e43fc28486752041024e20a8365203619a473482d30a3a18647a7838f1e9a15e4049819b0cd24d9c0d6925102c20bcc5bf40939b1a17941ad8ed31ae615b45628a7d028e27bc049443d80662bf21c7c6691b1a0d6c8eb81a7064a3b4c2ac85650d0200cc23684371de23cb41c783b6882b0d942098619014239b43b884151b8a13a495b8a2e882b1dc428a81c19cda19142918619082a13b402c82591cd607048474415824a191c73544139cd20b4c7a8901b082613b402c8f4f04b21d1a209cf510b8a39a430c8f4d00a23d3c32184e101e640e431643ef8ebe12aa1e3c1b90cd2213c24f822115e223b423c81ee877f240403e426985e211cc22841ed9fde460c0a181ec81eb0be40e2826881df016407780f508290e663c8879e8383158427381c0871f20ec8af42db9d2619a47454063815a018a15ad2b111cd0a9e26d8a9709ce3772151d183162509ce1798c26832319a40dc849f08120644210406380c62d7a12dc66915ea1d5a031c063203504fe9858a4e827b0f543de810480c71dcc031412382c2161c07892ea81b716341cc847680c7018c06d80fd864a13b402c81a701fa3eac25040fd80b20f54803813b2391036e16b806b8fea473a031c55b0e9e01ac07e810900c6048c97580db07de04f42bc8f771d0e19a416d8c270b3616746199353169504f666b8c230e060b6c16c8cdd220e3a7a06dc55b01fa048c06d8f771b32366c09e40db8e9e156c03580fd0212018c09183ef0af2335c06d809f1a8e3a7c09ec75705e5048e092874f00d6136c1f78529100a027c74b810f8dd6014484640db8fc21f741e34063896a1a54091806301b60afc16d82d9054e3a7c6a587571cf1036e25a81230d2a1a3c340810f01b615e409e8cc517c62d9466d832d0b4e2ab206dcf771b323a1c6cd8669224614744f792510c16036c76c413d8af20a8c5b08cc51fca16a43be410f9f0236846cf8e950cd2448c28e89ef24a2182c76d80db902e250c84b406382461a0406d82c7100a08dc03081f1184630745e580631696051c1c7824e80c70efc2cb810f027a04fc4a28c03143246f40318c3281b7) (q (ReplayFast.packedGroup 6 0x4c142248c9d06460cb46238bf5052e01d492b434180c6223c00b8079065e0b1c9a68777007a01ac619930508923274191832d188e2fd414b8255212212f4926848504410cbe3bb803d111e048c17bc06b19f5048e8618a071fd63f94976407980c61ddc73c882508fa027c1a0406b911e027c0aa401780c6005c035877502460bdc197832500f2069a197ce6b0cbe00f4447834f0cca4ab4197434f9cd600f44478d2d20d5048e00b8d8b007a048c02c84ed05ee34dc8d9412380c601ac00b82f71ca239b4733851f02450bde050806a8247148426f849880d7005c0318f2d1cd20b84091876f00d5048e031876f002e0d3c7a78f4d1cd23cb4170803d00c6223c2478d2d0fd2169461984b505ee06e419e8f5302460d7a247c0170a463d321a7c0630ede005c7968e691ea23d3c031882305c200f4447848f0d121c1c4f989f713a2246c869840d1de23b4c0a3834e8a47018c7a7888f269a4922197cd2d02464bba16bc9b71969005e056801680ab14847d4401780c61ddc01e888f05ae005c19784ed0a4634b42a88e951cae05542d28055186612d403a82f7037216c22a8c03d00c6223c696877705ae15443f482f1186516c64478d2d097e03c419e85878b0e1fa45b58ccb0b2e336a2d2c7e90d1233ca2a8c51d0eee3ce42a88035117d15461458f388a471ddc4028e971e7600d414588be865f0b5c03187770b4a018c3bb82d70fea027c74a91cf0a4501e60b684a0802f0b5c03187770a32005c19784db00f10cbe00b80cd00c6208c2f282d70eee223c1978e951016195c2a88cbf19521214657455180c6005c2a882d7065e352c6a38145029a00f42d8805914a62c041d18fd48b63148c74a4551802e018c3bb82d70a32154403cc079071a10342b089191e7227d4344917c8aa3005c03182d709b60cbc74a91af0a471384743432f8a321ddc1c6840d0ab2246498889f50d0245f200bc01700c6027c03cc2d70eee223c72b815505161a2437089e722f9015614587f11fca2fd200bc017028e4d7a00bc4db00c61ddc16b85e5091e208c01e88ad202a01e48bd805700aa4d7c197888f036a0d3c926843b13d6005a254c03d24ed123e4478e79104a0bdc24744998d121dd44118a110669123e42f8c34871b0674411840d14f2245c2808bd4802f06d44478af30cd6339c613821f002e111456386c712a204021a7c1b5037e03044708af30cd60d3c42c8ce686833a54447885f1d2e327c32b8ce70cd612a41c18bb885ab217c4708858841310b452e929280c70824031800f05aa1c7c1c68e731cd6399c27392c71c89018e5af82d51b1639d41a08063202a00f424782d5071a39ac1a080630412423c73a812509ba12647398e6b09ba499224cc40b1c4e149c3338771031203dc52a81910c320bcc80083df05a21eba247c535235e13b4529814d028a176c22c8b00871b028410441898caa15842e4818911c50d06104806305aa3ec41a0835d814239b21a0c06305aa39d42d68b5f05aa018c0df8bf10c3208247d885171cea051c8d78125095e14847cb865509ba028471380510b9216dc17f84f713961b8c7398fcd0a7221ec83b842c865f126424783ae85ab02b410442b592360d7211cc4af0a5a18a2104c063041208e473a8d8b1b1a199c16a838d109615ac2b2922f23521a348ef855110f20ad216ac00f1eae14cc3338e691ea2146c7a782d51cf2213424f859b1de2036c76984d71e9a12bc270933d133e4474908852308190b567a78f51001e3d5c16a8ed309ae3d34270933d133e4474167840c85ab146c0078147037e3bc42e482d51e9a14d4810832523921a347d142d5801e3d5c270933d2382267a11cc20900c6027c74f82d502fa08e42e99168847305f43338383109a127c47688f110f221fc11c42d580c6027c74f86671a96351c104832f0a0e174c1c6884b1cf245a42ac83b7036e38b470a80b7245e46a4340869305aa395a197c063013e08240078e95065e3a1c29a84d720420c940a38340865f003c74e876b054b1384722427991da23c443991bd054908e62cd91bd15c1082603182091cea39a411c832f1ea209e41728e788b5b127c33380da84f3062c0cd8278865f06740c68279a63e3b4a11cc063041239d47348f55047209e4172861d05a639e47ab85330a3a3d3c7a68051065e3b4c21e89111f9a402c27084c887a3449c25f432f8ba616b473a42799eaa199c6c68d8b1ea20f4429a832f093e036c27690210bb611648d78a5304f23efa197cf551eae39e489e832e87a33d447ab85330dca14743338f4f1e9a12bc02883d1093e036c76980330ac2166c77885c9242202dc49d899f125a272c07085f30b6248da2cdc49f0ab7199c2a943d19e9a01447a88f570a661b9428e8f4f1cf20bfc77881bf065f3b4c01983ee85ff20bc25785c9242224ec4cf89cb0ec908e66c68d8b05fe08e47a8840b1de239a47aa851d12de0cbc2108ed31cf20b4c0198fc8847336346c5823905ff199c276859b00ba051c7df85db140908e62058ef10b9239a47aa851d0cce3d3c11c849f15f6205c06d8ed30066158405b85f91396273c7de893102d20f4407042399e9a14b4257840b1de23d543148e788413018c04f8e9b1d3e199c11c82091d3a0bfc2ad82e50ba614d40be8e79247638540c38e2d03ba29343fc42ff85fe3a542b98e868b5b) (ReplayFast.packedGroup 6 0xb4c28e843d05e60c4448841c18ac20e3209dc02b002e018c00786190eba2d7c09d840b0382149c28b80a1065a39ac7368e2721d220bc5f886550b9243ea0e0c01700c6003c015813b10f6102c3338b5f0c321d747a88f4d1e9e0e0c73488051de2014441784e10a5a0b4c2e482ff0dc60d044f689cb0e0e0dd42fc413b805604ec28b801700561d7405081c11cdd04ee7aa84131ea50426276805916760e840d3402b815a00aa077c4ed00b23eac1ea8083049a0c92026c05909da051c811853707f63eac02e86671d0a161450484950a1a0c940d380ef043d00ae09d8109004b13b454181a70942069c2b2856b0912016401e8017000a14dc031902107f619a439e86a50e8647bc3d68025004e20ec40a802b009a23aa084c13b09da0164084800f09ae0c940a382ef0d1a408c12bc5351f464082084c0170f1239e409d8017000a1d7403182d916be201404f8e9710163a5470a81091cae0c3c74c85c50c861bac12b430f89da01647d585370b0a176c22c830e85b344f409d41bd904e1eea09dc0ad002e04ec3ae809f1d0e3a541528e9c827702b404f800f002e018c73c813b06463a1c6a58e9b1d2a385427082d905e63a64220899f12ae0cbc72b81bd1c5a061c05b81f885e719a42e9899b18a625bc306820711a60bcc1b941f98882476485541bda28a19a400280830bb249441db85651076439c8af85110e8a48b209dc09f001e3a6c73c809f0276005c3ae8e8703f23a540318e97100a202c70a84e1105e44ec565899f1d324a4c333887b0aea461c28585c30682296209dce79013e43947438e951d2e2014270882f02760e0c0de8e9906ae171432184410ab240e42f8413b9cf220bc02884e11a8a35240a382d9001e1c9c00b8063111e04ec71685c9244a0bfc74c86e30dce1ba4333887b0682272c2db85f90b52169c2618a2d10da2dc44698b6e868324747e6842d25261a642ba8a3b09e104ee0a381a902760bcc5c2432f8d12129a191c669007a00140a392711f62244c2b681b71fb23fc42d08a7d249e040489685d711b63b348af8221158e40a218dc5270132489c2a443119f9a03cc7a9430f80b214dc1fd803b077d0bde1b3819b01bd0a5e03f920d07210a2e41d88ea84af20bc46f88c684ab137495f421989ce062209dc8d92681042616c836705161a243bd40fd931a0f5407c406b9f861032031c78d001e1e2a00bc017001e1c7c0848125002e00f4031888f1a5a03f4007836b00d6362c80a86c11f2e197c3f48ce50a822cc433292eb0a7617f48854109824a03f400b800f00c601ac36084df0142056c73689a11372118a07ec06b002e003c7ab8f4d2016018c447836b00f33d3c27092aa80d702b4035809f002e003c031888f06d61a140aa82fb0622311a035c09f002e01ac29981250582395a035c00f0d7500b6276832e80331fa4752401796be005c00c802d1b1601ac0d3832509da01648d78a5309420a5c7d587e3200e29547df406b80c601ac3ba802d003200f444780171a5a451403c81b901fa205c455831b1f2e1fa466d80a1255903f60dc80630eea145401e888f1a5a04947cb85210cbe13743f484b719ca33ec5db89b7137a199430190c711fa12fc34087070dc202248398e6e80f31dd44478619104a04947cb85210cbe13743f484b719ca33ec4de860710b627245db8809117a0ffc643406b803200f4031888f1a5a00b43b78f4f0fd23d342708e690bca07c403581b9176e022461980fd102e01e207ec3f90a5a12bc28e8cfb203210fc21a844513da32746438c771f9a45b422b83b108824a4c0af854b10021744818407991563d4c18d835e80d71dbc7a787e91cd20b4c1798c32805b02b40318019002e00b440b88251cf206e4455877701fa205c4128e79037222ac3bb803d111e34b418d809f1d2a3a1c0aa835f1d3100b60318777003200f444780171a5a451401681b9053e01ac02c91af14a60c940d38145052e095c12a813b0d1e15942508361061e0faa035c079003200b40318017007a223c696806b10861ddc04f8d471a963a54743815519ca138433286030bfe32f474c92dd26c6042497b4079803200b40dc80630eee00f44478d2d013e351c6a58e951d0e05543268b311d320cf464a859880d71ddc17b402d80c61ddc00c803d111e005c69691451cf201ac42d8809005a01648eb8a53064a069c302838504aa1824201402d803200f4031888f1a5a1ddc0358e231cf211f4016809f111e3a540aa8ce5193a199430182190b0d01ae17b8062805b39e416c8019007a018c44780171a5a4514320802d10b6200c1798898805b018c3bb80788033018c03583410032208c1ae401980c6223c01e801702460d043ba806b069e006402c84ed04b20c8a00cc12500c601ac4478017068200f40918521095e223c00c87750a2a3e5c02a84dd0fd226dc4de89b519ca431c4e48fcd0cd622f445c84c50c2a117480c8e6d1a62056c21692930dd62a9443a869d0aee1974016434f80c633ec3f48f968683018c447801700d600f47348f511e9e208c3b787e90682048c67d8bb710be11241698c32868306340ce81a11de23b4c36d8e78865f430c25491c880d702b4035432d89ce137c7444323834e1f2c0ab885880f30b1c3aa406b80c601ac411809f1d2d01ae031888f002e01e419782c70682082c3bb806b1866)))) (q (q (ReplayFast.packedGroup 6 0x36fc2e487271b9a195468485250a26160c163840f1bae49643b48cb509ce1fa44db89670dda0c1411482bd2446003453a815906350d3e3938beb1b9a195429a804b0936149428985df037e06ac61d81dd04d21da42a986c926364b7c6de83db0436103c33388870ac21bb41828229057a049c0a983d31bae18fc4b4896512ce3ccc2ba89af13da27e41a585bb0e6e0afc175889112e2374a197c35b065e36fc6e88beb00960d3c6e643418dca0d021a7c1d30b8a191468485250e4e144c3b48cb509ce26d40c489ad1b7a37ec6eb82c71ba611ac182831a858f160c163432f86b60cba1a0c305059a08a427c800d22fd0cbe5f5804b1ba20cbc6de834f1ba637343728beb093632d41a089b7057e0b9c8639181081d0d3e6de804b1ba2126c1758dcd068306ac2898cb50ac226dc4da89cd12ce2c5440b845107b61bb4182870f00260af2197c7690c8a2fac68485250e4e29c42078dcd196a139c3768305137a3ecc5008dd309fe0b1c6eb42f39bce27444dd8cb48097028491a804b0a2636f40cf82f31ba61d8c4178dcd0caa15842fd831193a627d43e342f3a46a012c6de819f0a26373432a8561062232d44db89cd09a217ec1798dd685af025439c404b97d6012c91a82d7014236fc292807885af02843658dcd05ae06a40608dcd037e37440418041139a431c3e7839f0ab2370c8cb80f90545012e0259235014214942898dcd1b7e32d426589b4809706fc0d4804b064702846e9404ba46a1b2c06083190ae215a4856804b020e0284188cdcd081e32d42d792a6809702842ac8dcd1ba232d44db89cd00960c4458a4319808243bc8a3854502090c4641387851bad01161f8881100890c3e8fa86390dea412217dc56923850bce40b90b885e3432c58a8011102e0c6407242d9824e3b12163c2eb0f0a48a46a88ff520550b0632a8ea484e74a741a9426983ba177c149906704af4b7c064915f0421093e1d383f684230b9c2ef86c90b2a0a4a05fc1b5017d04ee17389e2824b46ac3498fe681ef06548f48b1081df172437683bd059225b4221898080fb259c472407985a218aa026c04d11ad018e1f49052809b0be466840258372174c45586650a72418c7fe4017893e213c309866911d61f7c8914005804a005c3ae8063009a04ec00282c100f2003c19680ad1ce639147334079800a005c03180250f1203bc03c4005824a04ec026801700c600943ae807d0b3603dc26b80170eba0094026813b024a01f4031859b01ee00143c4830f071d03de196813d0a4202b407b8e0f1cd60624713413d9c263a2c7158e890a4e062203ec125027601340128017000a093c26b838f0f1201f40568e6d1c1e39ac2b08210824b005c03180252372005c03180250b5a00940da8147049e472409e800f0249093e09d804d04ae003c127840884af005c09d804d0eba145c1278e6705b239aa127c0ad009903be24f80050372213c13984210c260b9428585d70aca19a41db8ecd04d101f627680591f560f5401e80ef00f905b68af8264827702840264079893e04ea026c07902da3a1c38f816d004a01e4743801700c60b0427680591cd200140078fab1d3620141c7804d058e3a641ea824f0ea638b445484e482db01e404f8f4d0e3e027c012801700c601e47a682c11ea20014007816d009a095a160c4890c25095e7aa84a31ea505b603c809f02da3d32026c04d061d093e01e86db049e01642768fab01de0f5403ec2b300f904ee0dc884f0cd20edc625825680f301e409d8e9d0d3e005c3c48e690eba0bc41608e5685e3041c26d92aa858314ac160413b804a01e4734801700c604ec4278669076e0b9474a8e2d1d3215e427081d305f613a4949413b80f214b4028800f1d3639a400b80631d2e201409d8e990cce102c43d8e2d0b923a54270848105f6247c4cf8099252607147d3413b80f239a474b85c5001e3a6c402852d0902267c6828e9480f312bc2608025002e018c3ae80790276027c7a98ef10a5a0b947a8851b0b920bc47ab900b060a28da178c02505ca3d44333849f001e3d5428e852d095e00940c685c901b63b4c019916d05df24444f0413b80f2005c03180250b36027c7a94079802e018c01286150276027c1778f5100f21e241788f2d1a9e4de2178c13b013e0bbc7a880791eae3bc428d85cd0a5212bc1b842ef8276185400b8063004a10842b6937880f3003c03c4269a2be48b41108d33158e109a12bc26905e223ac1e584548277005c0318025000a45cc09d8257013e3d4403cc0791ea9095e36d91730356127c42691ab0d260bb41cc8cb70bd21154364931b14d504ee012801700c645cc29484af013e3d4479685c50a3601e47aa800f06e23d5a03cc4c108ed00ae2d480e6804b01e4012807900561c7a092c3250d1a051c8e4825705dd00ae00b806300f200ac30c8005001e049489e838f061e04ec0508e271cda383c1ce8e6a827703bc5294125801e01e4276802b0c3200f400b875d1ea23d547348805105e0b4c0d081251da600cc21e8f111232245c28089f513a21c1c88d85f8824b44f403cc125005604ec03c80170eba1b0410fc4df1c8901e600b875d20163d3403c8f56827704ec007802b002e018c1918b5f043e018c00786190a2a3e5c09282d10eba0bcc05082d98c8e39ba10fc063001e18647a68f4f1eaa39a4769805109c2) (ReplayFast.packedGroup 6 0x11a21aec82511fd0d362e6928a8647378c22d41119d1a1da486540c38bc60d3a025c04b2035029e0dc833c8097012c053811108120d6c1df8beb01420de4257800f064614541ae805109be0d3488c8dbd001e0d741918515063236fc05b83f91b86010c36584ef018637321fcc0370d12084a1dfc1110dfe0cbc1bc43bd89be49921a6cdcd0c8e374218cc1ad0cca077493e88ab0856088215dc3bd20dd059e182856e8223029c025835b02ce04445f542a78c963eca088c4090142003c6e9851506ba34246e684e7054e36f415d91450dd604446e892af136e431c18c8dbf010606b42ec91ef2286159477390a525690c666e684e7001e374c28a92af136a26b44db89490c961bac0218d031a0e149c0e980b70b9a1c64855816f0c3e12cc00684b1030e0f8c1f2857b0636371c18082a904b60b9c3f38d2d157904460218dcd0a6e199452a83f9022201146eb8d2d1b8e0a6c32f87e9207e36fa15dc4e7001e374c2938dc3006e3ecc2b792210c96197c17c82871ba2375c3c1834c854f139c0078dd30a2a0d7468485270ada06dc7d88dd10c964abc4db90c70dd63ecc1d88dc30bae175496e419785c610f20b3c35b014e012c204816717d602840cb42698dda0aea0cbc527054e34246e98dbd1baa37343b484e70dda0c141348dd10c96065c6eb87e910ce13fc1d089f913fa370c4b389c704521b3c7f682bd117222ec6e382bf07b6205c23d92d884d30c1429a83bf0a0e370c6e3803704520b2495383670e9225a44ac929e82cf029c025840917d602840b341d185c637b20b3c51506b63754372876302ce37441828dcd0c96139c39589b7137a26d48638a0109fe375c33481d11b7e0edc8b98817137e371a0e8c91d0a4e17340e9846b0131059e6ea82a70a6a1994182856f1b86059c6df81dd053609a477441679baa0c142b78dc31b9a199430a8dbd1a06341c37e814f1b8e126c0dc82e520ba2bc43c391c502a5053e05b84e7060a1d8c37285150a4e0b441ef876d030e2a8415c89ed12d6259c0a78ae3129a27e43418687103a173c0b38737131e074498142a797d60a9c0508fb1036e244c2b68d091ba60f2c34883078d1a0c6489183d51e350a9e5f589130d02033415392711f62028428a86fd0a4e341c6818dcd1b7e37541ae8dd10c96074c2e686e5255e13dc4db89bd136a004c00680110962431c4a488fd123a26b404c816f1652188430f8309060e1ff4398857b087110260508dce87ff0fd41ff4403859a1f021ffc99122850dce147837284b7126c3c1825a822345142e985370cca418c0dc833d1156159464a88431ffa439c8af802722c50126024857b0221030e25c896f192a030c3f48326849f3fdc421824f1ff90fee4cc8e7a87f3451402185d30cca14dc83187831fbe1294897887b107624ac2c0927522be46f42439342877b3f0c1de43eda18e42da1f5c12f114d0f2e175885703724a5a0cbc84b0f0a19a40cb43bf8ba619948318294869b0b9425282f506990a6e0ee8a7e852b199402182e923561a4c962872d245e46241a4829505360884510822487670b7c8c043b18ada244c852861087434b5c8a282e923561a4c34290ad0e4641e43018cec873f1f8c239434b85d612746a8834b13be11321c8c7691d5d0d2e93590331e660d2a1c1d271070e0fb42b58565204e0e6c8ef908a81a34694068884d08a10dd6334884b18950dce05b818706ce43d21b8c56d23a90db6752864b1d650d866f2864b1d41012e025901a86bf457c1be434fa5ba457c2b887a120910cde1ea85890bc205d2025c0a700960cda05fc18d0b9202fa19bc513066e003c1a783790a420d7c320865b0a86191406180a106c10dae4f6901886c31e0c2578dbf1ba6374410485c922b50d7e0508dbf0b92003c6e98521095e144c1ae84df09190d3e19b835b014237245f5834f0cb61914061840b1ba10d3e5f58527095e003c6e9851306ba137c2a489b7218e0d7c1a786eb1b8e4a946e8853904d10d7e007836b1ba50cde050879d1baa372419b86551b990cde28981d6865f1da410f42bb860a13fa0ebc76902b6137c90a404b814e012a05fc6ed059e0f7c2218c048097012c1ad832f06c20d7c37f832f01422fac24d86cb0bca374c29383371b7e0aec6e181d70f0602fc1b641d785ce126c1a891c501160c2c6f181d706db36f410c8dcc85771bac2e485271a06341c24d83f90a260b343448e47045215bc4f689f113e60be404a8965145224ec4ac89d1057605f400384b3096209241ed83e524420d8c1d98287089e116c40b8dd70cb617c41b687bf12050cde2938dd30a6e144c37583371b860b9c1348dd10c8a17141b88dd71ba2171432285130bca3734130866b09ce1fa458e922286e30b9c0d5849b0f060d448e28dcd05f2378c27380c503b215249118173136e004c03e43378dd60b34723822913da27d44b289bd05760f6c61d8dd1066e28ba1b5cfb31b850d7e197923506be0d86050835c86bf02846e98dcd0a4e1e021aec7711ba50d3e3e38dd2865f003c37f404b8142012a179cf3304f50b1e5378eed0d2242b20acc2eb109a1e14223845480970d6c1978dcd069e36fc02582f31b79012e1ad832f069e36fc2e48beb1b9a012c0ac8dd3060a1b9432a849b196a139c2b789b709ee370c4b3801305ce0af41ed8ff682b3012c5f581b5069e)) (q (ReplayFast.packedGroup 6 0x1c0dc849b009600f400a8eb91d4e14543b886471d6a0b9433288ab1d7a1e1c69682211e5e197c0814131829e04c206ad1d7034e0c948e4868f01a9053e025814f229600540eb80a109be14840a7800700960ca402f80151d7235ac70f8ea71d06014428a87710c8e3ad418c86eb05a238dc0c383df02b6267c4db929300aa12dc2c8859d1d7a06044f6892d0e12038c3408363043d06067de89650716060210fc4a50cca0a748a2803d25d609949788565046244e43d68f4b10f20a2a0adc3df05a21bac4b38d65012a0ae20a7c00700960ca400a838f03ae053c0508ea6829f028418f8eb91ad2387c7308e830a2a1dc43238eb50cca00ac71b80df8a5e32640ee829b101e047431e402b806e0d9c3b8851509ce061c05b802b085a4a4c34e86a30afa15dc0a780e70b2e037a0a7c0b7030e0b7c344877109ce24d449689f511fa3ef41d987071f5e1404374882b229e20c40b4402b933e268449789b90056015209ed2eb245e1c8a063c2eb10ae141c24d81b925b211541c180c7075a0e6c1d3879103de493481340c785d6215c24d92d9037211541c19193079615ac0b840afa4d6444c975402b816e061c01580de81231c6c1c4856b25d500563b4821f081e031c0a7840f0096001c04880150652099a00ac0070ada103c37e801510ae0bac0dd8611058633e2048c04b029e103c0038091034a451414e839b074e0eac6a1918d062a02bc1c28fb900cd02460a7840f0122001a084ce890cbe3a4a048c52501221da409e40918212215c17580ab00ce06e424d87b3012240cc9358397077d04263b481090a4a04f605083931caa384c73b813d006e0d9c182800d04521d244b486b9236d042602592eb0dfa005442b82eb0e460b0c91740d589da00f40ad824701aa04641cb86ad0211091e02c8b3b09a6468c2848426829f053c207804b000a099a0ffc4070571053e207814f01423a3a0a7c0a1029d059e0938a8e829f103c0558067000e059c0ef832d009639dc14e8b7b1c26350c7448d411a7a1d8c28a805f0bca0c14168876d1d260b6c0428e2b030e2a844a3814e810b06b42ec83b724a23b0c929883b0aca02148af92d283bf012c14e8007031f06e424d8fb9157e1e1c3348ec305ca45cc69f41678142059a0b8c49b03721ecc45583e71fb6409a0add333240e1b42079c0f30a1214d480386d126921fda079c05909a64ccc9a480d4801b4a9c0ff9194800f001c00680a11d5d0036006800701420e4410f400d881e091c003c007081e0034079826700960014133804b13ca075c0508e610a7e028426f8e830096144c753865502b61d743bc8ebd094a077c70f814704aa38dc2e4818f07be489456a8eb51396199c2fb82250446205c0b888f1237a0f1212ac1bf03523ad410d822f8b8a2a620efc0a10ef23af426f8513033e1584565839d06ce104475a8e3712b6199c0ee8933199e088a0adc6550452137c05085270a26152432389b51c963ad470f81bf1c6e063c9b440f3800e012c0ad800505d6126c01e800d0a4e09540508d6b09be3a9c0798e6123560a743498583157e055c117837d1c3e1d741df854f03121b2471b40f38142137c028852705d6012c37e80150a2603cc19a90e91d7a1d74537884d1aa2407c1e086e30a160a64846831508b23ad2079c0a11ad60144257804b093626dc4da891d1f9a03cc75a82f11c3e49340e281e103be4af45228af885e327346958de701660a4c71b4255881e075e0508e9082b71c5c006c131000e0034207815b065e028465a8e8882b726d47e6815b009600144f289b712ce028409ece77254e3952006c32f009604c4002849b000e1494289840f01421da409e82551c26493474481c5196a26dc4de89b512ce280448e86ed04520c1439b82bd013221941ed800d03ae484471542558ed210e4292851304aa0cb42a44255809600143b48525136e26f44b38a0104aa1bb411483050e6e0af443283db03ad09564e68e2b1bce3a220ebc49b035630dc0ac8e8d09fe3a4a09ec04b000a0bac207803d1a863954083829d0d26160c7dc84db027a08bc3eb82b3062904e61dd866a8263103c1334007800e04c40508eb88263001c025840f0156019c0028131081e028474885271d061dc426f92bf1d4d04c602585130142149c748877109be04c4730829d05ce2afc33d87871d4e387c32381891d6a166c71b41319d4e149c32a842a800f103c00380a10a4a144c74782c103ad044672982551cb1001e1de8006821b385c09c8e2e800f02843b1840f1d1232d44db90c7000e1f1c73b40078dca1d8c050840f009602ac033800502ce0a747448cb5136e431c32e89bd140224bc4e6832d0872350469e85250a26126c1738fb9157e19ec17c87871c2604f44d4912b0ac206ac2cd86a10d363a34088886b10d2001c00684b105e20c6c3c7810d0262261221cc6551d11059e0b38e548857137c7d94427872e1fda209d25b2621103e38f804a86c3391c72e42ed86c219146f240ad8a6e174c9a190ed0b0244bc711404b815a012a131c4ad1f461ab41328263072e1f4c17683848813212c75e406380c6445a1ddc2eb01a221343c283bb1dd90efe00782eb23c90de60d5849b18760a4c0df81dd07d2031410d8d5502a60f4c8f241b18bb206c461040978316025a13ac4a50cce1e1491483511e6609d418a83a502a6) (q (ReplayFast.packedGroup 6 0x284a015c04b0056452c025802b000e017c0988d430212099c0efc29d007a3ee412d830d061634b414f8ac08213099c098804b00560a7400385e500be003c73b832d1a863a2474785150dd60b443b881091d1a4abc4db90c70e16205c4128e9305b61e0c252808504f104260988007001e012c747802b0ee239dc16885150652384c7448d4300be00f429c8a550cca0c640228e2b030e0f7c0ef8d2d0212079c74941df8dd625bc0f590b68263077c098826683af1e0c12f41318056012c14e805f000e003c01e81d71f72096c55f830d061634b43ae829f1582358c6a981311abd077e133804b00560cb429084af053a001c02f800f03be3a944f485150ee21bac16881ef1d46087c75483fb21f22f7a10fc9e91aa6116c04282f9069a38ba0f7c9e905a20ca418c80cf1c5e114c75483df07f607ae0c089ec83bf012c194802b065a0a74003805f001e00f40ef8d631c3a07ac759844124ba15e44d18e35138a06b42ec931b010a16346968ebb03db1fa466a9337200507ae0158007001e077c046804b053a00f429c8a550cca0c6406780451c6a34b475d83df0cbe079e3f48c8083bf1dc40ef851500960ca40158521053a001c02f800f0c8e39fc70d8d5f05a21bac0f38085043e0d7425b40858cd202120f3c6eb0a2a191c73f82d10a42003c719818707be056c0c089b713da12dc2a4870b043e190440b8783094a09e20efc04b065200ac14e800700be14e452a8665063201140678771009600f469685d3000e14e483185150a421bac0ef865f096e1fa458d89b7192a0fb20efc6eb1c42019471c82d1030e0f7c0ad8181133e27b421687090d721ad45e841039c464d0a067c6650f06082422d899b134e0be40e281ec8057001c007804b071e00ac0678e5504ce012c2938007001e3a3c744805f03ae0cb41538e8c819f099c025802b000e017c1968521001e126c0dc81d7019e244c2b6919f16f62b149268c970842050c884864103d607bc18681370eba040c7528fb31cb1040e025800700be075c007821f02063acc92e8e348207148428a84b70c8e26dc8638360819f012c003805f0056075c290800f019e3a9470b8e591d4600dc910842b0ade0a1c32882f908b63aa2067c02b0206012c003805f03ae06e401e832d095e003c02881df1c3a3acc220925d0af2267c4d18e35138a176498d91730b1a34b475d8d2b0fd233540678bb083bf040c3b885150096001c02f81d70a42003c3238e1b006e4884215856f050e197c17c845b043d075e0dc849b0a72174c52a80a70cca22ac2b5856520ba418c5788ffd268605347df8a45004e378c3539080801712d40058c948207126c025800700be00f40078d2f048e075c52a80a705ca199464a82af1a5a398c82e8b2300ea2c6482f8fbe8057099c025800706520244015832d001e3a247478e551cee384c28a82df0d121dc41b381031d1a192c95781df136e0a2474941039caa39dc1b3800f1d1e0b7c0818255021100ae025832901220cb4003800f095e14840158ea513d2385c72c851505be0144344877106ce079c751826d0a92077c4db8ea90513431c593426d809639644f483291c2e0d9c003800f1d4a1dc416f80910ca23aa412ac78305ea300a0f3c319051100ae02583290122001c007802b0a8e079c3b88e1c83cf003c12381e706ce040c12a925d0af21dc471a8779035a176498d8ebb0b1a19a463342558ee23aca081c66505ea040a123c7711cbd079e3b8808c82070d9c1648c008057012c1948007001e00ac70e8e0d1c22145416f86471c360c6472382291c1227b41ef8c64805714841968007001e00ac081808d1f66394a081c02b0a42012c1948091065a017c003800f03ce185429c85d30cca418c18c810306ce077c56c8c950b4643b489292ea8207003c72f81031c4a12dc0c3815b136d079e015804b06520244003800f007a075c1b381df1a5a087c0f392eb192e4494123855f24ba191c28a8e3483cf087c0b081e70c06091c2bc864718d6145400c42479d6644444128c7a843f3aec0988eb683cf319c6378579206d077e3c1866918d9075e72f8e5d02631454323402b800e003c320865f005610bc032878312de266c43d84a505ea0cf493a81e68057001c007804b0c82197c325810306520244196805f06ce00ac29c85d320c60bd409892eb0c1603c464b87c910b64d0c3c18adc826325bc64a8a51155500ae1b3864b0cbe1904003800f06da3adc6ac8d5d0d1200ac3c18c731c66318425a92508207398c72e878310f6129417a927506a9001e003804b002b00141624007802a001c081840f02621c5c025805f0936031c0d2829d074e0eac1df4131802a1c5c0508130829f3afc48a893112223f3448c895d03360d9c16e8035086e09b407386b914c104c602580070652040c4f28821081e017c00a803d1ad63a9c7418e611c3e0d9c098868d0d22448c0a781d703be3af469687790fd231bc63b8adf0cca1c4420241df909619a430541d78c82197c204860a829f012c02f810302621a4400a8d6b000e1a34891840f065a3a9c01e922f096a0abc56b83950a223d2c29d8ab118c61fa475e41318096040c00a80071d4e35ac207805f007a4bac91781311d7a34b432f87e918de2b7c33285fd080904c63c291a88207005438b8103009604c400a81df071e075a081c0a10262) (ReplayFast.packedGroup 6 0x372c2758e15005e04bc0238e9b0a66390c0728e99060a0a9c1608e2d0bb24c6c1e781c501320b0c2ac9250858713ac3af86e5124a2484500890b135e44ac39a80690d8616f430b85c08583001c72185331b96011c153802f0ebe1b9405b85cd03a6026448f892512422524500890b02d205bc27f8069030e0f6c10f828f246a12944278db31cad0a9e003817d035a38b405b81d31f7642aa072c0070ba614d46e5802f025e011c74d875f1c861c9c18c8e2d060a02dc153892f12ce235c72b82c10c1e0cf42ac80e101ca061c1b1923505ca0b9c24d844b043e1e1c40787128583001c0be81b902b639e2153c533123e27e404c912b038a219454f42a1800e39a414fd14b071d091e14c824685373cbc31a4247848e09b2130c4e100a245344d189db134a280434f85330ece219c16b9070848f091c13041c3836e070a133c7e904cd091e003835b1c86352c123825ba3264462123c0071c8606dc7438e6904b6051c4898ec31fca091a130c26105330c5c145c0071c86001495d42798eba4aaa130c26d043209e41304289933e259c9534279800e0d6c6a58e691c2a3a5490d805109c2395c8a6899f12ce09e41f58dca84f3001c6a5921b1cae390c06392a71cf109b60038e9684cf0a3c3448069252a1b82130c21904aa079e27081e684b72d640f3821884b3001c2b98e9a84ab001c74a4247800e1c9c3c38e9b02aa1d7c2a0421f800e3a7a10cc0071d0d085e182857283df001c0028f0c83cf001c9328e9a83871e9456241898f0a48a20a8c4a524522bd41b7414f800a0d920a2c5612129046618684e30aad043618b835b00720232055c68104210286173829d072e0e5424b91e480970e949ad40158cca48ca003c04b000e0052046c49b249a06d40a381e103864a62033c561029d0156173805480cb1e0c24d8fdf021604344248b6480bf1e0c0c8405580b213b47d581190a6e4084352839f23ae45140d381511822009c9a4402ba35e294c08c82a11f59006602c84ed1f56046429b90210d4a0e7c8eb8489150645140d381510afe30448038395217a1bec44080450c76180c40a40078142001c00c804b0a6e4084352805909da003c10b8b8c8033001c007804b00ca023475284e700563ab432a8d6300be00f4055806700aa0abc186818924ee051475d8019196230fc335809503c22f020a2c3a31d1e3ab40a28557028e1abc88484128313003c025852700fe4834894814705661d740c4405580ca001c007804b011a02ac033849b1d1e3a94273802b1d5a19542938d630a2e017c01e805500ea01bc0a28ebb0ef2191c7599299043649340d581899c3a086471a41459d4a0514086c10d026101560328007001e012c04680ab00ce126c7478ea509ce00ac75686550a4e358c28b805f007a0154010806d03ce3aec3bc86471d660a4c71a81891c3a06d4926843b03c213ea0f3c783245204340a2ceb30b8a48945578e35038a06ac8a9410d89363f7c33388c280ab0194003800f00960234055806709363a3c0158ead1d4a19546b1851700be00f489c80771f4a049c0a28e1d1bc615841a9845b0eba3aec02a93350bcd0236046804b22960432088c817083d02360258007001e0234086c26700960194015805f000e003c01e810d053a0b9c7dc81d704c219ec186830b053e2b043c8879b1aae0e6468d8d531ade21642b088230fd23332086c04b000e003c046810d00560bb42938111065a001c00785170ee215244db89b5218e0d843758fb303e63952086c111065a1dc4032849b000e003c01585170a4e04342a489b7137226bc3758fb31cb2079c72a8e25095e48420f3c1ab037e166c0ee8e0d1cc6086c2b0863283870084915410d80ca126c0258641087219542a980db021a3962088c04b00ca00ac0038e5b022213b402c8a5304b20a1c70c8037244104467508e5b0936003c28b8e8b0222070c2b7864103ce0be43c1887b20890196032804b03de452c13341ef80960194003800f011a099a0e1ce5b1d42139c2938fb281ef15841b3812d01ed0196003800f0096019405ad14b011b14dc81086a5171901960158007001e01947458e8f1cee149c3b8832d257e3a22032c0070056003c28b80b5065a019404681c31d4a3acc75d87790c8d070e176800f03850236032804b053a001c007802b0a2e017c3c184a5225221841bb81ef1d5a02347528eb307ba38720f7c2ed0387145c08887710a4212bc2a489b7218e26cc3e38e7e82233a8475587710c8d0196025829d000e003c01585170a42017c01e8109024604440328ead011a3a9475d8419066a209c71a89b7037e273484c40658222003c42f85170a421dc42a489b7136a431c7e681c300ca0fec41187e917ee1bac21686b90e09019675492bf00c9070e73e89991d6104460f3928c82130a743c1840b094a199c22d8be1040a0c2c1bb8fbf0386089205ac007001e0bd401585170a42012c02f803d065a04240888ead011a397c7528eb3016a49743238e1d1c6a4bfc3c184a52452022c43082a105323efc98e411185da0442084c007001e0bd401585170a4204c40848ead011a397c75d82c104520b2419a84191c9638d40df8e1c821314840f78ea114d204220f7c1e7022314843b8842b0a42044472d41e78caa4b52098c783094a21ec333929a821327a472c82df1d4227a472c882f0ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc23b82dd06ce4a9c182800d045225a44ac841104861ae499f42bb8bca3bac0724283827a072c2f281d101c9097601a82f683a3026c141843c8397179457f80e4829f07446f8413d829e137c15d81cb062e0d6c2f280e50e4e097442b838705d613fc21f813d0e3e0b2c99684b5069605aa12ec5e501ca09741c784270a0e05aa12ec38f0bb2184c24d801504ba0a0e170868920fe27b44b28fec84bb10ac2178261086d072e15d84df0bca03940e585e501ca09747658477254e00344b4868113420c94261816a84bb024401e85d90e4e06b48b4871f1a5a11dc16e81ad0bb245a4299813506e60f3c3b38164826b06b42ec91692636066c1b38b9b0fd21ec419e81350809072e0e5838f04ba3b1c7678ec905ba138a12ec25d09ed072e1c78091007a020c0d68477006a1c9c272819b06ce404452f843700a2130c34f899f172e4cb45f286b1050635845ca8b730166072a15dc4df0bca039415d831706b61c9c27884ff0d6e3b2c38f80b702d612bc02884c31a56267a27fc71f018d13c61c784f109fe3b24767850780a21474170928489ff032c27bd011084d13c61c784f109cb1394170841e89e30e3c01a80cb202207e61d08437016e130c27081f9133e10bc49780a70cca13a62ac8a3520b90aee26f85e501ca11dc393871f05ba129c15d84e706e50aee16e84e9071602dc7f683df1c760aea274c2dd09cf130c4cf89671fd9139620f837309c714743448a5689bf0c5c1ad85e501ca0bb426f84e3060a1c9c38f836d018e15cc21c44df89be0b5c1ce849b0e4e1c7c1b680c7098613843ea8439133e0c6428e8573223a0b9484b82f90f0e0afc1a844e3835a176416b84770946066c393871f06da130c34f84e1133e4474268843922d20c543b392aa89bf0e7423b87270e3e0db4261899f12ce137616783050dda42ba268c2e304dd132e27484c281ab035413644c589c2131426142678062099a262c9a511fa44d2261c4e1267912de299875f059a05921a5c69f09c2305206ac0d501c90bf60e281c70662113206ac1f106ca07c45f582fd04aa09a40f88727053a069406a84c2847b1bb411e874885fb07c41b28467058a11cc12a82690e4e12dc23b84c510ae1c7c175813d04321a4434f84e1267a267c4d38967124e1bb41828229057a4aac95e83db0eba1d9c0e2874b043e0bf437b87cd0695131612a838f0987079c10c44b7858a0954393871f05130864270828926790a6e14d8636891702dc0c3848b174e42aa003c007100910960038424851b001c1464401800e1002254c00726d9129e003933a8947001c9a844a1800e1c020aac00702a9127e003910481d3001c0744499800e40ea24bc0071b05125600388a8891f001c36c448d800e3c1212ec00704b912260038d0c890f001c7c84485800e344a240c0071af911f60038db088f7001c6d44477800e39e2239c0071a8d11ae0038d4488d3001c74e4463800e352222ec0071d3511660038ef888af001c7934453800e372a227c0071c8511360038e2c8897001c6dd4449800e36da223c0071b59110e0038da0887f001c6c040b1800e02c221ec0071c0510e60038f3e886f001c7b9442f800e3e2a215c0071f25109e0038f24883f001c7704419800e3df2209c0071f09103e0038f888813001c7c14407800e3a62202c0071f1d0ff60038f2287f7001c70043f3800e3b7a1f6c0071dc50fae0038edc87cf001c6ed43dd800e38521e7c0071dc90f1e0038d74878b001c76d43c1800e3e321dfc0071f0d0ef60038f948767001c79443ad800e3c821d5c0071d810e860038efe873f001c780439d800e3bba1cdc0071df90e5e0038efa8727001c7814391800e37821c5c0071ded0e260038f74870b001c7b84373800e3b621b7c0071bed0db60038f3686c3001c7b7435d800e3db21a6c0071b350cf60038f76866b001c79c432f800e37fa196c0071bd10c7e0038dfc8637001c6884319800e3cf218ac0071e850bc60038dee85db001c78342db800e3cea16bc0071da10b160038e568583001c7a042a7800e361a150c0071b110a660038e6884d3001c6a5424b85ea0542123c6650ba606b498d81dd079d08ce14e8b7a81cb001c07282471d2e001c1458e43000e351c6a591d71f6249c46e58e991c5a011c11989ef0c8219a474f8305083508ce0038fb11d3215b40db8d471a96395c119824b07963a7c73c87670d9d08ce0038fb11d32244c3938e9b192e1d7c13482990f0e08ca14cc00724e2244c2b681b7094a19a454485a104424a1c73c83f320520ff2134c0071d361d7c4898c971f623a643938269053208ce74f815524b208ca14cd2711f620f1c17a42698ada1e1c3348a8905e9039614c824701ca09b20b4c47124a90396003835b0e4e38547348e431a963a5429980e50542372c023812f005e13ac1608e99060a0a9c0b48e2d0bb245a474f815510ce1934134828f0742395a134c767008e01a44878a0104d105a62e681d31f7605a2160c0071d2a372c275812f008e352c2838e79063238b41b982951cad0a8600380e51a96390c734835b143505a600380b702d205bc0c383db0b5639e2072c0070a663a547218e691c2a3a6c372875f0542372c023812f09d6039432086650cd23a6474f815510ce0c1415382c109fe38b44fd89fd0bb226bc4e385c121ee22e2072c0071d2a) (ReplayFast.packedGroup 6 0xf7c42e900915da47d20e8d19908a614d408384db23560ba4349847304d2179402183dd24b6055c13181d1089a07742ef8211040611dc0f387970b0203248648ada83cf46ac2f2815705d21a4c2398269008642b488f92f30f8a1aa43c2833f043e05544138c4883a300bc0978535149e02dc49689331f7a243422f806908ee0a1c880897706f9067e3768305020e136c174821909de014434f829d13ca343c3ae83b8803b11cc13480d50a6611740f382192296114c0cf81bf05f6113403c847705ce0dec24d81b50f723fdc404915f1f3608c4824801c833f1d7c182819f0dca11cc134853307ba1584097802f028211dc0e781dd02e3177c0b841cf87ba00bc097830509d6011c3af86e50a32118c2f28533092a11345278935125a24cc4fa8a0122da28a48ab890d0cba1cd425984b1039e01a4350829106b1067e23982690b86172422681bf03ba0f742b0812f005e052423b817184ae0a4a0a4c7c7033e0b444f689f112ca24c488141418a3220bc0cf85f91396273c49d8011926200440704139833a4a4206dc8230b4a1a241058cf481631a442b890ee814b0674565400d801a113c1768cf10e4e05c438f816a801b00340e54063836a126c01c808d0272036a006c063014a0a84058800d0292026c89e814103a20bac0da849b0a3600d439382cb214625b448c808f22e206fc1dd80d10cd62ce413892591819052618b835b029108f604d836e82b3146c1c891710b920ad404741498136010428d85330e4e05c41b7834d028e050424d81b5249a023478581c5070a19ac2e283bb068210da0a0c477265603be28d923c814b018c15080b1001a0d2c0a391af05ed018e031800505320294229406381aa0a84058800d04b603bc03182eb036a126c22985330e4e0c14275828f0292086411e840701a2190c0ac821f02aa49640a0423d84d211cc39382fb0a6a0b1c10f815524b21d9c32b823d0d3209cc4298841215a477c3d68f150cfe008c01384d9061e189c622833f17d109ce16382eb036a126c3d9845106fe203c8568ad11e2e1c8a0a4c8a7264e132a0a0c66b2661018e22e86e501aa1464058800d054203bc0da849b04b6114c023847304d201041148a9b059a124c4b281c513da2de410f82210436199c0a48141080e074c0f4844d0432020c0608df500c60cdc159850504fa35c2075c0eb0236086a07dc5f90b2217da077c0ef08ee096c2298047059208a424981c5051206a406081bf0bd605d407d821b0442204c1f8846f0cd60e8c3c28272851311dc16480470452124c146844d07be074c2038047254e25ac4e8898b12d226844ac890b059208a424981c5006211cc13484eb051e377c26180690d02086409390ef05f615642b890ad0512108c53b82d68513205c413871d0f0a087a077c25b08a6011c23b845d05be1b9428c853305ea0c141148a9b01de45fc4b2844d038a27b40d480c10bd605d407d87c710260fc42378dd884b711cc13487270072051c144849b036a0234785866b0776096a144c477028e46bc14442a18162003416282a1000a12a2150caff05b6146c15382a10a661c9c01c814706ea126c0da808d1e16493418c86410cd607142e283bb08721b948d7836d095e46fc5774375828e00e416d851b0a661c9c23b81a1060a1bb405f839d03520d5c0df931d0ab20c6479991770b8a296c8ee40b18162113c00683ad1d9601ac17643399fc20b5e2fd84f50be90af615d893512da2a6a058c1cb001a0c5c1ad80b1057a0b5c04d833900d60f1c1f38a1b02e20dca035c2cb00d6428a19cc3390697026c197433988f6286c17bc17106c10b5e15e82d701361c9c17b871f087a340477542f782e20dcc680843685af1c9c20982e10d12026c83f832f13da1c7c7e684c306c10af616b82bd05b6026c178819d0a361584150853314360db425784c30d3e13848ba899f063244742068f7b0dda4aac9088767073a166c18a42bd81360bc43938439042e1c7c1b640b1801a14cc06a82c507ba158401b80b1008e04bc275828f00d22424483892f12ce2474527844d1536117415d849b05d606ac18286ed04520af404c83db038a1144212821b10a60f2481342bb880225d423b40b188a60b1418b825b09ae0864261869f133e269450084e7016224a44c3896709ae086402884af07ba0b1429983050dda0b241148d2b057a1cec05b841685071a7c13c425b858a1c9c22e825b04bb1c7c10c425b8ebe1a2437285190a66014427084c503061d6484681550b920b7c20384a5089a156c23b40e5940e2874080400d801a03940fec3650397001480d40e58bca039404d831706b61794072825b03960cb48eb817102d5072e2b685330e4e0ce40fe837504ba0fec13887670395097627f832883fb49c42b683390a661c9c05e83fb072210f42e681d30a3a0d0205ec56d067206dc54b84db1226475c5bd8147065214ec80290d71e164b9c761849b0de219043c3837f249a1a5c0e2867703fa144405e85c3067a2abc202425b862e0d6c4898681152e136c17882a105da475c5bd8db904b60db4143831908721d7c36e4243816602dc64c83908397219c2d9413d86ce09742cb80e6801b04f480d813d001a0aea0b8d13709850036141813d03960c5c1ad85e501ca33c404d8485001a06e442b849b07960bac22a84510ad60e0c0b8400d806a)) (q (ReplayFast.packedGroup 6 0xc1446b82cd0452004415e80e312d225ac203821f1262274424e8f6503f617cc0598009089a170c2498083038a07d44ff817b07d210cc5fc804b05e5038e0ca86e50ec2208c8f189d3139e27d44988b790e0a09040714157939e26bc7b541538ac2293c49b82d682931a24018828f0785004e0f88012828b146417f41418a320512024c12b0091048e01d8122827f14cc2d9413983161bca073c19d01cd039686180e4812f1e6404b41178bc209fa07cc56b182103a6294908c81cf146c1f040bf83520a8a050c53302c9025e3c887970f2615c496e401d943a3f9495a40138026072a00bc64102cd004e00b831706b6007400685330e4e004c04b80a101ce026c8d585690162146c2f282e90d2612142c18125215a11dc3c28723017e463c1c88809100e3caa073c09b235617941cc851b0ab20ba434985330e4e0f9c18286ed006606740748eed0d0a09c43f487670cae039c1c88211035619ac5d940e7816e17242f989cb139e24ec4988b33159e039c19f8a8a81d30f9c2f291ab02ae0ba423b82cf20f60fec13a868504e2463c3f48827187102860508d970695028604d91ab05d21a4c0218485065e0f9c9178295213a3994391918907f609c423b86030c9a0b3c0cd8b80812f46ac2ac82e90d26010c8a5829d13ca32dc0c4834d099a1f5c0508ac1067a486c1b982b306c200cc0ce8b2d0716146c32b89312485004e00b831706b6007400680e9012e38140098117013612141fd80f90b8a190c5388138822f026c1f3849107f5004e00981bf013603e6299917107220c14169807908ee0b9c24d81b50f723fdc5bb880913bd004e04d86e50e4e0f9c3af830505a600cc255840d08ee2464173896d06f20adc0098158812f03a470280e901f20d2c08b891324e21a04347809708ee0b9c24d8567049e1ee204bc09b05c6127c04b839120fe0c144674117822e11dc775809b0372126c173851d0e4e12141fd82d308da0e442ec86c922e64c6c3c38f5f1b49045e775809b14da066c17180330a3a1b9413883fb0ebe19a42368f110f6e0e4207cc0f9047a0d2c0218727027e11dc08b8eea827f19942e9853520c6010c173849b0c2606e405388ab0aca210c14d835f0b0a403c7af81e126c1045e33285d30a3a1b940cb82e3123227d41e88559013614740cb8915126224644b689f505c6066c01986e504861d7c182901903fe039a07ccfb1069503a60218533229610dc07c8361022e0e1407485c505a641ec1b9823b00421d4c09cc47704a204fa08bc34d086e045c1b981bf011a0e2c03c8476822f10dc3af80330ac206741f7847705ce26744f08681211103e68a584370a3a0a743938b7b06e603e41c282d308da0e2c2ec811724f22afa08bc34d08ee0214536833c81f3452c14e8b7b06e600cc21b875f0a3a1b9439385d30cca037c1c580cb060a0b4c55a8f1108ee205c7b3405781360fea00bc4c1001a005c174810709b613bc14e89e505060ee200bc31706b600740068057098213bc5ac831706b6010c00b8e050a36014429986e5211a03e200bce0506961d7c28e869f098213bc5ac80510e4e451485f86810d1e4cb43ac84c519720b8c3f28787002e11da07cc51b09862694500899f218e1a7c26083170a661c9c372910f0ebe060c09f83090e66171c23b82e7093643446468cb90f0e223c43890b50641015e07c84c100861c9c27084c30d3e267c8638139046608ec010801f0046015c3a9932f0d6211dc08b81a1027e10bc2bc9225175e06a41d041398986267c4e684e1053a499420f842f0282104c28d81388283130c4cf8949085e18041d0847d0d3e138495582610eba10ac55f808481f314cc27084c3133e431c07c8233047606fc010875308ee045c28d813f017e0e8209fc51b0dca1d7c1719114822f499420940f98986267c88e869f09c20a74932841f01f2104c20682bf25560b3c3ae83b908ed03e627084c3133e499420f803312ce1304393866501be0e8406581f909ba11da068c561025e050200ec00d051611cc13480d50bca1c9c00e84070c8603e434982e92356034405881250ad21e1450e90ad043e0554335872310ce41e467640d181f2067c8cc8453060a46ac1748693080e190c2f285330e4e0f740978113089a045c24d81ab1dda034410f81550cd62874998411788a60f7401791ab0bca055c023840708e609a42008477022e1784064854d027e05ec81291a5074a0e54237815316a62d3c30d8b40827f07140ec81db01323d7c48f892f106d045e8d582e90d2617940f392f480234a444e589cf00221c3a089c1d3027d03e620386430b8a11cc134804308ba14643af81830432452c22980470226045c04181a9018229c407c8477054620bc3e3919713e6156491f4117860a1b9428c8533089a07440e9841b05ce0dec24d81b50f72026410f8425107a247c1fb89df242211c45404113880e171422e851903060864182914b08a6011c3af847304d214cc39383dd039e1584097802f02920b0c23b8099093606ac0e2821b0406044c3cb87a70345044e173808300863e848af835f0b2640340a9811302ea045c256868a8407178c96f41d188ee14642f2844d051a074c83285b6803b11cc13480d50bca1c9c00e869305d246ac182819f233214d4229804703a206fc17d80b1024a160c22690ad0f0a287423b872302aa) (q (ReplayFast.packedGroup 6 0x497c64a80d5092e1b8c37c81a709723b2c0b584db013e433406483b30f06198c092820881934bac340876f1616267423b817d06263ff48e880c909aa0a74431404d822a0d9401683fd001e109c6bf803d003205ac27084410af2267c4d189a713b6249c0ac911d084e053c0264159a18e44741b88ecb065611dc5598817109e40643b783b2829f259c88e8427038a02541988ecb065611dc0d987f9092e2a9a026c66f0f0619040b583fd0a62188c95e886505f204dc33e88f913263b2c1958477109e013424e83131ff20d4a08ac02d089d02a604185d90a21024e1a88355061a3d7a016c09d0126003c054802c80e3030404180410bda0dec3ff868f046201c4132402da16200b404e8093801211a2029c1bb093a213c50b860f11da46f42eb887d15c1013642787aa80730e841c98825009900b6016809d17d60d6c02982fd152e15b48eb84db043214b40288039080e07242e185cd0126113201cd1d708ba09a401c853901aa1134088821f02aa0454330876f024e056423b848f029d05662b681bb25ce3f6486b837f2685045629c85d301aa11348eb8219152e136c489856d04d2087c92c81550cc21dbc02a8575237605640be848f0c1a18440a1812910aa3ff46f190e7268619d486b8a91022a1d6a0acc12d08ee053e412847f1aca28c2096c5d30ada06ec3088a7310aa4d0a029cbeb06b600b4029801980320e3a029c09d0432138404e821900a214b41ee812d08d6118c004814f080e193c0e681c9088215e42e589a3134e01544e289db124e014c0aa8cd50b72188c04c87830fd6156443282f908ca49ec9758137145a09ac81e414f813a0864016803d08ba0f741ad814f02b204463c1912f2396266c0888c5282b30f74226817f038e14e42e980510a5a04b4235846304d2087c69681550cc21dbc02a85750aee056427e8bc50c7e2a4439f41598c2a00245b38b4516d6292459f8631192a497c3038b5d16b61cf43a08b6d0ff6158c5b48b510d3a0c0c4c78fdc829f0864028852d007a09a40418f61192a1be497584b9029e1e0c89786631336047410481c50ce6269c6688927047d053e3408269010632542d1812d043e0554330876f00aa15d48a090db25ba1f241628313032611da0a5c57900a904862b38ffc822304840f2858b0232388a016c02d2161036e275876f04cd01363f48b6c806f1dbc382402d813a09b404e845d013a119c32c800908d200dc016866d080e0734324821909da01647d5804d0ad24c448a580f0809b0f54276803d0b123e8409091c91b262efc8f98b42805b00dc04e800908d20d6c016804d0f06087c3388823001211a43c18155053a19640918b1b19d6217c26685a320a10136004846904d2196402680db02220bec37d834e81b70024234887b053a14e401e82690cb2086429684e103ae11dc0cc882f05a201e422680830182177c08c80db028205163a8867d1ac2459413241418df61be482484be81b71a0434786951716168c816899f25d1013610f81550ce2208c3b78ce50416339a016c09d001211a429c803704d219641ad82c50d120134276902122d61a94088821f02aa19c401680db104633ac38a8ce2822313b402c8fab0b0a14e4810904d1b1e0a04522814b239101361628689001211a432c8219095e14b4026875d0f06087c0aa8823022211dc23f87d914610446411851917ba12ec4f683db22da283c2e4844c809b086427080510a5a1a2400484690a32196406d86eb04520b340888477105e1f64386899f13da13244b286990099044610c80510a5a12bc24e814105f213e48bf85c3022105069048cd106a61be484340db843e0554338876f01b63f946724111838a071c6fa844c806f02741ee8037053a04448a582188223002423486eb0ac204b428c865909c2050410f81d708ee20bc588801105a2274c4e789f5135e43c43864037813a0b141ee800908d203dc10c84e1006e05043c1821e81ef00f427680590efe46ba01bc65901ee11dc01b8561032a04b400484690a3214b402884e10282087c24e86eb04520b348ed89c513a2170416b87e5022105062b08195025a050206dc76f01b505067b58a6523c504964cf90c707a103ce06080830bbe168c8164055898e268c4e285be80330a748e480550031038e3b7827081ab10c40d84013a2da4a22006c5e50a36001c22e40098012004c1b240098012027400640a39f6e41fa025c2cb029d0036004809b00260cb4009800d0096452c0b5404b8026012c10b84268097003414e804300261c9c17486932332463486880e302d500ee23b85e50d6e12640a240098012028c009844e801300ec0048453062e0d6c13483052296086412c82a505d21d74092403b81aa00242298727001a0b1412e830509861384265899f079a07140e38967080e113495385df1bea11da004c00901aa114c14e803b0bca1c9c025845d23321a4c8c683a90432038e8de82a50eba2fb2025c013089e19641ee829d00761c9c3af82a5043213b48e4801108ee0b9c07981a680230c440a0400981aa114c2f285330012135c00682c507ba086432c8561025a0654261869f09c2267c4d289a3139a24bc50089c505ae0aec1418f6b0b82205c175821f0fca1c8424e88e90dc62194182873a801300f418b835b0bca1c9c006845d058a09a41ee8659000e158401b812d032a) (ReplayFast.packedGroup 6 0x1dbc024c6eb1615000e00c831706b612943c1866915ea012400183fb07ce0dc4489856d008227bc0db8ff118960e4402987c90d2e19d433c804b19660fd40e984770aae046c17a849f1779000e00c86690f0612940788ac503220dcc1f9847709c2110400f899f0756129c88e89492156000c2684049803219a43c184a515ea147418b835b00920fec02a839105a611b202ac3fb0cd206b48b980a924a211dc29b816103360dbc5ac84ef0af22e92024c033003219a43c184a515ea147418b835b007a03c40c8820508ee0abc171832b0336136c48889151f9a24c400f802307360e1405b9293027a0c6414e92b308b5008e23684410715007e3348783094a2bd418b835b035a08847618af1227e0534191401b84da007c2298047080e006c10f864d0a6211ac231826900320c5c1ad815509d6008c03b83dd025e015406d814b058a086400e853716ce2c6c054844d03a601245e1847707fe081c0c38ba080ef0554229821f062e0d6c54b89130ada01040db927124b213bc29b8077058a036c093810101fe1f4401083d5085101de226856d122609a48a2868f2246184409084771f8e40241ef8aed0ca501560aa8047043e04bc06d82c5003a101c298864d008e13ac097814b0432036c1628043005e1dbc235846304d2006402a844d009211dc41282d1030e0f7c24581810ab227b48d084be809302dc2e681d3005e04bc27580470a62006403b84f30092026417c8c09050e01a4484894911ea0ac40b74049816e1734017812f09d6247c4908923129223d448589af009205bc115822d00d217041f283e30522157203bc2e7008e01dc604828700d224244a491f102de2af41548ace80ef0be41868099123e47c45498b63149501560d685d901064514021831706b614dc8a191ef03ee1d0477391410aaa12fc25c88b1099e09346044023843e1dbc0aa8453008e101c326801900aa036c01182c5003a339202ac155024e04bc1ee856d008206dc92c8ccb01fe165c1ea8cda8047114c275821f0ede055402382690032036c1628043003a03cc5988b6b09de08541078537178a07dc0e984bf0ca6113482c915e803f101c00d821f0c9a14c400c803d01e234b40aa82190ede01442bc84e1088201544cf89a51346049c4a488fd138a03242ac92eb0d021b841438b7b00ee0f7400f802301b2034c99790ab176206b4226401b8222101c22984eb003219a43c18191040a11dc2298047003219a43c184a50a6209a44d580f907ba04bc017801b089a074c0c3815b1212247c0348ae9013103b617c845a803719a418b835b0bb249440d683b702f215940a88ec31076006c01482f501da0f241e9816c81f319a418b835b13de06dc12540a98106494405486f901f1044600c8669080e14c413480f10386017c10c83dd08ee01442bc84e1098e267c4d38957124e044472482c48223017c134831706b60a7422d808505f211340e992bc81ef17248ee90d281e71dbc4a9409797ce3fac672403f89360b9c01f809280e300643e1900516ca0d4c129822280b306d4940403b836a04ea016cfbf1a710066004802d0032115a01bc04305ce0dec266841d16ad00ae411803680332fac1b2802d00320eb407b80410222113c0078497005605ac296805109c2016401d82ec80b305ac257800f084e1bac28c8035045201c423b80590d6e17240c6801280e300d428c81a1105e41b490c8f1080b3177c0608083001e109c3448519087e35fc0d78a0f1bea460c21d83db03c644cc25d827b1ac2208c66883b2807700b400c83ad022200ac0b580510a5a12bc00784270dd6113c28c829d00b21adc01d85c903ae140c1d989d121a501660168019075a044407b802b02d6138400784270dd6113c24b80410a3210fc6bf8083018201c423b882f00b203cc3c18d27012d03ce21383ad08ee20bc1d986710246217c32b8276812f0a7429c878310f604640a2405980821be40a0809701e61a042ba83690e1900ae22783ad0a7213b402c84d32042003c21385191afe452c529802b05da45ac1438d8f006a1a241d98823078503de5f580f706c904963b7838c81ef00b407b816b024a00b400c83ad089e3b2c00784270a321adc2e486b7084e125c50a86eb02590496270802d1d9604442278019075a177c028852d0a72003c2138497081a1bac488891d1f9a132494986990aea04541d9887b19a22cd431f41158ede29e2088cbeb06ca00b41fe800f084e0444078816a822300b400c83ad0a321052078c53700b213b48a591af09a60c940788fa080330024016801908ad03262708cfe809b1dbc5854019822a006404d802d065900660268115005a03241fe8019013e07ba00cc02d001e109c6bf803d003205ac08884e1076634b43f4876f0a5a12bc00784270dd6125c28e86b7024a02540968ecb12261a0438489ed12ca24ec0b182b8825b14b425780cb212e244449d81630301049629684af001e109c2e986eb092e147421f8d7f0d6e035476589130ada1a0438489ed13e23ef44b28fcd127626c409c92930dc211dc2ba8287037646ec1998611025a0bb440b815f0975035602884af019600cc84b80b7122223cc48e818105624af2064c04d022a0d9401686b70b9a14c400784270a3a35fc00c816b095e13848ad8440809b003c2ec8083022a00f40168d7f087e109c28e804d0a72)))) (q (q (ReplayFast.packedGroup 6 0xe448b881d3090a146418b835b0dd601e45148477122200fc4f0803505e1008e00c84a500820b4c24484850636146418b835b0182013c17880350d1200c4011882f09b611dc02e82b320a614f402c80ba80471a2401a87830032129428c802300631bac1e1870d050e27b422d8965150d008e3758689006a223c32185c50a32006400488171052206c018805512ca2b4c01188d7096612c411a4055845200d448889551382278412485ef06c60b642e040318d121f944748865004627b44aa8bdd0daa485a011c53112ca26b458f88d68037000c20385190036114c01182190dd607a2011c003080e006c229802307ba179402a80310cd6087c4118155089a074c32185310a320064375814903a20b1424d81b505ce1ee40728ff702d22f0a018c44d03a613ac02386430a6211ac23182690a32006437581d100b60b140188689029208a4166804b1bbe20a440d917f026604ac4aa830306022b4c49c84b30962277202dc783062e0d6c01f40558006101c00d845300460f7432182690bca006418b835b0352013c1628689051e015410f866b02aa0394411876f012e338c6758c9720a1015600c831706b609a4203802307ba013c16284a50062030400c81a9008213ac02385190292012c417812708ee3e7c10d82b300b215a40ec8461075d013e041804101fa02fc2f080c2804713ac02385190ac204bc375804f01d2087c0118218809f055c584402382261134097802f09d6011c2e2853104d2006437580d108ee012c01182c480971a2414782cd1f95008e0d58783094a0c5c1ad804305ce2afc8e2808b06a2024c143805b05f24c6c06281d900d22f6c0b98909044e01f200dc003080e146407884150431000e00d800300460fac1a584090a6211ec00c80f106c2014427085790882268c4d389db124e00b41cb81d30b9a487c31280990c820c7443282f9094a1e0c822402d8032051c18b835b03521e94112821b0cd6071489f80ed0131008e1a58033019a1024298847b0a3a00640788361095e138422087d5133e268c1cb911d12ce27141958477035647c44f085c301ae1b2498d840f05561e0c22d825f05f2235c16d40038036026c28e8019062e0d6c001802306360fec138876f0c9a1fa4169802d07ce2a5c489856d036e49c492c84db0d020e440e9804b05e200d42e681d30a621bac5ee822913da27c44b289ad0e3225644d888d724fe187c25984b1161e09247d783010af61efc1ac404b8ada244c242851d228a1a3c89186eb0c220ec409089ed08ee3ef44b28d7a805b0fec28e802d08da0e42016c2710fd20fec00c85d9035a4c6c016836f16b213bc2c6857908822e9405789a2805b17640d6931b010600cc138876f090a14dc8a180a903ee1b8c37c8ee71616205c10582d308ee3c447fe9141022e0cdc21a820f169a036460f4023803200f40788023005a0fcc1c289130ada06dc0a38b0d046612bc028868101fe0a1c18c80b305c200d4027402d805a006401e8053152e15b419481b7028e2c3402580ff0202126c86b806f074e00a40754053879e1934024404b80320c5c1ad8a97122615b419481b7028e2c3409482330f4a136c340814302020a1c52291091bc6086c1b1847908e204dc169875d068a114440b870713da27c47e68959088209141b6404986e60eac270921e805b00f46968019010649c42ec81ad07e60f3c1b9931b0ede13843f485790b1a110466d8bb1133e268c39f8089218e27146708c2501920d1c2ac8c9125d6225c8d04023803203c428e831706b600b4024804b08ee01540ef80230c9a0c54029839280ab12049bb834c809314741cd8385080a1dbc05b84af00a201241fc83188047147400c831706b6012c23b81df00aa15e41ec839d09c20b840118d91212d015628e836d0716014e170846c80971474171832b08da24441c58fcd1a0900b601e8d2d003203c418b835b0bb206b498d858d00960edc928834324c200b42238405055e1dbc3f484b500920c6417086890b4a30bc6718cf7068e228c64d402d803206b41a19251076e00f4696802d069a24fc225402d8ad6205c00c85d9035a4c6c066803d062e0d6c15782ab09b612d4029802d0eba01dc3268315067a0b8434484411eb21c1a029c1ad0bb20c5c1ad81df24a6008496991cd21c1012e00c80f10c82012c1c284050ede13843f4804906321a2402a4049888e0c5c1ad81df009211da025c01901e217640d6931b0b1a00f4696805300960d34225857909c211043f489a3176202be4e280d680971764041873f0eba190400c81ad019a00f4696831706b6012c03b84db150612e414b8c9725c602bc1a4913f068a086c1698127070101de00c81ad006601dc25780510882267c4d1911d138a0b4c13780d301af15e467740d388060c5203bc36d067a1a243f4805585c200cc28e8229133a2f744f88959135e092406e80d680a7006407885d9035a4c6c2c6803d1a5a014c1a6858f0895014e00c81ad0bb203c401e831706b6012c01684db15060a5c157807b227e0ed40bb402d803217640d6931b019a00f4696831706b6014c220899f134e4474493832b08ee126c7a482ab06a60be4185802d2579014e1b6833d05c21dbc3f480f3186616945db84b5192e1844665912501ba111463b404b80320c5c1ad829d03be0a5c23b84db065624447e68441067a) (q (ReplayFast.packedGroup 6 0x87c0aa8d2d003a11dc8009047015900760218d2d0a72174c3329063062e0d6c24d80a7192a1594287832716462c6401284b508e9002e29c85d30cca418c0098fb1062e0d6c17284a50f0644bc7ef8477201202b408583d707be2902000c0190396007400180190016001c016800105a60dbc5ac832f095e14b400f83910b9200a4138916f21a500a629684af0f06199c8ad8208803f102c071801e8003000c0038019006200a401b847710be0a3402982e3003201240a380570ede195c17190c1105e1bac03c90191e220e2c4f689f3000200d42708fcd13a20e7426382d70246165c01c4057867a08e41c94053872e103c3b7882505c60f7c0f59018806f0b4c00c8037009204340da87910f361f74240844b10b2063441187e917750126375804906e60f3c1d584af0a5a03da024c115009100de23d810d006d012619e83930a5a0144270803f8b920b4c027403786c20e5c20783eb095e01443b78033030a02dc4ce89e109061a0448882db11e60b9c113820c805300640018031000e06fc0ee802108ee217c20082e30dd600a41f583cf105e1dbc3f48f11006e048c2514037978e30e467d809506763122014c6eb05c60cac48c891113ea3f34026833d081e1384024842c8043177c29c81dd20ce06fc041803d062e0d6c24d829303561b240108029018a047410d82af22720aac31f80731bc60a143a18352805b002c003801d00060064229821904da12bc2968051005a1134018821f1046195c2e482690dd601e492084770ac204341ee4031862e0d6c098806502120bd2016c219095e102c10f86570ede06fc1ee85df007a09a418b835b002211dc14986c9004202cc062913907f20aac6f18c090589002e00e80030a7200647d885d30cca418c009800b0a3a00b4169836f07ce0e44257852d030a425c3758911123622540c0816301a900b6001803d0a3a00dc69680190006009c23b85390ba61994831851d00263ec401f802d09460752013c5390ba61994831831706b6295401e82af0936029c0dc905d192a1594578814d00da3efc03a8027004a378c3538284805b00640018fb10a72174c3329063002600fc18b835b03be11dc01883cf0fd200b2018c51d006100fe18b835b07560e4c37582d301961dbc5858a7b08ee1a240ef839c806f14e42e980190cca418c18b835b14aa00f415784db00263ec4172802308ee0dcc1c5803180660752005c019000614e42e9866520c6004c52a8fb1062e0d6c00e845304320f74226803d055e138425780510046087c0aa8d2d005a0b143448d2908ee002c053402d8a72174c33290630026295418b835b03be451423b9001104a0f7c57681031915008e00c8665094a1e0c43d9275019d007600c801d0395007e28e81bf08160f9c0e08270803b0064001801d003e008c0168031006e02d4169827107220bc43b7882321a61a245214037a29609c41c8876f104600fa018c0190006007400f8023094a1e0c333887b0262019405a9045057e11dc146839105f24a3c03c402d816a0cba011c51d037e102c05a82d3065e0f9c13885610249007e00c8003003a14747d88665053e091c1f382d3072200cc0c28243212e075448a8477126213a4053401d88a602d40024003803a000c04d845c803b000c00c842f087a117423e800501e210dc270844113462714011801d003e0e8490f87d50c82070c20f401f800a03c421b803d085e467c2ec81ad083e4c6c2c6801f09c215e42158d2d03d9008e0018019000a03c421b842f09c211044d3892700a214c423e845d0826003491283a1005a029420f401d8032001414e80f1086e138421785791b5e11f45bd81df083e11dc3ea819b074202142ec81ad0856007498d80b8803700146f940038032000c0e54013a2b202a2001c01b0006008c01884a10736015c0c682d30a3200640788385095e14b402884e1009e0fcc0a38037063200d40094037853a01fc01b930108ed013e0c680330ac2103405b8911122a245c7e6893113a23492018c01b0046015c0118003003600c41c284470bca006401e804f07e6051c0d487a5044a19ac02c8054809f0b4c28c8561009e0494202404f8066138428c82d3081a246448889f512ba3f34216804f06321a2490b86bf17b9013e3c18519053a097c3758477009320bc3e386b30e1900c607880568047006c04d80030c861714298801b0a32179400c8023009e0124335803100b6014c0a38f0b08ee217c417862d164245ba02dc19d2522272c7de86010716138456540318bca19ac00c86430b8a00c40a381a906ae0874072822502c207143d2859f155e0d32018c4910061013e28c8b59021e0dba024c0190c861794169907b009e012402c85190dd6016c0e9838b00a21384074405b8dd6190c2e285310a32474c1b6838b006a063451482ee80b31e0c252831706b60a7412f912910c20dda027c01905a641ec01e87830c8617142f28031028e06a48a981c5009e01548e9834c80ab051c0d491530f0612940ed80c1028e0c5c1ad913f09f60d5402c82f4809f051c0d4915303b6129418b835b06ee1b6c43040318a3210541b940238c86179400c849101e2121416983e7004619ac13888230fd21dbc0188391007f434c4e989f5203100c6020831706b606a4060804f01ca4a1c6758c29010e0b542b8810480471e0c00c85310046) (ReplayFast.packedGroup 6 0xac51340218a3a1c9c019871f00320d7419a923905f23ee200fc4a5037219a4761842105ca184c427822126a6175c44688ea801700043728727111e1d8453684770936007c1698a7926ba06e400586030102088479787870d99002e53684770ec20004393800b03720cd44558a2710ce04fa00fca6d08ee1d8437287270002007c40b882326ba002c9758313066a1a04065874c803f1d84000851d0e4e1c7c1ae803d0dca12e497584db0d024cf47ac87048023000420c80010022080200ec06b26b9006617086890146023a00bc001002e00460fe801f00320c5c1ad80110036147437e8001007a0b4c19a80350452008454a80b506ba1a242968051003a0cd401a935d08861bf420680ef04de0f1423b818d028e023422c8f0b00aa19aa010c09d0035006600f831706b6004400d851d0dfa00041c782d3066a0d7401a8229095e14b4028809d152a1a2400c826f003b24644fa895d17ba1b5c90c4019866a1a2411486eb02fa00745ee8213003227b4059815d0b86259483a8458803b1bf43ae876f141619a402f824a802300740e58011003f006c00ac00126a9004600e801b0dfa000405a835d095e14b400f935d0042289c0188a0b002200541e285c9037e1162010c00126ba14b425786eb05a6147437e85c503e600544888a0b081a01641e2401f8dd6110c14e831706b614740ef823308ee0f1402680331416021422d92b308b1007600d80078002001a00dc00104a9006637591f6802f003c20c40158a361dbc8b6882306d5004e04f801a80231bac1698114801b000420c4009813e000404e8f0e800f027454a400381623ec42b68913036e0f2c18340018002002400380090002328c224800300320014234800d07da286c8c9838909c20efc03184af0a5a014428d89e508ee0b040d080ef1222245c48e8fcd13a211041e081bf073e17240de893b01f60ef437188170f0a199c25288f100e21c72006c0090002000c00c800508d2328c2248a1b071213842968051001a0efc28d8561033a2b2c1e080110582019c23b8013073e1724246804e8027001423483bf0a36328c2248a1b071212bc867829280230014651844914360e24257846900661a4c17489e500562cb4106839f1e8e24b2006c001001200640028ca30892000c50d838900a212bc01e80cd08d2069427f82c1012211dc0068d29073d00360d685d9026a45a4696400380060004004800795ee11a2001c0010032002424384690a3a00341df800305820b8400383ed227a0e2427086890a5a01440088477105e068407789191222245c4fa8fcd13a21c3428080fa802300640a3800500020024224810d09363c2c1e0924d0c8208ba003c009000211a400182c1006a121c170800d077e00642068911122a245c7de893113a200441cf800708ee1a2407340118ac2067428e80050b9202dc869811f0be603841de81c5002d001e002849b20f60f042a9859b0c820ef4411800680070004004800d077e006400284870a3a452c14e83890a5a0144270801107da051c01d84770dd601e40748002802300040048019000a452c1c484e100a214b400683bf090e14740ce8acb0782004423b882f05c60cac48c8911122e27d47e689d101f610b4280870d0d661c2a008c00522960e2427084870a3a1124015803f073d003600c80050002002400683ed046602f2006c00100121c7c1c48487001a0b0400884770656244448a8fcd126213840cd8033000200640049293088204f41e080b3016e32641cf401180120004160871f0712138400c81b9000a126c00080090e3e0e2402884af0a3a00449b7839e802312bc00a8403147a0f02006c0330002002400c871f0712121c270800b08ee0cac4888fcd08820f0433280df073e14740ea400b800a0a740c74003878206fc1cf4001801e00045af80011b5e11f422e80030a7200640058413001a026c21e8031016a10ac21b8657095e14b402884e100220e842e48013083e043423b81bd139627547e6893b123610b437180ef0d3210e43f68376802706342e484af0066158405b804f0be6272c47982ad1275004632b81bf0042107c23b8827059e001a005c0011b5e11f422e80030a7200647d885d314aa199420f80130742026c21e803d016a009c157843708ee011426d84af00a20f7c6948023087210ac69691450fd22bb49a18e2321d9001e0ce856106721032000c001203a0004023806100060064005802909de2d6404d800704da007410f81551046195c008801f0082009442f8cc1143a3f9425e402584da087c4118657003e05540da80e5198200943cb8b368053002c00080470006006404d80288057077418b835b02e100a6003826d003a087c41186570022007c17d8025889a09b410f88230ede09a40038149058a009423b828d05a2430403c402580860c5c1ad849b05ce1ee40da837b1fee202442c915f0ae2258200fc44d04da0f7424a81528023195c3b784eb04d20c5c1ad81bf07ba04bc2b080db1ed60b144e186eb0022431c23b80ab0055007613684a50f06199c205887b089a019423b828d21ba0b4403c86fb0bba413407a8a088017000402380030032026c29c85d30cca418c7d8831706b601841ee84eb005e04bc02582c50086002c27784b9192a25bc0aa83268017451402185390ba619948318013089a295418b835b0016))) (q (ReplayFast.packedGroup 3 0x1600280088017001c04d8001063e002c007800104020014005800f00021c7c1ae869f001a126c1758011066a041c5da84db04f10046002800d0002003c38f831706b608dc063801c801b0004002800f0e3e0d7423b89e5066a0b740508477000200144f2833506ce0334410800f0e3e0d7434f8443001a136c99e899f12ae1042006c03d062e0d6c1578a83072a1a4403d8f4b18ea1b4c62f400b80020044009800d063e002c505801908ee1d7c19589111f9a1b94393800123161a04541871f09b64cf41ae40198002110c372851d0a661c9c019801f26ba067438f802100320d744fc8335095e275c90885c508b2) (q (ReplayFast.packedGroup 1 0x2c0008727078a110c0038147227a0d7400684190006018c9ae89e913ca146c0d08335265641b2006c001096e499419a84db180d002600080170401) (ReplayFast.packedGroup 0 0x1b002a0024002831706b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38026 : (runProg 6 (evenMask 217) (s38026,get4 s38026 0) p38026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4611 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h52 h70 h71 h85 h98 h102 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z3124 57),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z793,Z3824,Z793,Z793⟩,⟨Z1504,Z5436,Z1504,Z1504⟩,⟨Z2361,(R Z6858 u104 104),Z2361,Z2361⟩⟩,⟨⟨(R Z193 u72 72),Z3251,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z980 91),Z4199,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1627,Z5690,Z1627,Z1627⟩,⟨Z2541,(R Z6989 u70 70),Z2541,Z2541⟩⟩,⟨⟨Z508,Z3337,Z508,Z508⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4550,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u37 Z1885 37),Z5872,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2768,(R Z7375 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z674,Z3574,Z674,Z674⟩,⟨Z1354,Z5095,Z1354,Z1354⟩,⟨Z2207,(R Z6320 u104 104),Z2207,Z2207⟩,⟨Z2889,(R (R Z7802 u104 104) u108 108),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3170,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z827 u72 72),Z3875,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1521,Z5481,Z1521,Z1521⟩,⟨Z2406,(R Z6916 u70 70),Z2406,Z2406⟩⟩,⟨⟨(R u8 (R u7 Z357 7) 8),Z3273,(R u8 (R u7 Z357 7) 8),(R u8 (R u7 Z357 7) 8)⟩,⟨Z1032,Z4290,Z1032,Z1032⟩,⟨Z1649,Z5749,Z1649,Z1649⟩,⟨(R u52 Z2601 52),(R (R Z7016 u70 70) u108 108),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3385,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1208,Z4667,Z1208,Z1208⟩,⟨(R u37 Z1959 37),(R Z6039 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2803 u102 102),(R Z7462 u104 104),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z691,Z3645,Z691,Z691⟩,⟨(R u91 Z1385 91),Z5131,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2232,(R (R Z6604 u104 104) u108 108),Z2232,Z2232⟩,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3193,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z901,Z4074,Z901,Z901⟩,⟨Z1542,Z5559,Z1542,Z1542⟩,⟨Z2435,(R Z6937 u70 70),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z437 65),Z3292,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1096 21),Z4366,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1765,Z5786,Z1765,Z1765⟩,⟨(R u52 Z2655 52),(R Z7180 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z592,Z3434,Z592,Z592⟩,⟨Z1236,Z4923,Z1236,Z1236⟩,⟨(R u8 Z2027 8),(R Z6067 u70 70),(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2836,(R Z7544 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R Z721 u70 70),Z3725,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u27 Z1403 27),Z5274,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2249,(R Z6716 u70 70),Z2249,Z2249⟩,(R u121 Z2973 121)⟩⟩,⟨⟨⟨Z141,Z3209,Z141,Z141⟩,⟨Z931,Z4142,Z931,Z931⟩,⟨(R u27 Z1565 27),Z5613,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2454,(R Z6957 u70 70),Z2454,Z2454⟩⟩,⟨⟨Z481,Z3308,Z481,Z481⟩,⟨Z1114,Z4462,Z1114,Z1114⟩,⟨(R u52 Z1826 52),Z5836,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2673 52),(R Z7269 u104 104),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z630,Z3508,Z630,Z630⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5032,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2130,(R Z6090 u70 70),Z2130,Z2130⟩,⟨Z2861,(R (R Z7705 u104 104) u108 108),Z2861,Z2861⟩⟩,⟨⟨Z760,Z3763,Z760,Z760⟩,⟨(R u21 Z1456 21),Z5390,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z2320 101),(R Z6771 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3138 121),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z806,Z3835,Z806,Z806⟩,⟨Z1508,Z5447,Z1508,Z1508⟩,⟨Z2374,(R Z6901 u70 70),Z2374,Z2374⟩⟩,⟨⟨(R u8 Z261 8),Z3260,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u52 Z993 52),Z4226,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1631,Z5703,Z1631,Z1631⟩,⟨(R u52 Z2554 52),(R (R Z7002 u70 70) u108 108),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z512,Z3352,Z512,Z512⟩,⟨(R u7 Z1168 7),Z4594,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u101 Z1897 101),(R Z5956 u70 70),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2776,Z7408,Z2776,Z2776⟩⟩,⟨⟨Z678,Z3598,Z678,Z678⟩,⟨Z1358,Z5112,Z1358,Z1358⟩,⟨(R Z2219 u108 108),(R Z6372 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7807 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3175,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3881,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1528,Z5491,Z1528,Z1528⟩,⟨Z2411,(R Z6921 u70 70),Z2411,Z2411⟩⟩,⟨⟨(R u8 (R u7 Z361 7) 8),Z3277,(R u8 (R u7 Z361 7) 8),(R u8 (R u7 Z361 7) 8)⟩,⟨(R u21 Z1044 21),Z4314,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1656,Z5757,Z1656,Z1656⟩,⟨Z2639,(R (R Z7021 u70 70) u108 108),Z2639,Z2639⟩⟩,⟨⟨Z566,Z3392,Z566,Z566⟩,⟨Z1214,Z4682,Z1214,Z1214⟩,⟨(R u37 Z1969 37),(R Z6043 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2808,(R Z7467 u104 104),Z2808,Z2808⟩⟩,⟨⟨Z698,Z3661,Z698,Z698⟩,⟨(R u91 Z1390 91),Z5154,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2236,(R Z6608 u104 104),Z2236,Z2236⟩,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3197,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z908,Z4110,Z908,Z908⟩,⟨Z1546,Z5584,Z1546,Z1546⟩,⟨Z2439,(R Z6941 u70 70),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z450 65),Z3296,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1100 21),Z4398,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1788,Z5799,Z1788,Z1788⟩,⟨(R u52 Z2659 52),Z7193,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z603,Z3443,Z603,Z603⟩,⟨Z1245,Z4959,Z1245,Z1245⟩,⟨Z2032,(R (R Z6071 u70 70) u104 104),Z2032,Z2032⟩,⟨Z2840,(R Z7636 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z728,Z3733,Z728,Z728⟩,⟨(R u91 Z1423 91),Z5315,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),(R Z6722 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z165,Z3225,Z165,Z165⟩,⟨Z935,Z4154,Z935,Z935⟩,⟨(R u91 Z1584 91),Z5628,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2477,(R (R Z6974 u70 70) u104 104),Z2477,Z2477⟩⟩,⟨⟨Z485,Z3312,Z485,Z485⟩,⟨Z1134,Z4490,Z1134,Z1134⟩,⟨(R u52 Z1837 52),Z5849,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u37 Z2708 37),(R Z7299 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z640 u5 5),Z3521,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1325,Z5048,Z1325,Z1325⟩,⟨(R u98 Z2152 98),(R Z6095 u70 70),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u52 Z2865 52),(R Z7710 u104 104),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z773,Z3795,Z773,Z773⟩,⟨Z1476,Z5400,Z1476,Z1476⟩,⟨Z2342,(R Z6785 u104 104),Z2342,Z2342⟩,(R u52 Z3069 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3149 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z813,Z3859,Z813,Z813⟩,⟨Z1512,Z5462,Z1512,Z1512⟩,⟨(R Z2380 u102 102),(R Z6906 u70 70),(R Z2380 u102 102),(R Z2380 u102 102)⟩⟩,⟨⟨(R u8 (R u7 Z305 7) 8),Z3265,(R u8 (R u7 Z305 7) 8),(R u8 (R u7 Z305 7) 8)⟩,⟨(R u52 Z1009 52),Z4242,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1640,Z5729,Z1640,Z1640⟩,⟨(R u98 Z2584 98),(R Z7007 u70 70),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z534,Z3372,Z534,Z534⟩,⟨(R (R Z1197 u71 71) u85 85),Z4614,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z5999 u104 104),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2780,Z7428,Z2780,Z2780⟩⟩,⟨⟨Z682,Z3614,Z682,Z682⟩,⟨(R u27 Z1377 27),Z5119,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2224,(R Z6501 u104 104),Z2224,Z2224⟩,⟨(R u121 Z2930 121),(R Z7815 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3180,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z866 65),Z3888,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,Z5499,Z1533,Z1533⟩,⟨Z2418,(R Z6926 u70 70),Z2418,Z2418⟩⟩,⟨⟨(R u8 Z379 8),Z3281,(R u8 Z379 8),(R u8 Z379 8)⟩,⟨(R u21 Z1053 21),Z4334,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5771,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2645 u116 116),(R Z7026 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z581,Z3415,Z581,Z581⟩,⟨(R u8 Z1220 8),Z4710,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z6053 u70 70),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2824,Z7513,Z2824,Z2824⟩⟩,⟨⟨Z704,Z3668,Z704,Z704⟩,⟨(R u27 Z1395 27),Z5169,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2241,(R Z6620 u104 104),Z2241,Z2241⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3201,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z918,Z4122,Z918,Z918⟩,⟨Z1550,Z5594,Z1550,Z1550⟩,⟨Z2443,(R Z6947 u70 70),Z2443,Z2443⟩⟩,⟨⟨Z462,Z3300,Z462,Z462⟩,⟨(R u21 Z1104 21),Z4414,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1812 u97 97),Z5818,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 Z2663 52),(R Z7207 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z614 u108 108),Z3449,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1251 u72 72),Z4976,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2100 121),(R (R Z6075 u70 70) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2853,(R Z7661 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z738 7),Z3746,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u91 Z1427 91),Z5360,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2299,(R Z6726 u70 70),Z2299,Z2299⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨Z181,Z3234,Z181,Z181⟩,⟨(R u27 Z956 27),Z4174,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u91 Z1591 91),Z5636,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6979 u70 70),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z495,Z3316,Z495,Z495⟩,⟨(R (R Z1144 u70 70) u85 85),Z4510,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1873 37),Z5854,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7335 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z647,Z3531,Z647,Z647⟩,⟨Z1332,Z5056,Z1332,Z1332⟩,⟨(R u98 Z2163 98),Z6174,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u52 Z2871 52),(R Z7771 u104 104),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z777,Z3813,Z777,Z777⟩,⟨(R Z1495 u85 85),Z5408,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2350,Z6803,Z2350,Z2350⟩,(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3161,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z822,Z3864,Z822,Z822⟩,⟨Z1516,Z5470,Z1516,Z1516⟩,⟨Z2392,(R Z6911 u70 70),Z2392,Z2392⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3269,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1021,Z4254,Z1021,Z1021⟩,⟨Z1644,Z5737,Z1644,Z1644⟩,⟨Z2594,(R (R Z7011 u70 70) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u91 Z548 91),Z3378,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1202,Z4658,Z1202,Z1202⟩,⟨(R u37 Z1913 37),(R Z6035 u70 70),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2794,Z7441,Z2794,Z2794⟩⟩,⟨⟨Z687,Z3619,Z687,Z687⟩,⟨(R u91 Z1381 91),Z5123,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2228,(R Z6570 u104 104),Z2228,Z2228⟩,⟨(R u121 Z2934 121),(R Z7822 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3186,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z887,Z3951,Z887,Z887⟩,⟨Z1538,Z5506,Z1538,Z1538⟩,⟨Z2431,(R Z6931 u70 70),Z2431,Z2431⟩⟩,⟨⟨(R u1 Z415 1),Z3285,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4354,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5779,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u52 Z2651 52),(R Z7034 u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z588,Z3427,Z588,Z588⟩,⟨Z1229,Z4726,Z1229,Z1229⟩,⟨(R u101 Z1998 101),(R Z6058 u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2831,(R (R Z7539 u104 104) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z713,Z3691,Z713,Z713⟩,⟨(R u27 Z1399 27),Z5188,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2245,(R Z6626 u104 104),Z2245,Z2245⟩,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3205,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z925,Z4134,Z925,Z925⟩,⟨(R u27 Z1558 27),Z5604,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2448,(R (R Z6952 u70 70) u108 108),Z2448,Z2448⟩⟩,⟨⟨Z472,Z3304,Z472,Z472⟩,⟨Z1110,Z4442,Z1110,Z1110⟩,⟨(R Z1817 u97 97),Z5828,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u52 Z2667 52),(R Z7257 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z621,Z3491,Z621,Z621⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5022,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R Z6081 u70 70),Z2117,Z2117⟩,⟨Z2857,(R Z7666 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z751,Z3752,Z751,Z751⟩,⟨Z1446,Z5379,Z1446,Z1446⟩,⟨(R u101 Z2311 101),Z6749,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3240,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z971 91),Z4186,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1598 91),Z5648,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2523 121),(R (R Z6984 u70 70) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z501,Z3323,Z501,Z501⟩,⟨Z1148,Z4538,Z1148,Z1148⟩,⟨(R u37 Z1879 37),Z5863,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),(R (R Z7370 u104 104) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z669,Z3566,Z669,Z669⟩,⟨Z1349,Z5089,Z1349,Z1349⟩,⟨Z2175,(R Z6262 u104 104),Z2175,Z2175⟩,⟨(R u52 Z2876 52),(R (R Z7797 u104 104) u108 108),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u8 Z788 8),Z3820,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1500,Z5420,Z1500,Z1500⟩,⟨Z2354,(R Z6849 u108 108),Z2354,Z2354⟩,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3132 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u8 Z794 8),Z3825,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1505,Z5439,Z1505,Z1505⟩,⟨Z2367,(R Z6860 u104 104),Z2367,Z2367⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3257,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z982 91),Z4202,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1628,Z5691,Z1628,Z1628⟩,⟨(R u52 Z2542 52),(R Z6990 u70 70),(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨Z509,Z3339,Z509,Z509⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4566,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5953 u70 70),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2771,(R Z7376 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z675,Z3575,Z675,Z675⟩,⟨Z1355,Z5098,Z1355,Z1355⟩,⟨Z2209,Z6326,Z2209,Z2209⟩,⟨Z2894,(R Z7803 u104 104),Z2894,Z2894⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3172,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z828 u72 72),Z3876,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1524,Z5484,Z1524,Z1524⟩,⟨Z2407,(R Z6917 u70 70),Z2407,Z2407⟩⟩,⟨⟨(R u8 (R u7 Z358 7) 8),Z3274,(R u8 (R u7 Z358 7) 8),(R u8 (R u7 Z358 7) 8)⟩,⟨(R Z1037 u116 116),Z4298,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1651,Z5750,Z1651,Z1651⟩,⟨(R u52 Z2604 52),(R (R Z7017 u70 70) u108 108),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u91 Z558 91),Z3386,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u8 Z1209 8),Z4670,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1960 37),(R Z6040 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2804 u102 102),(R Z7463 u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z692,Z3647,Z692,Z692⟩,⟨(R u91 Z1387 91),Z5134,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2233,(R Z6605 u104 104),Z2233,Z2233⟩,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3194,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z904,Z4078,Z904,Z904⟩,⟨Z1543,Z5562,Z1543,Z1543⟩,⟨Z2436,(R (R Z6938 u70 70) u104 104),Z2436,Z2436⟩⟩,⟨⟨(R u65 Z441 65),Z3293,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1097 21),Z4374,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1773,Z5789,Z1773,Z1773⟩,⟨(R u52 Z2656 52),Z7182,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z593,Z3437,Z593,Z593⟩,⟨Z1238,Z4930,Z1238,Z1238⟩,⟨(R u8 Z2029 8),(R Z6068 u70 70),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2837,(R Z7545 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R Z722 u70 70),Z3726,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u27 Z1404 27),Z5295,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,(R Z6717 u70 70),Z2276,Z2276⟩,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3210,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z932,Z4146,Z932,Z932⟩,⟨(R u27 Z1566 27),Z5614,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,(R Z6958 u70 70),Z2464,Z2464⟩⟩,⟨⟨Z482,Z3309,Z482,Z482⟩,⟨Z1115,Z4470,Z1115,Z1115⟩,⟨Z1827,Z5840,Z1827,Z1827⟩,⟨Z2700,(R Z7270 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z634,Z3510,Z634,Z634⟩,⟨Z1307,Z5033,Z1307,Z1307⟩,⟨Z2133,(R Z6092 u70 70),Z2133,Z2133⟩,⟨Z2862,(R Z7706 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z763,Z3767,Z763,Z763⟩,⟨(R u21 Z1461 21),Z5393,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2322 101),Z6779,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3142 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z807,Z3837,Z807,Z807⟩,⟨Z1509,Z5450,Z1509,Z1509⟩,⟨(R Z2376 u102 102),(R Z6902 u70 70),(R Z2376 u102 102),(R Z2376 u102 102)⟩⟩,⟨⟨(R u8 Z262 8),Z3262,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u52 Z1002 52),Z4230,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1632,Z5705,Z1632,Z1632⟩,⟨(R u52 Z2556 52),(R Z7003 u70 70),(R u52 Z2556 52),(R u52 Z2556 52)⟩⟩,⟨⟨(R u27 Z515 27),Z3353,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1181,Z4598,Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z5971,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2777,Z7423,Z2777,Z2777⟩⟩,⟨⟨Z679,Z3602,Z679,Z679⟩,⟨(R u27 Z1363 27),Z5115,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2220 u108 108),(R Z6462 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7809 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3176,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3882,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1530,Z5493,Z1530,Z1530⟩,⟨Z2412,(R Z6923 u70 70),Z2412,Z2412⟩⟩,⟨⟨(R u8 (R u7 Z362 7) 8),Z3278,(R u8 (R u7 Z362 7) 8),(R u8 (R u7 Z362 7) 8)⟩,⟨(R u21 Z1047 21),Z4318,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1657,Z5764,Z1657,Z1657⟩,⟨(R Z2641 u116 116),(R Z7022 u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z574,Z3395,Z574,Z574⟩,⟨(R u8 Z1215 8),Z4686,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1970 37),(R Z6044 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2811,Z7477,Z2811,Z2811⟩⟩,⟨⟨Z700,Z3663,Z700,Z700⟩,⟨(R u91 Z1391 91),Z5157,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2238,(R Z6610 u104 104),Z2238,Z2238⟩,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3198,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z909,Z4111,Z909,Z909⟩,⟨Z1547,Z5587,Z1547,Z1547⟩,⟨Z2440,(R Z6943 u70 70),Z2440,Z2440⟩⟩,⟨⟨Z455,Z3297,Z455,Z455⟩,⟨(R u21 Z1101 21),Z4406,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1791,Z5811,Z1791,Z1791⟩,⟨(R u52 Z2660 52),(R Z7194 u104 104),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z605,Z3445,Z605,Z605⟩,⟨(R Z1248 u72 72),Z4962,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2076 57),(R (R Z6072 u70 70) u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2841,Z7637,Z2841,Z2841⟩⟩,⟨⟨Z731,Z3742,Z731,Z731⟩,⟨(R u91 Z1424 91),Z5323,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2290 37),(R (R Z6723 u70 70) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2978 121)⟩⟩,⟨⟨⟨Z175,Z3231,Z175,Z175⟩,⟨Z936,Z4162,Z936,Z936⟩,⟨(R u91 Z1585 91),Z5629,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6975 u70 70) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z488,Z3313,Z488,Z488⟩,⟨Z1136,Z4498,Z1136,Z1136⟩,⟨(R u52 Z1838 52),Z5850,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7301,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z642 u5 5),Z3522,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1329,Z5051,Z1329,Z1329⟩,⟨(R u98 Z2160 98),(R Z6096 u70 70),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u52 Z2866 52),(R Z7711 u104 104),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z774 u71 71),Z3799,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1477,Z5403,Z1477,Z1477⟩,⟨Z2343,Z6790,Z2343,Z2343⟩,(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3150 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z815,Z3860,Z815,Z815⟩,⟨Z1513,Z5463,Z1513,Z1513⟩,⟨(R Z2381 u102 102),(R Z6908 u70 70),(R Z2381 u102 102),(R Z2381 u102 102)⟩⟩,⟨⟨(R u8 (R u7 Z306 7) 8),Z3266,(R u8 (R u7 Z306 7) 8),(R u8 (R u7 Z306 7) 8)⟩,⟨Z1010,Z4243,Z1010,Z1010⟩,⟨Z1641,Z5734,Z1641,Z1641⟩,⟨(R u98 Z2586 98),(R Z7008 u70 70),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u91 Z541 91),Z3373,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4626,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1907 37),(R Z6000 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2784,Z7429,Z2784,Z2784⟩⟩,⟨⟨Z683,Z3615,Z683,Z683⟩,⟨(R u91 Z1378 91),Z5120,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2225,(R Z6502 u104 104),Z2225,Z2225⟩,⟨(R u121 Z2931 121),(R Z7816 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3181,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z872 65),Z3890,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1534,Z5503,Z1534,Z1534⟩,⟨Z2427,(R Z6927 u70 70),Z2427,Z2427⟩⟩,⟨⟨Z406,Z3282,Z406,Z406⟩,⟨(R u21 Z1057 21),Z4338,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5774,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2648 52),(R Z7028 u70 70),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z585,Z3417,Z585,Z585⟩,⟨(R u8 Z1221 8),Z4711,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z6054 u70 70),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2827,(R Z7514 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z707,Z3670,Z707,Z707⟩,⟨(R u27 Z1396 27),Z5175,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2242,(R Z6621 u104 104),Z2242,Z2242⟩,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3202,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z920,Z4123,Z920,Z920⟩,⟨Z1551,Z5595,Z1551,Z1551⟩,⟨Z2444,(R Z6948 u70 70),Z2444,Z2444⟩⟩,⟨⟨Z463,Z3301,Z463,Z463⟩,⟨(R u21 Z1105 21),Z4422,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1813 u97 97),Z5819,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 Z2664 52),(R Z7230 u104 104),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R Z615 u108 108),Z3452,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1252 u72 72),Z4978,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2102 121),(R (R Z6076 u70 70) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2854,(R Z7662 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z739 7),Z3747,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1428 91),Z5376,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2304 101),(R Z6728 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2982 121)⟩⟩,⟨⟨⟨Z182,Z3236,Z182,Z182⟩,⟨(R u91 Z964 91),Z4178,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1592 91),Z5639,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2511,(R Z6980 u70 70),Z2511,Z2511⟩⟩,⟨⟨Z497,Z3317,Z497,Z497⟩,⟨(R (R Z1145 u70 70) u85 85),Z4518,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1874 37),Z5857,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u101 Z2729 101),(R Z7345 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z665,Z3545,Z665,Z665⟩,⟨Z1344,Z5075,Z1344,Z1344⟩,⟨(R Z2166 u108 108),(R Z6202 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u52 Z2872 52),(R Z7773 u104 104),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u8 Z779 8),Z3814,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1496,Z5409,Z1496,Z1496⟩,⟨Z2351,(R Z6821 u104 104),Z2351,Z2351⟩,(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3166,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z824 u72 72),Z3866,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1517,Z5474,Z1517,Z1517⟩,⟨Z2401,(R Z6912 u70 70),Z2401,Z2401⟩⟩,⟨⟨(R u8 (R u7 Z354 7) 8),Z3270,(R u8 (R u7 Z354 7) 8),(R u8 (R u7 Z354 7) 8)⟩,⟨Z1026,Z4258,Z1026,Z1026⟩,⟨Z1646,Z5740,Z1646,Z1646⟩,⟨(R u52 Z2595 52),(R (R Z7013 u70 70) u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3380,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1204 8),Z4662,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1914 37),(R Z6036 u70 70),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2797,Z7442,Z2797,Z2797⟩⟩,⟨⟨Z688,Z3620,Z688,Z688⟩,⟨(R u91 Z1382 91),Z5124,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2229,(R Z6572 u104 104),Z2229,Z2229⟩,⟨(R u121 Z2935 121),(R Z7826 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3187,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z4050,Z894,Z894⟩,⟨Z1539,Z5507,Z1539,Z1539⟩,⟨Z2432,(R Z6932 u70 70),Z2432,Z2432⟩⟩,⟨⟨(R u1 Z417 1),Z3289,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4358,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5780,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u52 Z2652 52),(R Z7035 u70 70),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z589,Z3430,Z589,Z589⟩,⟨Z1231,Z4730,Z1231,Z1231⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6060 u70 70),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2832,(R Z7540 u104 104),Z2832,Z2832⟩⟩,⟨⟨Z716,Z3692,Z716,Z716⟩,⟨(R u27 Z1400 27),Z5190,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2246,(R Z6628 u104 104),Z2246,Z2246⟩,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3206,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,Z4135,Z927,Z927⟩,⟨(R u27 Z1559 27),Z5606,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,(R Z6953 u70 70),Z2449,Z2449⟩⟩,⟨⟨Z475,Z3305,Z475,Z475⟩,⟨Z1111,Z4446,Z1111,Z1111⟩,⟨Z1818,Z5832,Z1818,Z1818⟩,⟨(R u52 Z2668 52),(R (R Z7265 u104 104) u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z624,Z3493,Z624,Z624⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5026,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2118,(R Z6082 u70 70),Z2118,Z2118⟩,⟨Z2858,(R Z7667 u108 108),Z2858,Z2858⟩⟩,⟨⟨Z753,Z3754,Z753,Z753⟩,⟨Z1447,Z5382,Z1447,Z1447⟩,⟨(R u101 Z2313 101),(R Z6756 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3245,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z973 91),Z4190,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1606,Z5650,Z1606,Z1606⟩,⟨(R u121 Z2525 121),(R (R Z6985 u70 70) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z504,Z3325,Z504,Z504⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4539,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u37 Z1880 37),Z5869,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2740 101),(R Z7371 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z670,Z3569,Z670,Z670⟩,⟨Z1350,Z5090,Z1350,Z1350⟩,⟨Z2177,(R Z6263 u104 104),Z2177,Z2177⟩,⟨(R u52 Z2877 52),(R (R Z7798 u104 104) u108 108),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z789,Z3821,Z789,Z789⟩,⟨Z1501,Z5428,Z1501,Z1501⟩,⟨Z2355,Z6854,Z2355,Z2355⟩,(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3136 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u8 Z797 8),Z3830,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1506,Z5441,Z1506,Z1506⟩,⟨Z2368,(R Z6861 u104 104),Z2368,Z2368⟩⟩,⟨⟨(R u8 Z258 8),Z3258,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z985,Z4206,Z985,Z985⟩,⟨Z1629,Z5699,Z1629,Z1629⟩,⟨(R u52 Z2545 52),(R Z6991 u70 70),(R u52 Z2545 52),(R u52 Z2545 52)⟩⟩,⟨⟨Z510,Z3341,Z510,Z510⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4575,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u101 Z1895 101),(R Z5954 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2774,Z7383,Z2774,Z2774⟩⟩,⟨⟨Z676,Z3579,Z676,Z676⟩,⟨Z1356,Z5100,Z1356,Z1356⟩,⟨Z2214,Z6354,Z2214,Z2214⟩,⟨Z2900,(R Z7805 u104 104),Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3173,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z829 u72 72),Z3879,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1526,Z5485,Z1526,Z1526⟩,⟨Z2408,(R Z6918 u70 70),Z2408,Z2408⟩⟩,⟨⟨(R u8 (R u7 Z359 7) 8),Z3275,(R u8 (R u7 Z359 7) 8),(R u8 (R u7 Z359 7) 8)⟩,⟨(R Z1039 u116 116),Z4302,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1652,Z5751,Z1652,Z1652⟩,⟨Z2632,(R (R Z7019 u70 70) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z560,Z3388,Z560,Z560⟩,⟨(R u8 Z1211 8),Z4674,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1961 37),(R Z6041 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2805 u102 102),(R Z7465 u104 104),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z695,Z3649,Z695,Z695⟩,⟨(R u91 Z1388 91),Z5149,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2234,(R Z6606 u104 104),Z2234,Z2234⟩,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z88,Z3195,Z88,Z88⟩,⟨Z905,Z4094,Z905,Z905⟩,⟨Z1544,Z5569,Z1544,Z1544⟩,⟨Z2437,(R (R Z6939 u70 70) u108 108),Z2437,Z2437⟩⟩,⟨⟨(R u65 Z443 65),Z3294,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1098 21),Z4378,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1786,Z5792,Z1786,Z1786⟩,⟨(R u52 Z2657 52),Z7190,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z596,Z3439,Z596,Z596⟩,⟨Z1240,Z4934,Z1240,Z1240⟩,⟨(R u8 Z2030 8),(R (R Z6069 u70 70) u104 104),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2838,(R Z7549 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z724,Z3727,Z724,Z724⟩,⟨(R u91 Z1421 91),Z5307,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),(R Z6719 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3211,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z933,Z4147,Z933,Z933⟩,⟨(R u27 Z1571 27),Z5617,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2465,(R Z6971 u70 70),Z2465,Z2465⟩⟩,⟨⟨Z483,Z3310,Z483,Z483⟩,⟨Z1121,Z4474,Z1121,Z1121⟩,⟨(R u52 Z1828 52),Z5847,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u37 Z2703 37),(R Z7271 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z637,Z3517,Z637,Z637⟩,⟨Z1318,Z5035,Z1318,Z1318⟩,⟨(R u98 Z2148 98),(R Z6093 u70 70),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2863,(R Z7707 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R Z771 u71 71),Z3793,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u21 Z1467 21),Z5394,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2329,Z6781,Z2329,Z2329⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3143 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z809,Z3841,Z809,Z809⟩,⟨Z1510,Z5457,Z1510,Z1510⟩,⟨(R Z2377 u102 102),(R Z6903 u70 70),(R Z2377 u102 102),(R Z2377 u102 102)⟩⟩,⟨⟨(R u8 Z263 8),Z3263,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u52 Z1004 52),Z4238,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1634,Z5712,Z1634,Z1634⟩,⟨(R u98 Z2573 98),(R Z7004 u70 70),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u27 Z518 27),Z3355,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1183,Z4610,Z1183,Z1183⟩,⟨(R u101 Z1902 101),(R Z5997 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2778,(R Z7426 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z680,Z3604,Z680,Z680⟩,⟨(R u27 Z1365 27),Z5116,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2221 u108 108),(R Z6464 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7810 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨Z35,Z3177,Z35,Z35⟩,⟨(R u21 (R u1 Z849 1) 21),Z3883,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1531,Z5495,Z1531,Z1531⟩,⟨Z2415,(R (R Z6924 u70 70) u104 104),Z2415,Z2415⟩⟩,⟨⟨(R u8 (R u7 Z363 7) 8),Z3279,(R u8 (R u7 Z363 7) 8),(R u8 (R u7 Z363 7) 8)⟩,⟨(R u21 Z1049 21),Z4322,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1658,Z5765,Z1658,Z1658⟩,⟨(R Z2642 u116 116),(R Z7024 u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z578,Z3412,Z578,Z578⟩,⟨(R u8 Z1218 8),Z4690,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z6046 u70 70),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2815,(R Z7504 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z701,Z3665,Z701,Z701⟩,⟨(R u91 Z1392 91),Z5161,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2239,(R Z6612 u104 104),Z2239,Z2239⟩,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3199,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z4114,Z913,Z913⟩,⟨Z1548,Z5590,Z1548,Z1548⟩,⟨Z2441,(R Z6944 u70 70),Z2441,Z2441⟩⟩,⟨⟨Z459,Z3298,Z459,Z459⟩,⟨(R u21 Z1102 21),Z4410,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1799,Z5814,Z1799,Z1799⟩,⟨(R u52 Z2661 52),Z7196,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z608,Z3446,Z608,Z608⟩,⟨Z1249,Z4963,Z1249,Z1249⟩,⟨(R u121 Z2093 121),(R (R Z6073 u70 70) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2850,(R Z7652 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z733 7),Z3743,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u91 Z1425 91),Z5337,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),(R (R Z6724 u70 70) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨Z176,Z3232,Z176,Z176⟩,⟨(R u27 Z941 27),Z4166,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1586 91),Z5634,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6976 u70 70),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z489,Z3314,Z489,Z489⟩,⟨Z1139,Z4502,Z1139,Z1139⟩,⟨(R u98 Z1848 98),Z5851,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7306,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z643 u5 5),Z3524,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1330,Z5054,Z1330,Z1330⟩,⟨(R u98 Z2161 98),(R Z6098 u70 70),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2867,(R (R Z7769 u104 104) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z775 u71 71),Z3810,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1483,Z5404,Z1483,Z1483⟩,⟨Z2345,Z6795,Z2345,Z2345⟩,Z3075⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3155,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z816,Z3861,Z816,Z816⟩,⟨Z1514,Z5468,Z1514,Z1514⟩,⟨Z2382,(R (R Z6909 u70 70) u104 104),Z2382,Z2382⟩⟩,⟨⟨(R u8 (R u7 Z308 7) 8),Z3267,(R u8 (R u7 Z308 7) 8),(R u8 (R u7 Z308 7) 8)⟩,⟨Z1016,Z4246,Z1016,Z1016⟩,⟨Z1642,Z5735,Z1642,Z1642⟩,⟨(R u98 Z2587 98),(R (R (R Z7009 u70 70) u104 104) u108 108),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u91 Z544 91),Z3375,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4650,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z1908 37),(R Z6033 u70 70),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2790,Z7431,Z2790,Z2790⟩⟩,⟨⟨Z684,Z3616,Z684,Z684⟩,⟨(R u91 Z1379 91),Z5121,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2226,(R Z6503 u104 104),Z2226,Z2226⟩,⟨(R u121 Z2932 121),(R Z7817 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3182,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z878 u85 85),Z3891,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1535,Z5504,Z1535,Z1535⟩,⟨Z2429,(R Z6929 u70 70),Z2429,Z2429⟩⟩,⟨⟨(R u1 Z408 1),Z3283,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4342,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u98 Z1752 98),Z5775,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2649 52),(R Z7029 u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z586,Z3418,Z586,Z586⟩,⟨Z1223,Z4714,Z1223,Z1223⟩,⟨(R u101 Z1995 101),(R Z6055 u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2829,Z7520,Z2829,Z2829⟩⟩,⟨⟨Z709,Z3689,Z709,Z709⟩,⟨(R u27 Z1397 27),Z5176,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2243,(R Z6622 u104 104),Z2243,Z2243⟩,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3203,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z922,Z4126,Z922,Z922⟩,⟨Z1552,Z5600,Z1552,Z1552⟩,⟨Z2446,(R Z6950 u70 70),Z2446,Z2446⟩⟩,⟨⟨Z465,Z3302,Z465,Z465⟩,⟨Z1106,Z4423,Z1106,Z1106⟩,⟨(R Z1814 u97 97),Z5820,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u52 Z2665 52),(R Z7240 u104 104),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R Z616 u108 108),Z3488,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1253 u72 72),Z5018,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2106 121),(R Z6078 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2855,(R Z7664 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z742 7),Z3749,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u91 Z1429 91),Z5377,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2307 101),(R Z6729 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨⟨Z187,Z3237,Z187,Z187⟩,⟨(R u91 Z967 91),Z4179,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1596 91),Z5644,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),(R Z6981 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z498,Z3319,Z498,Z498⟩,⟨(R (R Z1146 u70 70) u85 85),Z4526,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1875 37),Z5858,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 Z2732 101),Z7347,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z666,Z3563,Z666,Z666⟩,⟨Z1345,Z5080,Z1345,Z1345⟩,⟨Z2170,(R Z6204 u104 104),Z2170,Z2170⟩,⟨Z2873,(R Z7774 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z785 8),Z3816,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1498 u85 85),Z5412,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2352,(R Z6831 u104 104),Z2352,Z2352⟩,(R (R Z3102 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3167,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z825 u72 72),Z3868,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1519,Z5477,Z1519,Z1519⟩,⟨Z2403,(R Z6914 u70 70),Z2403,Z2403⟩⟩,⟨⟨(R u8 (R u7 Z355 7) 8),Z3271,(R u8 (R u7 Z355 7) 8),(R u8 (R u7 Z355 7) 8)⟩,⟨Z1027,Z4266,Z1027,Z1027⟩,⟨Z1647,Z5747,Z1647,Z1647⟩,⟨(R u52 Z2597 52),(R (R Z7014 u70 70) u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3382,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1205,Z4663,Z1205,Z1205⟩,⟨(R u37 Z1915 37),(R Z6037 u70 70),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2800 u102 102),(R Z7453 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z689,Z3642,Z689,Z689⟩,⟨(R u91 Z1383 91),Z5125,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2230,(R Z6574 u108 108),Z2230,Z2230⟩,⟨(R u121 Z2936 121),Z7836,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3188,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z896,Z4054,Z896,Z896⟩,⟨Z1540,Z5508,Z1540,Z1540⟩,⟨Z2433,(R Z6934 u70 70),Z2433,Z2433⟩⟩,⟨⟨(R u1 Z424 1),Z3290,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4359,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5783,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2653 52),(R Z7036 u70 70),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z590,Z3432,Z590,Z590⟩,⟨Z1232,Z4906,Z1232,Z1232⟩,⟨(R u8 Z2021 8),(R Z6065 u70 70),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2833,(R Z7541 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R Z718 u70 70),Z3694,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u27 Z1401 27),Z5210,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2247,(R Z6714 u70 70),Z2247,Z2247⟩,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3207,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z929,Z4138,Z929,Z929⟩,⟨(R u27 Z1560 27),Z5609,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2451,(R Z6954 u70 70),Z2451,Z2451⟩⟩,⟨⟨Z478,Z3306,Z478,Z478⟩,⟨Z1112,Z4454,Z1112,Z1112⟩,⟨Z1823,Z5833,Z1823,Z1823⟩,⟨(R u52 Z2670 52),(R Z7266 u104 104),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z625,Z3495,Z625,Z625⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5028,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2121,(R Z6083 u70 70),Z2121,Z2121⟩,⟨Z2859,Z7673,Z2859,Z2859⟩⟩,⟨⟨Z754,Z3756,Z754,Z754⟩,⟨(R u21 Z1449 21),Z5383,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z2316 101),(R Z6757 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨Z191,Z3246,Z191,Z191⟩,⟨(R u91 Z977 91),Z4194,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1621,Z5656,Z1621,Z1621⟩,⟨(R u121 Z2529 121),(R Z6986 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z506,Z3326,Z506,Z506⟩,⟨(R u21 Z1152 21),Z4542,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1882 37),Z5870,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2753,(R Z7372 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z671,Z3570,Z671,Z671⟩,⟨Z1351,Z5091,Z1351,Z1351⟩,⟨Z2179,(R Z6264 u104 104),Z2179,Z2179⟩,⟨(R u52 Z2878 52),(R (R Z7800 u104 104) u108 108),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u8 Z791 8),Z3822,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1502,Z5431,Z1502,Z1502⟩,⟨Z2356,(R (R Z6856 u104 104) u108 108),Z2356,Z2356⟩,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3137 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z804,Z3833,Z804,Z804⟩,⟨Z1507,Z5443,Z1507,Z1507⟩,⟨Z2371,(R Z6862 u104 104),Z2371,Z2371⟩⟩,⟨⟨(R u8 Z259 8),Z3259,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z989,Z4210,Z989,Z989⟩,⟨Z1630,Z5702,Z1630,Z1630⟩,⟨(R u52 Z2552 52),(R (R Z7001 u70 70) u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨Z511,Z3351,Z511,Z511⟩,⟨(R u7 Z1167 7),Z4578,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z1896 101),(R Z5955 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2775,(R Z7403 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z677,Z3589,Z677,Z677⟩,⟨Z1357,Z5107,Z1357,Z1357⟩,⟨(R Z2217 u108 108),(R Z6370 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7806 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3174,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z830,Z3880,Z830,Z830⟩,⟨Z1527,Z5490,Z1527,Z1527⟩,⟨Z2409,(R Z6920 u70 70),Z2409,Z2409⟩⟩,⟨⟨(R u8 (R u7 Z360 7) 8),Z3276,(R u8 (R u7 Z360 7) 8),(R u8 (R u7 Z360 7) 8)⟩,⟨(R Z1040 u116 116),Z4306,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1654,Z5752,Z1654,Z1654⟩,⟨Z2633,(R (R Z7020 u70 70) u108 108),Z2633,Z2633⟩⟩,⟨⟨Z565,Z3390,Z565,Z565⟩,⟨(R u8 Z1213 8),Z4678,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z6042 u70 70),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2806,(R Z7466 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z697,Z3651,Z697,Z697⟩,⟨(R u91 Z1389 91),Z5150,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2235,(R Z6607 u104 104),Z2235,Z2235⟩,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3196,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z906,Z4098,Z906,Z906⟩,⟨Z1545,Z5581,Z1545,Z1545⟩,⟨Z2438,(R Z6940 u70 70),Z2438,Z2438⟩⟩,⟨⟨(R u65 Z447 65),Z3295,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1099 21),Z4394,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1787,Z5793,Z1787,Z1787⟩,⟨(R u52 Z2658 52),Z7191,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z602,Z3441,Z602,Z602⟩,⟨Z1242,Z4957,Z1242,Z1242⟩,⟨(R u8 Z2031 8),(R (R Z6070 u70 70) u104 104),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2839,(R Z7635 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z726 7),Z3729,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u91 Z1422 91),Z5310,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2284 37),(R Z6720 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3219,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z934,Z4150,Z934,Z934⟩,⟨(R u91 Z1580 91),Z5625,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2471,(R Z6973 u70 70),Z2471,Z2471⟩⟩,⟨⟨Z484,Z3311,Z484,Z484⟩,⟨Z1132,Z4486,Z1132,Z1132⟩,⟨(R u52 Z1835 52),Z5848,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u37 Z2706 37),Z7296,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z639 u5 5),Z3519,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1324,Z5039,Z1324,Z1324⟩,⟨Z2150,(R Z6094 u70 70),Z2150,Z2150⟩,⟨(R u52 Z2864 52),(R Z7709 u104 104),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z772 u71 71),Z3794,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1470,Z5399,Z1470,Z1470⟩,⟨Z2341,Z6782,Z2341,Z2341⟩,(R u52 Z3066 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3144 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z810,Z3854,Z810,Z810⟩,⟨Z1511,Z5461,Z1511,Z1511⟩,⟨(R Z2379 u102 102),(R Z6905 u70 70),(R Z2379 u102 102),(R Z2379 u102 102)⟩⟩,⟨⟨(R Z272 u5 5),Z3264,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u52 Z1005 52),Z4239,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1635,Z5728,Z1635,Z1635⟩,⟨(R u98 Z2577 98),(R Z7006 u70 70),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u27 Z522 27),Z3357,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4611,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1903 101),(R Z5998 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2779,(R Z7427 u108 108),Z2779,Z2779⟩⟩,⟨⟨Z681,Z3613,Z681,Z681⟩,⟨(R u27 Z1372 27),Z5117,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2222,Z6482,Z2222,Z2222⟩,⟨(R u57 Z2929 57),(R Z7811 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3178,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z859 65),Z3886,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1532,Z5496,Z1532,Z1532⟩,⟨Z2416,(R (R Z6925 u70 70) u108 108),Z2416,Z2416⟩⟩,⟨⟨(R u8 Z368 8),Z3280,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u21 Z1051 21),Z4326,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5770,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2644 u116 116),(R Z7025 u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z580,Z3413,Z580,Z580⟩,⟨Z1219,Z4694,Z1219,Z1219⟩,⟨(R u37 Z1972 37),(R Z6048 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2821,Z7509,Z2821,Z2821⟩⟩,⟨⟨Z703,Z3666,Z703,Z703⟩,⟨(R u91 Z1393 91),Z5167,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2240,(R Z6618 u104 104),Z2240,Z2240⟩,Z2946⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3200,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z4118,Z916,Z916⟩,⟨Z1549,Z5591,Z1549,Z1549⟩,⟨Z2442,(R Z6945 u70 70),Z2442,Z2442⟩⟩,⟨⟨Z460,Z3299,Z460,Z460⟩,⟨(R u21 Z1103 21),Z4411,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1800,Z5817,Z1800,Z1800⟩,⟨(R u52 Z2662 52),Z7199,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z613 u108 108),Z3447,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1250 u72 72),Z4971,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2096 121),(R (R Z6074 u70 70) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2851,(R (R Z7660 u104 104) u108 108),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z735 7),Z3745,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u91 Z1426 91),Z5349,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2294 37),(R Z6725 u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z2980 121)⟩⟩,⟨⟨⟨Z177,Z3233,Z177,Z177⟩,⟨(R u27 Z945 27),Z4170,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1590 91),Z5635,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6977 u70 70),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z492,Z3315,Z492,Z492⟩,⟨(R (R Z1142 u70 70) u85 85),Z4506,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5853,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7312 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z644 u5 5),Z3525,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1331,Z5055,Z1331,Z1331⟩,⟨Z2162,(R Z6100 u70 70),Z2162,Z2162⟩,⟨(R u52 Z2870 52),(R Z7770 u104 104),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R Z776 u71 71),Z3811,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1494 u85 85),Z5405,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2348,(R Z6798 u104 104),Z2348,Z2348⟩,(R (R Z3099 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z819,Z3863,Z819,Z819⟩,⟨Z1515,Z5469,Z1515,Z1515⟩,⟨Z2388,(R (R Z6910 u70 70) u108 108),Z2388,Z2388⟩⟩,⟨⟨(R u8 (R u7 Z309 7) 8),Z3268,(R u8 (R u7 Z309 7) 8),(R u8 (R u7 Z309 7) 8)⟩,⟨Z1018,Z4250,Z1018,Z1018⟩,⟨Z1643,Z5736,Z1643,Z1643⟩,⟨(R Z2589 u116 116),(R (R Z7010 u70 70) u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3376,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,Z4654,Z1201,Z1201⟩,⟨(R u37 Z1909 37),(R Z6034 u70 70),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2792,(R Z7436 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z685,Z3617,Z685,Z685⟩,⟨(R u91 Z1380 91),Z5122,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2227,(R Z6504 u104 104),Z2227,Z2227⟩,⟨(R u121 Z2933 121),(R Z7818 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3184,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z3903,Z883,Z883⟩,⟨Z1537,Z5505,Z1537,Z1537⟩,⟨Z2430,(R Z6930 u70 70),Z2430,Z2430⟩⟩,⟨⟨(R u1 Z411 1),Z3284,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4346,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5776,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u52 Z2650 52),(R Z7030 u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z587,Z3420,Z587,Z587⟩,⟨Z1228,Z4722,Z1228,Z1228⟩,⟨(R u101 Z1996 101),(R Z6056 u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2830,(R Z7531 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z710,Z3690,Z710,Z710⟩,⟨(R u27 Z1398 27),Z5187,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2244,(R Z6624 u104 104),Z2244,Z2244⟩,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3204,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z924,Z4130,Z924,Z924⟩,⟨(R u27 Z1554 27),Z5601,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2447,(R (R Z6951 u70 70) u104 104),Z2447,Z2447⟩⟩,⟨⟨Z471,Z3303,Z471,Z471⟩,⟨Z1108,Z4430,Z1108,Z1108⟩,⟨(R Z1815 u97 97),Z5824,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u52 Z2666 52),Z7242,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R Z617 u108 108),Z3489,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5021,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2112 u97 97),(R Z6080 u70 70),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2856,(R Z7665 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z744 7),Z3750,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u91 Z1430 91),Z5378,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2310 101),(R Z6730 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3239,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z970 91),Z4182,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1597 91),Z5647,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),(R Z6983 u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z499,Z3321,Z499,Z499⟩,⟨(R Z1147 u70 70),Z4530,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1876 37),Z5861,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2734 101),(R Z7362 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z668,Z3564,Z668,Z668⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨Z2172,Z6234,Z2172,Z2172⟩,⟨Z2874,(R Z7775 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z786 8),Z3817,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R Z1499 u85 85),Z5415,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2353,(R Z6848 u104 104),Z2353,Z2353⟩,(R (R Z3103 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z826,Z3874,Z826,Z826⟩,⟨Z1520,Z5478,Z1520,Z1520⟩,⟨Z2404,(R Z6915 u70 70),Z2404,Z2404⟩⟩,⟨⟨(R u8 (R u7 Z356 7) 8),Z3272,(R u8 (R u7 Z356 7) 8),(R u8 (R u7 Z356 7) 8)⟩,⟨Z1029,Z4286,Z1029,Z1029⟩,⟨Z1648,Z5748,Z1648,Z1648⟩,⟨(R u52 Z2600 52),(R (R Z7015 u70 70) u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3384,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u8 Z1207 8),Z4666,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1958,(R Z6038 u70 70),Z1958,Z1958⟩,⟨(R Z2802 u102 102),(R (R Z7461 u104 104) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z690,Z3644,Z690,Z690⟩,⟨(R u91 Z1384 91),Z5127,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2231,(R (R Z6602 u104 104) u108 108),Z2231,Z2231⟩,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3192,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z898,Z4062,Z898,Z898⟩,⟨Z1541,Z5548,Z1541,Z1541⟩,⟨Z2434,(R Z6935 u70 70),Z2434,Z2434⟩⟩,⟨⟨(R u65 Z434 65),Z3291,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1095,Z4362,Z1095,Z1095⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5784,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2654 52),Z7177,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z591,Z3433,Z591,Z591⟩,⟨Z1234,Z4918,Z1234,Z1234⟩,⟨(R u8 Z2026 8),(R Z6066 u70 70),(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨Z2834,(R Z7543 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R Z719 u70 70),Z3696,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u27 Z1402 27),Z5270,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2248,(R Z6715 u70 70),Z2248,Z2248⟩,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3208,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z930,Z4139,Z930,Z930⟩,⟨(R u27 Z1564 27),Z5612,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2452,(R Z6956 u70 70),Z2452,Z2452⟩⟩,⟨⟨Z480,Z3307,Z480,Z480⟩,⟨Z1113,Z4458,Z1113,Z1113⟩,⟨(R u52 Z1824 52),Z5835,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2672 52),(R Z7267 u104 104),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z628,Z3496,Z628,Z628⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5029,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2129,(R Z6084 u70 70),Z2129,Z2129⟩,⟨(R u52 Z2860 52),(R Z7697 u104 104),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z757,Z3757,Z757,Z757⟩,⟨(R u21 Z1455 21),Z5387,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2317 101),Z6764,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3247,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z979 91),Z4198,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1622,Z5659,Z1622,Z1622⟩,⟨(R Z2537 u97 97),(R Z6987 u70 70),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z507,Z3327,Z507,Z507⟩,⟨(R u7 Z1158 7),Z4546,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u37 Z1883 37),Z5871,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2764,(R Z7374 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z672,Z3572,Z672,Z672⟩,⟨Z1352,Z5094,Z1352,Z1352⟩,⟨Z2188,(R Z6318 u104 104),Z2188,Z2188⟩,⟨Z2887,(R (R Z7801 u104 104) u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u8 Z792 8),Z3823,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1503,Z5432,Z1503,Z1503⟩,⟨Z2358,(R Z6857 u104 104),Z2358,Z2358⟩,(R u57 Z3118 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38026 ok38026)
