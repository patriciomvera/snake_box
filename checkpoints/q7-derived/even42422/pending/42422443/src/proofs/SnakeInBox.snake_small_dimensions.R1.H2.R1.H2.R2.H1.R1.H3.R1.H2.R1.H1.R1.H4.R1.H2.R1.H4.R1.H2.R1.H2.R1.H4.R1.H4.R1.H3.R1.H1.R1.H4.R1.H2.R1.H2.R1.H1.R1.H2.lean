import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s15991 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 84665214124052) (lf 155655) (lf 155655)) (lf 565315) (lf 991351) (lf 135803645329459)) (node (node (lf 51131384569869) (lf 8117504225823265783834) (lf 51131384569869) (lf 51131384569869)) (lf 16040714383) (lf 9482770504547611443392) (lf 120952453488682)) (node (node (lf 129754989985965) (lf 14898937898) (lf 129754989985965) (lf 129754989985965)) (lf 105785658228184424395685918) (lf 3244363) (lf 999877188910170124)) (node (node (lf 9076653869361316282518) (lf 140751448047696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9298240007368015970476) (lf 8412490009113151242280) (lf 990906273405468684))) (node (node (node (lf 3154370575) (lf 891809487940616212) (lf 3154370575) (lf 3154370575)) (lf 44535120453701) (lf 17114816731) (lf 806241099852414990)) (node (node (lf 1573022) (lf 130849266024484) (lf 1573022) (lf 1573022)) (lf 14832804051) (lf 3326221) (lf 11811577904)) (node (node (lf 1071961176731410598) (lf 8191246178216592326704) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 15101321425) (lf 3342687) (lf 990876586591076364)) (node (lf 1548349) (lf 70926084202605) (lf 9371810775139363586092) (lf 17180917772))) (node (node (node (lf 46731190542357) (lf 14764703764) (lf 46731190542357) (lf 46731190542357)) (lf 6241787981) (lf 139104664527069) (lf 2023444)) (node (node (lf 11879653543) (lf 13959299108) (lf 11879653543) (lf 11879653543)) (lf 136353804878024) (lf 3359007) (lf 16577511494)) (node (node (lf 132503030833321) (lf 120958896275516) (lf 132503030833321) (lf 132503030833321)) (lf 16376439010) (lf 3539321) (lf 96760244813836)) (node (lf 9298023808194401697964) (lf 141303419347121) (lf 8855274920576303972398) (lf 936826793187688462))) (node (node (node (lf 85232590957989897477251082) (lf 10335109146) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 5436465167) (lf 9408965512754617893054) (lf 12012830756)) (node (node (lf 33538124898317) (lf 936845484885409834) (lf 33538124898317) (lf 33538124898317)) (lf 105180088500219139439820828) (lf 3178813) (lf 14899634270)) (node (node (lf 103366442524850) (lf 15838576708) (lf 103366442524850) (lf 103366442524850)) (lf 1941613) (lf 1026915279751708700) (lf 103358656905228)) (node (lf 17114325151) (lf 2023635) (lf 8855464081656258527296) (lf 9530015758)))) (node (node (node (node (lf 4764852231) (lf 10334978068) (lf 4764852231) (lf 4764852231)) (lf 11953940561512800755778) (lf 2023655) (lf 98415820259340)) (node (node (lf 10671579287) (lf 120956614574106) (lf 10671579287) (lf 10671579287)) (lf 7584096337) (lf 3260675) (lf 129754385449002)) (node (node (lf 61026184060971) (lf 17180917802) (lf 61026184060971) (lf 61026184060971)) (lf 9371954918371161194702) (lf 3178833) (lf 103358119706636)) (node (node (lf 4362543129) (lf 130856648556636) (lf 4362543129) (lf 4362543129)) (lf 69826572574767) (lf 6862999537914772619308) (lf 1071971067906097164))) (node (node (node (lf 13825720463) (lf 1071953475719790612) (lf 13825720463) (lf 13825720463)) (lf 876621) (lf 70926889492541) (lf 12013649934)) (node (node (lf 15033958558) (lf 990888681219162148) (lf 15033958558) (lf 15033958558)) (lf 52232641470535) (lf 3277077) (lf 1071955129416925232)) (node (node (lf 1450033) (lf 114361021104176) (lf 1450033) (lf 1450033)) (lf 1843421) (lf 3342701) (lf 1071941381091704844)) (node (lf 68723570860085) (lf 70926084202545) (lf 8855337969871575646252) (lf 9529622542))) (node (node (node (lf 10182981059645553156114) (lf 15972810772) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7315497029) (lf 9445872513900345000124) (lf 84665818234906)) (node (node (lf 90068884478223274941366282) (lf 999920069864292388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6376104027) (lf 3326245) (lf 1112511167710609488)) (node (node (lf 1080961229026328744) (lf 129754989428796) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 131407143297191) (lf 3383707) (lf 114354578341900)) (node (lf 8523358271) (lf 1153054011731837104) (lf 9150611976940543574062) (lf 1152999578522697742))) (node (node (node (lf 119859250970779) (lf 7305703371390492999706) (lf 119859250970779) (lf 119859250970779)) (lf 7449862223) (lf 70927023841345) (lf 114361222430756)) (node (node (lf 26941055082509) (lf 1071953475719790634) (lf 26941055082509) (lf 26941055082509)) (lf 1008927827197329612) (lf 3350935) (lf 15972810803)) (node (node (lf 134153036538034) (lf 8781587036667273412678) (lf 134153036538034) (lf 134153036538034)) (lf 110016824881924623630630988) (lf 1008905279020367900) (lf 1062952873400696844)) (node (lf 11806208975238779568176) (lf 2056371) (lf 9372026969911710318676) (lf 8191291195521168441358)))) (node (node (node (node (lf 122891) (lf 129749620129812) (lf 122891) (lf 122891)) (lf 98531217785703672605851654) (lf 17249018101) (lf 98418102239244)) (node (node (lf 10671546511) (lf 140747824168986) (lf 10671546511) (lf 10671546511)) (lf 1080987069898670284) (lf 3514795) (lf 846773490995847216)) (node (node (lf 97318524477583) (lf 8707709976285125509168) (lf 97318524477583) (lf 97318524477583)) (lf 53332690051153) (lf 3342675) (lf 122052099080204)) (node (node (lf 12416622761) (lf 9445804944504986124382) (lf 12416622761) (lf 12416622761)) (lf 110621361578709332567638062) (lf 9371756731943835041836) (lf 1062970465587003404))) (node (node (node (lf 3288457229) (lf 1062952873400696852) (lf 3288457229) (lf 3288457229)) (lf 1695949) (lf 141304224768237) (lf 3422896148)) (node (node (lf 10773348923201055662114) (lf 990895278289027108) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 14430036119) (lf 3473689) (lf 1062952878165819452)) (node (node (lf 7583703081) (lf 122057602613296) (lf 7583703081) (lf 7583703081)) (lf 1843409) (lf 3285391) (lf 4563697676)) (node (lf 95507501207548606221221916) (lf 62129722499121) (lf 8486529189186280128556) (lf 84671925010446))) (node (node (node (lf 5838725143) (lf 84665214205978) (lf 5838725143) (lf 5838725143)) (lf 7315496973) (lf 70927023726687) (lf 936847139119169562)) (node (node (lf 1417261) (lf 14898937892) (lf 1417261) (lf 1417261)) (lf 14967087323) (lf 3195179) (lf 16577593424)) (node (node (lf 1466419) (lf 13288128580) (lf 1466419) (lf 1466419)) (lf 1925227) (lf 131948911755288) (lf 129749620178956)) (node (lf 12953575599) (lf 111830139851395718072385586) (lf 8486340042399976734772) (lf 8781442890692871716878))) (node (node (node (lf 33537051025429) (lf 96767358402586) (lf 33537051025429) (lf 33537051025429)) (lf 14966989007) (lf 141304359002337) (lf 2023460)) (node (node (lf 59926672416781) (lf 13288128554) (lf 59926672416781) (lf 59926672416781)) (lf 1135030266232471756) (lf 3195205) (lf 17181335680)) (node (node (lf 1564857) (lf 8191345275000580702288) (lf 1564857) (lf 1564857)) (lf 110016824868412175078228012) (lf 1080981565829988380) (lf 122052099473420)) (node (lf 17248559295) (lf 8121131061) (lf 9298185957018279116896) (lf 9445669792535699652622)))) (node (node (node (node (lf 9887797121271134789642) (lf 344084) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 126457663258823) (lf 8389615675) (lf 2023436)) (node (node (lf 14966841503) (lf 114354578341924) (lf 14966841503) (lf 14966841503)) (lf 14430150867) (lf 3195149) (lf 936847140595564592)) (node (node (lf 131403519221903) (lf 999895880608284720) (lf 131403519221903) (lf 131403519221903)) (lf 15101321437) (lf 3162463) (lf 84665214124044)) (node (lf 33539064422427) (lf 9372026984762366017742) (lf 8412580083304722071596) (lf 1062971565098647564))) (node (node (node (lf 1543675923) (lf 999913472794427412) (lf 1543675923) (lf 1543675923)) (lf 1925327) (lf 141304224719037) (lf 114354578415636)) (node (node (lf 15503532199) (lf 557092) (lf 15503532199) (lf 15503532199)) (lf 15101239497) (lf 3244315) (lf 2023492)) (node (node (lf 132503030849709) (lf 140749300564016) (lf 132503030849709) (lf 132503030849709)) (lf 59930162274341) (lf 3359091) (lf 122052099211276)) (node (lf 139100906021037) (lf 132507192107185) (lf 9371972904725949218860) (lf 936826793187639310))) (node (node (node (lf 153935386189846) (lf 10335059994) (lf 153935386189846) (lf 153935386189846)) (lf 1695823) (lf 9445881521099734106334) (lf 16577151002)) (node (node (lf 59926672416811) (lf 1153051255569743908) (lf 59926672416811) (lf 59926672416811)) (lf 14967070875) (lf 3326251) (lf 14764703795)) (node (node (lf 417811) (lf 1062963868517138500) (lf 417811) (lf 417811)) (lf 7449960491) (lf 1144046255204073496) (lf 891809487940616204)) (node (lf 12819325087) (lf 2007251) (lf 9298239976024551850036) (lf 8781496933888400261134))) (node (node (node (lf 51131384569883) (lf 8781496940485470027802) (lf 51131384569883) (lf 51131384569883)) (lf 16040714439) (lf 9482770506747171700960) (lf 98418102239274)) (node (node (lf 59927477723149) (lf 1071971067906097194) (lf 59927477723149) (lf 59927477723149)) (lf 69825498701855) (lf 3342661) (lf 846754799297871884)) (node (node (lf 1564851) (lf 8707863116264642429008) (lf 1564851) (lf 1564851)) (lf 139104396091565) (lf 1144046255204073500) (lf 990900775847247884)) (node (lf 12953526449) (lf 16980549813) (lf 9372063014101892137072) (lf 129751902421006))))) (node (node (node (node (node (lf 286727) (lf 846761396367736852) (lf 286727) (lf 286727)) (lf 581699) (lf 974935) (lf 135804584968243)) (node (node (lf 1302559) (lf 8191291202118238208026) (lf 1302559) (lf 1302559)) (lf 1712209) (lf 9482761497348356702400) (lf 417834)) (node (node (lf 15839232173) (lf 1071978764487606314) (lf 15839232173) (lf 15839232173)) (lf 140202833862815) (lf 3260747) (lf 9529573388)) (node (node (lf 1515577) (lf 122060555403356) (lf 1515577) (lf 1515577)) (lf 9298226494919463764140) (lf 7379481350381815316524) (lf 999913472794427404))) (node (node (node (lf 81605370723245044522893318) (lf 936845484885409812) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 14027399367) (lf 17114816699) (lf 98415820701710)) (node (node (lf 1835166) (lf 140746078634020) (lf 1835166) (lf 1835166)) (lf 16443482325) (lf 3326223) (lf 12013928496)) (node (node (lf 1071953480082833550) (lf 108863462883376) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 17248821471) (lf 3178861) (lf 999883785980035084)) (node (lf 35738222026805) (lf 62129856946257) (lf 8265042159511796252716) (lf 1071986461069115404))) (node (node (node (lf 46732801155093) (lf 1062970465587003412) (lf 46732801155093) (lf 46732801155093)) (lf 7315529805) (lf 139104664395965) (lf 129749620252692)) (node (node (lf 12416589993) (lf 1062963868517138468) (lf 12416589993) (lf 12416589993)) (lf 136354475983048) (lf 3178789) (lf 990906273405468723)) (node (node (lf 132504104607917) (lf 8707854098070271393852) (lf 132504104607917) (lf 132504104607917)) (lf 16376496357) (lf 3187075) (lf 103358119886860)) (node (lf 1135012671898730676) (lf 132507057660081) (lf 8412580084404233699374) (lf 990869989521440782))) (node (node (node (lf 85232590957988797898440714) (lf 1062934181702877210) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 6375989319) (lf 2105473) (lf 96760446189604)) (node (node (lf 59927477723179) (lf 999895880608120874) (lf 59927477723179) (lf 59927477723179)) (lf 105181121531399715726917660) (lf 3244349) (lf 16577708126)) (node (node (lf 1098981675520925874) (lf 15972810820) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 68726792478821) (lf 1080958476085461020) (lf 891816085010481164)) (node (lf 1581121) (lf 2023603) (lf 9372026958916594040896) (lf 1071934784022282254)))) (node (node (node (node (lf 1646761) (lf 96760244764692) (lf 1646761) (lf 1646761)) (lf 11953940565911115702338) (lf 2023639) (lf 12012781580)) (node (node (lf 10671579279) (lf 122056126218266) (lf 10671579279) (lf 10671579279)) (lf 101553901350691461298487368) (lf 3293443) (lf 135805524607018)) (node (node (lf 61026184060967) (lf 1153051255569743914) (lf 61026184060967) (lf 61026184060967)) (lf 9371954918371161194654) (lf 3211601) (lf 108856348934156)) (node (node (lf 3825541145) (lf 140752253354076) (lf 3825541145) (lf 3825541145)) (lf 69826438291503) (lf 7084360466799689891884) (lf 1153035862406725644))) (node (node (node (lf 13825851535) (lf 990895278289027092) (lf 13825851535) (lf 13825851535)) (lf 876623) (lf 70926889361469) (lf 84665818103828)) (node (node (lf 1835200) (lf 999895880608120868) (lf 1835200) (lf 1835200)) (lf 14430134471) (lf 3293461) (lf 990895278289027123)) (node (node (lf 3288719401) (lf 8781587024572645507120) (lf 3288719401) (lf 3288719401)) (lf 15101305041) (lf 3162479) (lf 2818867212)) (node (lf 68723570860061) (lf 62129856716849) (lf 9371846803936382615596) (lf 6936669404126758780942))) (node (node (node (lf 10182981059645553180693) (lf 17180917780) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 5167947789) (lf 9445872513899808129212) (lf 792718200235491354)) (node (node (lf 90068884532267570048622602) (lf 14764703780) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 6241869851) (lf 3424553) (lf 13959299123)) (node (node (lf 1080969475564880044) (lf 130854501072956) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1108016365720846502) (lf 1144009971319988270) (lf 120952453414924)) (node (lf 4228341791) (lf 1085498367919390896) (lf 9371972905825460846638) (lf 792711604306575374))) (node (node (node (lf 14631256219) (lf 7674638252865355120666) (lf 14631256219) (lf 14631256219)) (lf 6375989263) (lf 70927023808577) (lf 122057803939876)) (node (node (lf 59926672416805) (lf 12616957994) (lf 59926672416805) (lf 59926672416805)) (lf 1135030266232520916) (lf 3440961) (lf 15973376110)) (node (node (lf 466967) (lf 122059079008326) (lf 466967) (lf 466967)) (lf 110016824881924623630630956) (lf 1080962874132037660) (lf 1071960072789655564)) (node (lf 11806492703664705601592) (lf 1859763) (lf 8855446079352376918102) (lf 114358739402766)))) (node (node (node (node (lf 221195) (lf 96760244813844) (lf 221195) (lf 221195)) (lf 127008023060679) (lf 17249018041) (lf 12013043724)) (node (node (lf 14966579351) (lf 9445804907121590779930) (lf 14966579351) (lf 14966579351)) (lf 1080987069898670280) (lf 3547567) (lf 98418102403120)) (node (node (lf 131403519221927) (lf 891809487940780080) (lf 131403519221927) (lf 131403519221927)) (lf 70925010329693) (lf 3178845) (lf 163852)) (node (node (lf 12953526441) (lf 130857722298476) (lf 12953526441) (lf 12953526441)) (lf 110621361578709332299202606) (lf 7084387488397454164012) (lf 1071977664975962124))) (node (node (node (lf 5435940877) (lf 114354578554900) (lf 5435940877) (lf 5435940877)) (lf 1794253) (lf 141304224768189) (lf 96760446189588)) (node (node (lf 10773348927599370608674) (lf 12616957988) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 9076798001593970114710) (lf 3490073) (lf 1071960072789655603)) (node (node (lf 7583834161) (lf 8781650074967428808752) (lf 7583834161) (lf 7583834161)) (lf 2105569) (lf 3309935) (lf 108856349065228)) (node (lf 95509714830349899516968988) (lf 70926083956785) (lf 8855464070661142249516) (lf 78068144439310))) (node (node (node (lf 14429708439) (lf 792718200034066458) (lf 14429708439) (lf 14429708439)) (lf 14832771277) (lf 70927023726655) (lf 990876586591281178)) (node (node (lf 26941055131685) (lf 15838576676) (lf 26941055131685) (lf 26941055131685)) (lf 14832853203) (lf 3244331) (lf 1071971067906097203)) (node (node (lf 434227) (lf 990906273405468740) (lf 434227) (lf 434227)) (lf 7449976939) (lf 1080958476085461016) (lf 130849266024460)) (node (lf 12953575583) (lf 2023669) (lf 8855274923874838855732) (lf 846754799835119630))) (node (node (node (lf 51129237069845) (lf 8781442897289941483546) (lf 51129237069845) (lf 51129237069845)) (lf 16040730831) (lf 141304224751857) (lf 129754385448996)) (node (node (lf 33538124849165) (lf 990906273405468714) (lf 33538124849165) (lf 33538124849165)) (lf 69825498701915) (lf 3227973) (lf 693632409685573644)) (node (node (lf 1515687) (lf 120960238452816) (lf 1515687) (lf 1515687)) (lf 110016824881924623227781164) (lf 1080987063388209180) (lf 557068)) (node (lf 12953559225) (lf 16980582645) (lf 9372026976508780085344) (lf 120955809267726)))) (node (node (node (node (lf 1171471) (lf 129749620178964) (lf 1171471) (lf 1171471)) (lf 126458200129735) (lf 17114833147) (lf 129754385448972)) (node (node (lf 122606218076303) (lf 122052099260452) (lf 122606218076303) (lf 122606218076303)) (lf 1744981) (lf 3244301) (lf 990888681219186736)) (node (node (lf 131403384938639) (lf 11811717168) (lf 131403384938639) (lf 131403384938639)) (lf 15101321425) (lf 3211615) (lf 846761396367736844)) (node (lf 94905178124558541550665770) (lf 9372026984762365821102) (lf 8855301941074556616748) (lf 1071978764487606284))) (node (node (node (lf 1812111379) (lf 13959299092) (lf 1812111379) (lf 1812111379)) (lf 1925339) (lf 141304224653533) (lf 114361222430740)) (node (node (lf 15503581351) (lf 13288128548) (lf 15503581351) (lf 15503581351)) (lf 16711950537) (lf 3277083) (lf 936857579513495603)) (node (node (lf 106114751783081) (lf 9445804919216218685488) (lf 106114751783081) (lf 106114751783081)) (lf 64328208785445) (lf 3252619) (lf 294924)) (node (lf 106115557138605) (lf 141303419363537) (lf 9298239971626505338924) (lf 999877188910350350))) (node (node (node (lf 153935386189844) (lf 1062934181702828058) (lf 153935386189844) (lf 153935386189844)) (lf 5436465223) (lf 9445881521099734106302) (lf 1112518860668239898)) (node (node (lf 33538124898341) (lf 1153052355081388068) (lf 33538124898341) (lf 33538124898341)) (lf 1810525) (lf 3408183) (lf 14765416540)) (node (node (lf 1482931) (lf 1071971067906097220) (lf 1482931) (lf 1482931)) (lf 16040960235) (lf 774706000279355420) (lf 936845484885409804)) (node (lf 17114325179) (lf 2007219) (lf 9372026952319524274228) (lf 936826793187901454))) (node (node (node (lf 33537050976269) (lf 936833390257668122) (lf 33537050976269) (lf 33537050976269)) (lf 13893165199) (lf 9482770506747171700928) (lf 103358119960618)) (node (node (lf 130304812916909) (lf 14764703786) (lf 130304812916909) (lf 130304812916909)) (lf 105785658228184424664186958) (lf 3162439) (lf 78069889089548)) (node (node (lf 1466535) (lf 8781650092559614853200) (lf 1466535) (lf 1466535)) (lf 9298240007368016167116) (lf 8855211861385427648542) (lf 999907975236206604)) (node (lf 17248559289) (lf 16443547861) (lf 135800021213210) (lf 130851414065166))))) (node (node (node (node (node (lf 286739) (lf 936833390257324052) (lf 286739) (lf 286739)) (lf 97926681115943860034904130) (lf 2040055) (lf 2023475)) (node (node (lf 52228882915343) (lf 114359544709146) (lf 52228882915343) (lf 52228882915343)) (lf 6510223433) (lf 3162371) (lf 1466410)) (node (node (lf 129754989985965) (lf 15838576682) (lf 129754989985965) (lf 129754989985965)) (lf 140202699579551) (lf 3293515) (lf 1071934784021839884)) (node (node (lf 3825639449) (lf 8781650099156684619868) (lf 3825639449) (lf 3825639449)) (lf 9298240007367613317292) (lf 8412499018511429255212) (lf 13959299084))) (node (node (node (lf 113811198828687) (lf 999895880608120852) (lf 113811198828687) (lf 113811198828687)) (lf 1646791) (lf 2072701) (lf 936847138313863182)) (node (node (lf 15033958558) (lf 96761587040292) (lf 15033958558) (lf 15033958558)) (lf 134155184283858) (lf 3178773) (lf 16577331248)) (node (node (lf 1071961176731410574) (lf 8117504237917893689392) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 15101305041) (lf 3244397) (lf 10334978060)) (node (lf 68723839311931) (lf 62129856946225) (lf 8412616112101741101100) (lf 1153052355081388044))) (node (node (node (lf 46732801187861) (lf 14898937876) (lf 46732801187861) (lf 46732801187861)) (lf 5436448781) (lf 139104127525053) (lf 98416625745946)) (node (node (lf 101166882300070) (lf 1071971067906097188) (lf 101166882300070) (lf 101166882300070)) (lf 136354475966664) (lf 3227941) (lf 999913472794427443)) (node (node (lf 132504104607913) (lf 122058407919676) (lf 132504104607913) (lf 132504104607913)) (lf 1892455) (lf 3219847) (lf 4563746828)) (node (lf 1135012671898681516) (lf 141303419117745) (lf 8855301942174068244526) (lf 9529802766))) (node (node (node (lf 85232590957989897410068490) (lf 1071941381091835930) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 7449731143) (lf 70927023841401) (lf 98418102239268)) (node (node (lf 59926403964941) (lf 11811553322) (lf 59926403964941) (lf 59926403964941)) (lf 105181121517887267174711324) (lf 3309885) (lf 15838576691)) (node (node (lf 1098981675520925874) (lf 8191291226307494019142) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 62129722662957) (lf 1135001672419213340) (lf 990895278289027084)) (node (lf 70922862567473) (lf 2056419) (lf 8412724213885960978504) (lf 108861181181966)))) (node (node (node (node (lf 1638568) (lf 114354578292756) (lf 1638568) (lf 1638568)) (lf 1630279) (lf 13872528070710259515448) (lf 16576184332)) (node (node (lf 12819095707) (lf 8781650062872800903194) (lf 12819095707) (lf 12819095707)) (lf 1008921229322191048) (lf 3318163) (lf 130853897093162)) (node (node (lf 61026184060943) (lf 1153052355081388074) (lf 61026184060943) (lf 61026184060943)) (lf 9371954918370892693662) (lf 3244369) (lf 114354578161676)) (node (node (lf 8120639513) (lf 8781713149551467921500) (lf 8120639513) (lf 8120639513)) (lf 110621361578709332567834702) (lf 8855247897879028072492) (lf 999920069864292364))) (node (node (node (lf 113261375897743) (lf 999902477677985812) (lf 113261375897743) (lf 113261375897743)) (lf 876635) (lf 68726792364093) (lf 3422846996)) (node (node (lf 2885984291) (lf 11811553316) (lf 2885984291) (lf 2885984291)) (lf 14967038151) (lf 3375385) (lf 999902477677985843)) (node (node (lf 4362477615) (lf 8191345257408394657840) (lf 4362477615) (lf 4362477615)) (lf 17248821469) (lf 3211631) (lf 96760244764684)) (node (lf 68723839311925) (lf 70926084186193) (lf 8412724198492798189612) (lf 7674539167076483022862))) (node (node (node (lf 2080579607) (lf 1071986461069115412) (lf 2080579607) (lf 2080579607)) (lf 7315628109) (lf 9335178535360133824700) (lf 806241100657721370)) (node (node (lf 90068884532266470469812234) (lf 1062970465587003428) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8255168603) (lf 3457321) (lf 13960110160)) (node (node (lf 1080969475564880040) (lf 140750105870396) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1108012517094375590) (lf 1080989262411497483) (lf 122052099260428)) (node (lf 8523341855) (lf 1153054011731607728) (lf 9298239972726016966702) (lf 7674638246268285353998))) (node (node (node (lf 119859250970779) (lf 8117360110635189665818) (lf 119859250970779) (lf 119859250970779)) (lf 7449731087) (lf 70927023743041) (lf 135804584968228)) (node (node (lf 33538393350157) (lf 114354578554922) (lf 33538393350157) (lf 33538393350157)) (lf 1135030266232520908) (lf 3522881) (lf 16577839214)) (node (node (lf 93696104730989123072213014) (lf 8781650087062056714310) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 110016382146554406048989228) (lf 1144013269854748700) (lf 114354578554892)) (node (lf 11806492703664705568816) (lf 9224480056518695862450) (lf 9372026971011221946454) (lf 8707800029585975410702)))) (node (node (node (node (lf 352267) (lf 103358119886868) (lf 352267) (lf 352267)) (lf 1035945575865450695) (lf 1153058410315284664) (lf 114361222430732)) (node (node (lf 12819095695) (lf 96760244813860) (lf 12819095695) (lf 12819095695)) (lf 1080987069898653896) (lf 3383707) (lf 891809487940640816)) (node (node (lf 105015240155279) (lf 936845484885573680) (lf 105015240155279) (lf 105015240155279)) (lf 70925010329681) (lf 3277149) (lf 130849265844236)) (node (node (lf 16711622825) (lf 140753461313646) (lf 16711622825) (lf 16711622825)) (lf 140203907735783) (lf 9297996777246626889772) (lf 1153042459476590604))) (node (node (node (lf 5436219407) (lf 557076) (lf 5436219407) (lf 5436219407)) (lf 1925325) (lf 139105067049149) (lf 98418102239252)) (node (node (lf 6912548903) (lf 1062952873400696868) (lf 6912548903) (lf 6912548903)) (lf 15101255881) (lf 3162395) (lf 114361222430788)) (node (node (lf 97318524526761) (lf 129754184122416) (lf 97318524526761) (lf 97318524526761)) (lf 1876069) (lf 3342703) (lf 114354578292748)) (node (lf 106115557187765) (lf 141303419363565) (lf 9150611975841031946284) (lf 846754799298052110))) (node (node (node (lf 14362591383) (lf 936833390257405978) (lf 14362591383) (lf 14362591383)) (lf 15906513101) (lf 141304358887647) (lf 10335182874)) (node (node (lf 33538393350187) (lf 15972810788) (lf 33538393350187) (lf 33538393350187)) (lf 16846135515) (lf 3260715) (lf 1153035862406725683)) (node (node (lf 483379) (lf 999913472794427460) (lf 483379) (lf 483379)) (lf 7315742763) (lf 1080989262411497496) (lf 846773490995822604)) (node (lf 17114341567) (lf 2056437) (lf 9371783757939645825076) (lf 8117414147233648443406))) (node (node (node (lf 33537051025421) (lf 8117414153830718210074) (lf 33537051025421) (lf 33537051025421)) (lf 14027448463) (lf 141304224555201) (lf 135805524607012)) (node (node (lf 59927477723173) (lf 999913472794427434) (lf 59927477723173) (lf 59927477723173)) (lf 69825498701911) (lf 3260741) (lf 78067741605900)) (node (node (lf 1515671) (lf 8781641085360360095824) (lf 1515671) (lf 1515671)) (lf 139104396091627) (lf 1080989262411497500) (lf 130849266237452)) (node (lf 12953559217) (lf 16712114389) (lf 9150666049822886068324) (lf 9445723835731228196878)))) (node (node (node (node (lf 2080497671) (lf 130849266024468) (lf 2080497671) (lf 2080497671)) (lf 126458200178887) (lf 16980598971) (lf 140749501890572)) (node (node (lf 8191210140077751713934) (lf 344100) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 51132995624981) (lf 3260685) (lf 999895880608145456)) (node (node (lf 131404458745999) (lf 7674737344151785357360) (lf 131404458745999) (lf 131404458745999)) (lf 17248821471) (lf 3277151) (lf 891797393312530444)) (node (lf 855787295844221082) (lf 9372022478413690945710) (lf 9150449846254446313516) (lf 15838576652))) (node (node (node (lf 5570207763) (lf 1062963868517138452) (lf 5570207763) (lf 5570207763)) (lf 128657491869900) (lf 141304224653501) (lf 417812)) (node (node (lf 1384489) (lf 990906273405468708) (lf 1384489) (lf 1384489)) (lf 123159665344712) (lf 3293467) (lf 13288128563)) (node (node (lf 132503030849705) (lf 12617023548) (lf 132503030849705) (lf 132503030849705)) (lf 134156258156770) (lf 3449251) (lf 129749620129804)) (node (lf 139101174472885) (lf 141303419363505) (lf 9372026947921477763116) (lf 9529753614))) (node (node (node (lf 85231410240267290920763402) (lf 1071941381091786778) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 6376005711) (lf 9445881521099733975230) (lf 1071941381091909658)) (node (node (lf 24741897609229) (lf 846773490995822634) (lf 24741897609229) (lf 24741897609229)) (lf 68725718605853) (lf 3391803) (lf 1071977664975962163)) (node (node (lf 1532083) (lf 14764703812) (lf 1532083) (lf 1532083)) (lf 15906726115) (lf 810742494416699420) (lf 11811553292)) (node (lf 12819226783) (lf 2056439) (lf 8855446063959214129210) (lf 990869989521653774))) (node (node (node (lf 51129237020685) (lf 10335322138) (lf 51129237020685) (lf 51129237020685)) (lf 16040845519) (lf 9482770506747171569856) (lf 114354578415658)) (node (node (lf 12617908397) (lf 1062970465587003434) (lf 12617908397) (lf 12617908397)) (lf 105784551419033653416149022) (lf 3162443) (lf 936826793187459084)) (node (node (lf 1564839) (lf 129756331606096) (lf 1564839) (lf 1564839)) (lf 9298240007368016167084) (lf 8855446048566051340318) (lf 13288128524)) (node (lf 17248559281) (lf 16443547829) (lf 16576307242) (lf 140747018862606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 990876586591076372) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11953868503918762827842) (lf 2089207) (lf 135805658841139)) (node (node (lf 10551960982613777367054) (lf 8707800036183045177370) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 7583965257) (lf 3227907) (lf 2023466)) (node (node (lf 1433647) (lf 15972810794) (lf 1433647) (lf 1433647)) (lf 140202699514015) (lf 3342667) (lf 84664140333068)) (node (node (lf 4362543145) (lf 129757136912476) (lf 4362543145) (lf 4362543145)) (lf 69826572574823) (lf 9371729710346070769708) (lf 1062963868517138444))) (node (node (node (lf 11678236815) (lf 11811553300) (lf 11678236815) (lf 11678236815)) (lf 1712329) (lf 70926889492573) (lf 9529876494)) (node (node (lf 15033958558) (lf 936845484885409828) (lf 15033958558) (lf 15033958558)) (lf 1761367) (lf 3227925) (lf 1062946276330856496)) (node (node (lf 1071961176664227982) (lf 8191291214212866113584) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 17248821469) (lf 3309933) (lf 1062934181702746124)) (node (lf 33539064504349) (lf 70926084202577) (lf 8486403088396713525292) (lf 936826793187508238))) (node (node (node (lf 10182981046451145187346) (lf 15838576660) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 6241755205) (lf 9445872513900345131196) (lf 135800021090330)) (node (node (lf 90067113590792198824411146) (lf 1153035862406725668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1794139) (lf 3309861) (lf 999913478498795600)) (node (node (lf 864788446912544936) (lf 8707863105269526151228) (lf 864788446912544936) (lf 864788446912544936)) (lf 131407143526599) (lf 3375485) (lf 108856349114380)) (node (lf 1564735) (lf 1153054011731837136) (lf 8855446057362144362542) (lf 1071934784022069262))) (node (node (node (lf 14631026843) (lf 792718201376342042) (lf 14631026843) (lf 14631026843)) (lf 5302181903) (lf 70927023841377) (lf 114354578415652)) (node (node (lf 33538393350181) (lf 1062946276330831914) (lf 33538393350181) (lf 33538393350181)) (lf 9298167940976811344076) (lf 3326269) (lf 15839158380)) (node (node (lf 134152768102578) (lf 114362497499206) (lf 134152768102578) (lf 134152768102578)) (lf 68726792429613) (lf 810743593928343580) (lf 12616957964)) (node (lf 70922862534705) (lf 2056403) (lf 9372026963314640552008) (lf 8117504219226196017166)))) (node (node (node (node (lf 106507) (lf 294932) (lf 106507) (lf 106507)) (lf 98530627489893313900199942) (lf 1693419988264583224) (lf 12012830732)) (node (node (lf 14966579355) (lf 129752707727386) (lf 14966579355) (lf 14966579355)) (lf 1080978823360118984) (lf 3416479) (lf 135805658841130)) (node (node (lf 61026049810447) (lf 103365904662576) (lf 61026049810447) (lf 61026049810447)) (lf 1843297) (lf 3293521) (lf 120952453234700)) (node (node (lf 12953526453) (lf 129757271130206) (lf 12953526453) (lf 12953526453)) (lf 110620845065368920025317422) (lf 9297969755648862617644) (lf 14764703756))) (node (node (node (lf 113261375897743) (lf 12616957972) (lf 113261375897743) (lf 113261375897743)) (lf 99740291233317385855844362) (lf 114852675792889672658419772) (lf 12012781588)) (node (node (lf 10773132750418941878306) (lf 1062946276330831908) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 14967038103) (lf 3424537) (lf 12616958003)) (node (node (lf 4362477609) (lf 120958090969136) (lf 4362477609) (lf 4362477609)) (lf 17248821457) (lf 3260783) (lf 103358119837708)) (node (lf 68723570810909) (lf 70926084186161) (lf 8855446056262632734764) (lf 8117261024846317568014))) (node (node (node (lf 5838675991) (lf 1153052355081388052) (lf 5838675991) (lf 5838675991)) (lf 6241755149) (lf 9445872510601273245884) (lf 936833390257528858)) (node (node (lf 90068884532267569981440010) (lf 1071977664975962148) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6376087579) (lf 3162411) (lf 13959618640)) (node (node (lf 1080969475564863656) (lf 936857579513495620) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1108016365720617126) (lf 1144046255204073539) (lf 344076)) (node (lf 12953575611) (lf 1153054011597390000) (lf 9372026949020989390894) (lf 96766553096206))) (node (node (node (lf 15944730714125) (lf 8191147086930162090010) (lf 15944730714125) (lf 15944730714125)) (lf 14027448519) (lf 70927023611969) (lf 1466404)) (node (node (lf 59927477755949) (lf 557098) (lf 59927477755949) (lf 59927477755949)) (lf 1135028616763703500) (lf 3178821) (lf 17180917811)) (node (node (lf 1515699) (lf 130855172161606) (lf 1515699) (lf 1515699)) (lf 110016824881924623630434348) (lf 1080969471201902620) (lf 120952453627916)) (node (lf 12953575601) (lf 8121131093) (lf 8855464099248444571744) (lf 8781587005880947834894)))) (node (node (node (node (lf 3020136461) (lf 114354578341908) (lf 3020136461) (lf 3020136461)) (lf 117661570236615) (lf 2056315) (lf 1466380)) (node (node (lf 14966579343) (lf 103358119886884) (lf 14966579343) (lf 14966579343)) (lf 102157552558725185994768402) (lf 3178765) (lf 936845484885434416)) (node (node (lf 131404458762415) (lf 990888681219326000) (lf 131404458762415) (lf 131404458762415)) (lf 70925010313297) (lf 3342685) (lf 84664811470860)) (node (lf 1531963) (lf 132507192058031) (lf 7379562415175108132908) (lf 14898937868))) (node (node (node (lf 5436219405) (lf 990906273405468692) (lf 5436219405) (lf 5436219405)) (lf 1794255) (lf 141304224719085) (lf 108856349188116)) (node (node (lf 11745435815) (lf 114354578554916) (lf 11745435815) (lf 11745435815)) (lf 16711868617) (lf 3195163) (lf 1466436)) (node (node (lf 106114751783085) (lf 130853695766576) (lf 106114751783085) (lf 106114751783085)) (lf 55531981545509) (lf 3482023) (lf 120952453365772)) (node (lf 139101174472891) (lf 132507192107217) (lf 9298185928430976794668) (lf 78069889269774))) (node (node (node (lf 153933305790484) (lf 990876586591158298) (lf 153933305790484) (lf 153933305790484)) (lf 15906611405) (lf 141304358887615) (lf 12013748250)) (node (node (lf 26941055131661) (lf 17180917796) (lf 26941055131661) (lf 26941055131661)) (lf 14832853147) (lf 3309867) (lf 999920069864292403)) (node (node (lf 417827) (lf 13959299140) (lf 417827) (lf 417827)) (lf 8255299691) (lf 1135039055815114776) (lf 96761587040268)) (node (lf 12819325103) (lf 2007267) (lf 8855464075059188760628) (lf 103363622961166))) (node (node (node (lf 51129237069837) (lf 103364428267546) (lf 51129237069837) (lf 51129237069837)) (lf 14966972615) (lf 141303956250817) (lf 96760446189610)) (node (node (lf 59926403915789) (lf 13959299114) (lf 59926403915789) (lf 59926403915789)) (lf 53332690001951) (lf 3293509) (lf 78068144259084)) (node (node (lf 2023609) (lf 122059750096976) (lf 2023609) (lf 2023609)) (lf 139104396091621) (lf 1135039055815114780) (lf 140746078846988)) (node (lf 17248559293) (lf 16980549845) (lf 9372026978707803340900) (lf 122055320911886)))) (node (node (node (node (lf 3154239495) (lf 96761587040276) (lf 3154239495) (lf 3154239495)) (lf 1646665) (lf 17114816747) (lf 140754065293324)) (node (node (lf 15101075615) (lf 129749620178980) (lf 15101075615) (lf 15101075615)) (lf 51132995510293) (lf 3293453) (lf 999897535378866224)) (node (node (lf 855780697969049742) (lf 8117459201921619902512) (lf 855780697969049742) (lf 855780697969049742)) (lf 1843423) (lf 3318163) (lf 936833390257324044)) (node (lf 1126004373065261234) (lf 1974385) (lf 9298023798844391161900) (lf 15972810764))) (node (node (node (lf 29139004497941) (lf 999920069864292372) (lf 29139004497941) (lf 29139004497941)) (lf 5436448837) (lf 141304224522429) (lf 1466388)) (node (node (lf 1333096279248805926) (lf 999913472794427428) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 136354475983060) (lf 3326235) (lf 13289021510)) (node (node (lf 132504104607919) (lf 114361826410556) (lf 132504104607919) (lf 132504104607919)) (lf 15839568098) (lf 3506553) (lf 140746078584844)) (node (lf 139101174472877) (lf 132507191877809) (lf 9298276000423524368428) (lf 846754799298101262))) (node (node (node (lf 85232590831888008332066826) (lf 936833390257455130) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7449747535) (lf 9445881518900173848766) (lf 3422896164)) (node (node (lf 59926403964965) (lf 891809487940616234) (lf 59926403964965) (lf 59926403964965)) (lf 68725987057749) (lf 3440955) (lf 14898937907)) (node (node (lf 33538661720085) (lf 14898937924) (lf 33538661720085) (lf 33538661720085)) (lf 16846266603) (lf 837764092583575580) (lf 1062946276330831884)) (node (lf 17114325167) (lf 2023651) (lf 8855446067257749012544) (lf 999877188910612494))) (node (node (node (lf 51131384569877) (lf 108861986488346) (lf 51131384569877) (lf 51131384569877)) (lf 14966972559) (lf 9482770506746634698944) (lf 114361222430762)) (node (node (lf 15839133869) (lf 1071977664975962154) (lf 15839133869) (lf 15839133869)) (lf 105785658228184424664121374) (lf 3195211) (lf 990869989521211404)) (node (node (lf 1564823) (lf 130855843250256) (lf 1564823) (lf 1564823)) (lf 8855504637150434525356) (lf 9298239963929923944478) (lf 1071965570347876364)) (node (lf 9445602264933595545776) (lf 16443416757) (lf 135802302988339) (lf 9445804900524521013262))))))
set_option maxRecDepth 524288 in
private def p15991 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3c06e80ad0032121c24d4a4589121422264c4c90a5102c605680b09487133c26b49bb9376136a520ca1100c528fe0758353148228fa4d5c9ab016128961328a2494830c3426d442f8672082a211c21f00190f461e8842e84ef089413b41db8846076c22d4a3f8672269a51ec0bd015d269e1a989a6945309a424445478052151c01549f1945200622a3c1dd13e110be2a3842e94770d640644a3986b627da51bc4a9093928d604289c69467025c13f802894630a0408d8a2f8a4e00a2516c329014528ae19682ec92cb0a044b24a29900608221aec35f06ba0fb2156c03b00de0ab2513c0dd05530d6405682a8944b0d6427e44cb8536132a511c44113ce08f20ebc1d70839281e0378a069437091c50d4a2184f600aa21bc43707d9287e12b8a1d88760dea50dc29f040d286624184810836118250bc1db0846118250ac23104720dfa509c35b07720dfa508c439045d283e19a837e941b0b2c0314a05940a2822505c339015a0dc44e980c8861311541844a09807601cc02f4045867200ec124820100260d54056822f0a0e13fc21c84c909e6017c05980450415281e01d805e80d70234035841d139d0d8e1b182e4940b12d414b4a03815a0322500c50709b20324083802693fb27f406449ff86da26fc14b49fd89b2141a4fdc23b073127260fe80a08553043c064429d80fa006214bc29f041500f614e82a9007a0a5a4ddc533071d26de16589a98076018a4b6c1fd0151259608c802a8a9307c40554545859e271a2a1c279042d14ee14080288a570464140802c8a3f09ec01745198182030c0c0451184f600a2282c24b136d0ab600989c884ef09dc15640c7802a031a066c0150199081e1008206819f005406740cb802a032a206c0151351082e100820a840b0804102420984020822200c4010819103e200840e80cb004c032405d80260172031c01300c5018600980608423080c108405f8026017a011c0110045083e101820e8033003c00c441d82ba1072274c96504b625b2273c4e909cd136627484d8899313a426444bf89d212fa251c4e9094513f62a284fc8983152426044e58a3e1392243c53b090d12262a18488890b150c24245038a8614aa280c5430a310a5e2888296845f140c11744ff8a0208ba27ec4ff045d136e282822e891313f4117416d89b605b2003c489000d122e2458006890f121c0034485890a001a1a6c409069904962038124932f10244dd4459880e1162230c40708c1116e203845a88bf101c22f44bb8812265a1a5c40906950d3e204834e8567102c159411b8502046a1f1c3e3097513b613a802888e711cc27649f985360ba2298c39105fe14bc28ec5310a39271e007806f0076271c00c49f784f208f24f3c2d513cd27d606180c1011a02240c049ed8186030429389ed014127ce118823705d127c608881808a67147c29949ef88a20e424f6c5270276009a4f5c083014527a64df836c8237046c01549e785a60fb24b2c96504c609944bd49e5891a12f225bc545096d278e04780a293c30b6404d80668933151424c45158a2a14c427a49cd832602aa267c9cd099d040622581010b751fd6214842d0fe9067e0ae819e93bf06643a449dd83c21172253c53b094d12d625a89cd8a8613ba4b4c2d1139925964b6896904d225924b6c25f04ba25b24edc2270525276612989d786560a3220ec41d033d275618982e293a726e429144a189d212824e8c3f7088d12ee0bd83eb069510e629884ba886710cc21c83ec83e307c40fd8180933b26741b74527812202540c0430d8a3e149a185c30d046e0c2a22ec40708b906760ae819c939f0ca417649cd86320bb2283c507045d272e278850a833b07640ce43f587ea10524e4c2cf010a017a278c54509e1271e02f882b933e125a401c4a109d213e20b8c17101891c8649489230442246a1a6c0b906990fce20283f28a7f089c146453d83c2029a29cc2a107d914de1f3844889db10140ca83f2882b10140ca841489d7101420a44dd810220ba247c07f0e4106f6203841b08b105960ad81bd031e0fe40b2419b891e13740cd418b816a062a248c059092214fa0b4c15b02d112560ae8494899b200c03b882a8927124c27644cb86520ba2257c53d095d12560e7819c87a3125429c83d0896713ac29e84ca83d307a4257853d09d50fce1f9841489630fa40c0418b831602fc02c84cd0a6e12c2248c4910965058e0ad816282cf056c0b348e7938e239c07b8740938f037406f875e91bb03e446e44198832066e0aa819a938b22bc39680e51129049620d845a8247048c0be812493870ca405549c189ea12a629884a8889f0b5c033416182b60582225c44f07aa112a1a1c15d03390cfe19f83d70685268e1178019134613f2156c2ad042d26fe29284f38a7613ca4dec17d03fd26ee05c834e8193005406449b98a86133a4dbc20109de081c14d82ee936b0b8c4d9c49d136314c428a44d78402092419c8208891b123426b49af86b608f24d6c201041202cc4d5c4f7098f147c26344d18a8a13424d4c3590212032227dc54309f5269e1d2836c934b133c4d1c543092d268612a83b704e60a3a181c1e108360c0a4cfc54309692676293851f093d266e24d84c58a761312238c27500550a5611a823905190a4e149823105290c0e203830308e211724ccc409017206024cbc0b90695) (q (ReplayFast.packedGroup 6 0x2424384d30a020d4425286828c6f0c94365450180660804008815902ae054c00484850986023436580f301660f0c50744cb893e0d6439e44ab800e1b62252c15502ae0384066438f898e28f21b2c2d705d909be4fa80a0803f0b5c265401d840200440ac815502ae130c4dc8485003e031a003c031000e13d42548a77003a18cc100801102b2055c2778485001218dc27b84c70066005c31c822304de18b41478a750672190a00ec00709ea12a453b8201002205640ab84ef090a00c4019801d0c71022604480a0800f001c03e863c800f001c31e401d8c66092c004863704de088c316828f0c8603dc19c8019133629f2003c03114f229ec374826d0496004450d829714e6001c10f84ab094a12a4004801d003e14cc280849d053a1b9434a826f14e2085c1a282a706ca1a9c12a831b051a1a7418782fd85920bf21b2c35306ca0e3a372c21f0d7a023413780f7051e1b9253bc29f14ed29ee53c822714f5270603e8a1b138229ca53ec0f714e929ee0188a7b14f1283603b8a0c94f729bc3504a0d82b205545064a7980661b2a53bc15902a601f40244a7582ae054c059400782b2055c1008a730952001a539c15902a60a7c0244a7184de08624e5c9cb05150c961298324851f09541474a6f877e144a536c1dd024129ae26284d2937709a44dd4a4184060b24131848893570b24172428f87860a3a0ebc9ab041106e60dc81d68927004c0cc835914810276029809c83d7124c0f5416387f2058a3d9c0e50f65294e16589c683bf077c22f40cb9372267c06580c7045a00140314433886611f221fc43f05d90ff60c883fd02cd292e1df84ac83d3041c0a6405783d2015a522c445070113fe27984fe91bb02b420643ed88860fb2457c2b10692060244bc35914a50e3613d8511042e020c15382fc805f143c0178533045a0e321b1c24106c520ae07980188f0f2914145453589b214d23b4c26f044608623afc30f01511d5606180c10ea3149c013474183ea02aa39ec48d01991a660cc807900c514c6044806685ff06440b042fb805200ac04181070a6100be13d850f0a1214cc28082ff05f6020c153802f043a041c1a283928c4b097c11f8a1b1396292a2cac33101510c6e18d85948c43092c10345af8222149c054451784ae08ec1ba82ee864b09bc1928516865f0cbc149416b812e144202dc43d0469015e02d816b00ad09c613782710565083e132820e8b4709ec10b459584e20a32135c26704d5163e3de87e106721fe22c4c589120a03e4475458981ca03844a441af849208fc3c341ab8496091435a41a780c620ac00c415b82b606bc0d3858f035615720d3c1af0352069c2b241af82ba056c2ca8589035e157a2c9c5930c421da22c9c5930c4a1d5407187408b2722bc3af458b8b1616bc14385a28b170a1414485a8835b03dc0728896834b068c0d281ad0e7a036c3a841ad81c203cc44f41a5834603d407180f90e55068e0d2859f0b1e068c2ca41a5834a164c0d4858a834b06940d685888c4b039446e43738da20884360436b86d608a41b946118c121842310c0f1115d184634c862100661842304c609006200dc31246098c2a00d430449118eda00d437d48b5893e0062457c8b5122203cc45748b581da03a445a476990b21da4073873c94d31cec19c879c94cf00d43ae4a65806e1f3a508ca110f0a08fc3b94a11849609144ab4a058546279a4cec0310fb5216607880eb01de1cba1ccc409080e0e62109c2b304260b121b3c0770596017a1b1c2c904ba13f2108c00904210bae175823305e10d2e128899d00310c860fa814a811b0d2c460873b0ce219bc1b187bd006222b40468321044e00341498145015202640498518811b1cec1b187bd006222b41a588c1044e0234198800d01520514149426b8012083a046c66f11a209ac42c808d0e760d8c3de8031115a19c404482ad8a320032135c3630f7a09ac39d8031115a22e4125834b1182299c407800f055a0b3c21c822f044e0d9c289c33105250d9e1e183bf11a60d4c46a43638e7622e4125834b1182203c1b18a3309da09d425988d10106216416789c7140e267c289822713b2232c14f8a0505ca0d9c19888d304aa0a321a5ca670e7600dc45680330f7a0d2c46a8a651466234450888cb06220b2412f8245001e203c1b1822f13620b8414f88b894231cec01b88ad0696235412f80330f7a28cc4688245001e203c5328a67145a020c0458859059e28445034a67840222e2532c3591139298e4db804903520b92504c2cb1411268611389a094c3041c238451784460a32273c4e70a2d297e19981f70155297625f851694b7125c00c4a59844e003252bc33101552956103851505c10d8e39d880f00fa01bc03d88cb10b222cc1b188ad006e00c446087bd0967022c276436383ea0d8c04587bd0066230419580aa86c707d4050406b80d6019a05fc363041502d605a80be870b07f41bec33301550d2e01989650f7908d61be823507090b661cb80bb069507b605b80c4823b0b6403440bf817e12cc0f64059809a0162016c11d012a00b2529c10901951306164824109b512b6129832b0521021e0198059010e1304256445d86b60e0220dc41b08b9275616489d494a30b4413e823c949f0c441454a4d83c21182525c317074e0a2a1aec2a105460d72184c27d0611292604580a2948f) (ReplayFast.packedGroup 6 0x5640aa82eb05da0a6c163820709de267c014808300ca1922063c29b040e13dc2468a61018d026e04d8153003e03440ac815502ae092c34186af034e006424f8497091a267c06680c70c7a08b40838063004e00ac04582810cb9069e03d807507f218aa04dc09b006e1b2a0a9c2230db2069c0a984710966041c2b3838884471b640d381530cbe28cc27684b30106159c11141a782a609d400f80d101361b64374824b0d22020425980190c961b9424b415382a600dc519850f011611220a9c09b02a61a6c1c6869682a7026c00f80d10402003c0d3822f06fe054c49f437f8496020400c849f092e12344cf8a0d0c922594252865c82a725940a9422f84961aac340837f0032127c4b2848d094a1b720d3c24b0402003c045852b0db2069c00c808102a624fa0d3c08b02aa055c24f849b091a129c53b8027020e031c31841538cf61acc31e83591466123425586ac8137007c07d86a0803f007c003c0070c4d007e117847504ae026c01b830302b20554125893f01da28cc362801f0c9e01d416781a6803f05640a9824b0c72007c03d8049146e0062181c275044e276204dc22f01361a4423a815902aa092c519869d07f2192c03a82cf0606018a1fcc08b089d0e36348808104960fe43258a0d060710e424e8303003108be0ac8155049611d412b8445097a08bc13a89d90656087c17682eb058e0a6c10384ef133e00a404180650ca908be23a844504ae08bc0148237139d08be23a844504ae25a411780370d8a12f432782cf02b20554125808300ca10e424e84d500de18e2117c475088a095c04d815902aa055c0a9824b045e09d44ec832b043e0bb4175823b058e0b5c14d83830c96081c19a866309de26b44cf801700c508be04d8475088a095c4b4869d02b20554125800f0d2e12f432582cf045e01940418029046e08e414082ed0c6e0cb41e6422f84ba080425c8439096e13cc117851b06a20e0c19a8209043e0884142838d0d2912f6222825705ae273a23ac4bd01361a8401b84750a1e28cc27684710106041c2b382230ba20e260aa815704960e222e8c649141a12e42538a770c59088e0ac8155049603a400c82230caa125c4cf80648acf01dc32a44bd81361a8401b84750a1e05640aa8653146613b423886d70106041c1678065097a10e4246849d0ace092c00c80d70d01159e0aa8157002e031c340450f84961b0c3278a0d00ee10e424e84d58032035c33e447581361a8401b808b13c212cc224c51102ae092c100800f0d861b1433e86bb059200a406b8263050228041ac86d287f3022c288869504422704319438981ae17f4063437f8d5601d43294303860603b406b867a86071a440708676852308c411c838284ff0f541f2834082c7102c029818082a315b42b583890acd026e003809b0c4d033e12b844512d1026e0b183c30d96026c0b183c1073e092c321825f019e09ec13f86830522143c36f86ef0d7a0c54110828a819f190c12f815502ae00ac083868306b2033c268852d072228cc36f84510ddd026e0b183c107860e7c04d86cb0496190c341835903ea09fc13d825902a205540ab86050dbe1bbc35e831504420a2c28584d1019e041c3aa81468137058c1e083c3073e25940ac815502ae00a40158083020e0c0c33e86d30daa0d6406784d509a210e4296835f0d8a026c327863900de01721afc26913dd0c0e015810702aa055c1258201001e190c12f8a330d060d64067848d09b60b1c1118257088a273a111c6d905921b7a0b1c69902c608c411c827504f60dfc19a86cb0496190c341829109ee088a148c48d094a1aba111c20904421af20b1c1510bf6058c4cd84ad0c01058e2fd815102c618044cd416380560444083802903ba1a644b2815502ae092c12a828f0522087c1118643069e1a0c1ac80cf09a613cc104833506fe08d41af841d060617441fc844908ea053c06181628ba305540a985d50ba60e1c2e845fd891a22d22fdc0290d3225940ac815104960804519808b133617f430386030bfe17ec12f82cf00ea124a4cdc029012200ac0ee85190a8e07e40a746e9844e0a3a372c99f14191a660a885010c0a27b2321c9650dd1188606f8a0a849b09344ff44c1859e28d2255c25d098110be00a8a24807b080c01e432585961a620d6c0f90359099e0ca81ec8423099c10841af849606ba178c249085d00b6140802c853b093c14e428d80e626da00ec24913d20822003c4ab000e03ec00e4007800e00cc321803109560804008815902ae1a6c34b8445064a0cac00482f105da121414d823709de0a3410f86208d4f08e41c0401d800e00cc32184ab02aa055c36c8445003a0e7c1e183c1077219f436a86e9021e09b41ac86a68ccf14b41c8401d8956001c01986d9088a190c1c08239095a12ac01980070c861b6437283350cfa007433346e5888a05540ab8a13046a0e0c374839f07860f041a8826d0cfa1b5408786a7819e25a426886c50a5a27ba321c25504ae1b0a31ec15502ae02ce1ac80cc803b055c0a980dd003a02ca31bc257148914060fa814e895712ac01886a0864b00c40198695064a1a5a255c4ab0a0200cc31b44a586b21292280c50101a212ac100801102b205540ab80090066121c2698683018e043c36586e9078609cc25645018d5e12ac01982570a0218de31b86bc8a030804008815902ae))) (q (q (ReplayFast.packedGroup 6 0x12b43f9454986da0dac1a985510fe225343ff85490fe915462148427127e1f643ea854984e6292a2a0c7bd03d21f1229cc36d06d60d4c1aa87c10f921f1c2138273077e12b43e1452988021fea28bc3850a4a092c1b0858f041213dc186851701f20db41b583550f7e10a43e440f981ee03e43da4517870a149412583610b1e0824279850d09ee0c340fa82a306e2145a292c3ad0ff9145e1b6822b05150bae19482ea88af0ce426b84f7098e12340f4c62b03d202c21b7c3a106dd10061d0862687e303dc04643e586720abc1e5c22111750e96202840709010e5e11382cc86e30c3c055435792e60e2441d432f8f520e243f942f384f2120c23f841308ae085c457821885bb024c05442cd878a0cba151c0f70f65098e03b82cb1345029652680a4849b0d543e041eb833201d40658a5a83d302f40f441d7849613e4250801909de003c10083530ca60b741b841b793ee0e6c52882d513b902fe03e829f049a02fc14e4191854614e205fc22d093a26c424d84f3049202fa0c1c96b0d0221fa099c3a30c4d04c6037868114b5011641d88850a8a25da021c0ab0aa20594021856a808301140208928814f029c0e781b70839031616b85168173098c063404185e6092c0228a33008208942888083011604c40788095001a09ec10c80b9067e03140c181950326064409983cb09760f9423082af074a17dc2fa85e10bae16cc23581c907e210040828541034207aa099c33f0a22020c510827b04320bcc125839701fe04c407882af0b6604cc2cc413192f220f444386910a89010602282cd02620e941e582f301e2092c19f82af0aaa25fc4d385250a5213cc250820b0032010441d4131808a1b4436682f3059a03c4022833f055e03fc1408029012228cc5188131043e00340ca81930b3204cc2d983cf06660b142ba82c2826328c417980f1008a0abc14080290116092c10484f90942006409880bd0326075c055885f065201dc4b94131808a0abc17980f1067e03fc140802901160244041811b0b0220ec098864306521522166c04512f90abe19c88c082ef0d5c166848880ab0abc02a40458d2a05dc10f82f30496080402285a504f609dc10c8345005228840458107126a24c4303893710e20d4c2ff40458d2a0bcc14089350b4a09dc498825d0d2e00a441388ad0106022c472804510e1169634a81770442248a2bac299056510ce0fb843284b7211c037888e82ef0bcc34a869902ee089419f863101fe1a5c2d241778d321a5451982f304b605dc2ba469b87a60f8420282a50581181634f864d0a8a18d22bac24b067e18c41e58607041213cc286828b0c0a005c2ba4605861e16cc00e810506a624cc055831503ee24ea0bbc2f30d2a1a6434b82810052024407f811b1466096c125833f0c621a6c351820902ee13cc286869d0512181419985ac8d3b0a2c18785498b6615241e7469b8d461a9451846998d2a24d234bc0e511c91a5601b82f28d2303a406b889e8d07020c4e345ff80260b3c4dd40bb84f6086451080bb0bfd1a0613480c68cfb066444b4097812e1b24363852685e70bcc3c2467b8cbe29745044633874618ca27fc35309fd19de50d85150cbd198e0418510808b0b3c022465f85960a7c03982e08c03041c324430b8816101c18543b182120d6405689fc85e70bcc3ce875d047e08841d886008cbb0b3c27ec4fd0a5918063be8a210e76041c300874e85e70bcc3ae44ff89fe135a31cc25d149d187e4e58a1a85e70bcc3ce83b1146608fc39d878f0f2e135c188825d1395187650d871285e71e7417988590f3a0ec453486390e9d180e0b1854d880a0b0a179c329015607cc0fb80a3012a1e741d88a33067e0f3c53485ef0cba0c5430f82f30c3a28c2179c45f04ba0ec411f85ef0a9a17dc18a82f30e7e180c3d2465d94661e5a32ac1d102410dc61248209137e0dc2329c35304ca1222327c35304ca13f2325c1d508bd026e00a809a86df0d4c1b7444d889a11ea1d2c3a512fd190e321888483af092406c88c1015a075a324ca430c55190e23a89728c7b20ec23a88848c730d5400e41d78672075a31bc2cf092518ce19c862684b7096c12e89208c630ce4456462d88aa0c74240462b86aa037c501462786a60072303c3a3126d18161d689388acf09ec2b344c986aa02c426483708c0303ac1aa86008c07080451f46018c02274c50140c78026031a300c33901d60db22ffc51114da2882221c5fd05d2110c4f345fd85da281417545fb81c203cc44c42e3849601dc17185d593660062171c2cb00ee0b8a2e9c8bd12ea088c47945d183ea0712119c23304760e022b3c4090816087228bc08b00d108d612b82350a2e0e0a295c96512de146e112837e8a1f223418a88928997092c03a81990996006226ac07500f6200225bc8f101ba22ea25ac115094b0254013437f86fe003223aca1b096a2822224c3a7131510e6465829f101d0e3607d844504690e2650d880305390dfe51081150a2209ec4b280c30016086410b83e300a62662117c0fb0c6d088e0568a3a834f095c1bd823b05cd056611886a682af230406e88f682a70974063c2cf0911026e16483591451007e16582c91105001e003801f01a205540ab824b02a6026c13a815906562764256821f06f2031c1754159813609d40a98257003e092c256837904ea276410f83f90656) (ReplayFast.packedGroup 6 0x111408a8969047625dc282850306bd0abe07c81c900660f0c0ab42358aa224fa0e4c0f903920abc3f541c98f5203e412582350fae01ec0e48329060e006424f849b09ca13cc1048207066a0a6c0d384250f7a078e0af81b303c602aa183c0f30119072612587a901f20ee43fd83c10ffa0ca412f839f046a1f5c03d82570392006424f849b09321394279850b040e0a2c292829b0fee0b44173842508820dd41bc823d0fae1ea43de816902be06cc0f1846f01520c1c2c8423584ae03ec22289690fee09740e2839f07821ff4292850b09e2075e1048207066a0a6c11a41c583ea03ec22281c5071a0ff428040f9803a1fe4423803312fa075c4c3838901f216220ebc01d006625f40eb801d006625f419587410b110bae03d8942858320c40408842855f0f0c2a8406380c6001406642ad815a132a115c24b03d302042ea842b13a9016e07d805a83af089c52c833105260efc0a0813d1326160c0878904839303843e2418781ba24120b5c7bd029f03743e2413391fa0374466411990c6037442d4115888a095c1c140b5822602d205fc227063502d608b8180803b02fc00e821f016a288423884b5004e02440a6800d0a32102c1e983e1080a0b041618329054902d600e821f055a02fc1b0811102320454519837f067e0d3c09982cd099212b422f8513025204e409e813f0b3216e42d88581030e072405a4133817e007410f837f022204cc0fe800d066625b4061813d074a0094517814d8d9a088435f413386c202fc00e821f067e046415684c9095a0f1c4ca81e90b6604d400640b1867218ac53580b0803b02fc0b5802708e225940a7822b03fa00740a680c1018604cc0eb845711a900760a780bf02d6009c045808308e22594125839f02660bac104801d09de08b41aa899f10ca281c40e422b829e02fc0b580270116020c238896514660ab412584c9074208244c8889309de0b3c4cf8a07109d053e05f816b004e024423884b512ca0d8406880f701ca1984115814f028e07f41e3422b8ce214620b5c0bf020e259415682af03fa08ac1f8816b07ca133a0b5c16b06a5133e1f880bf12ca04cc2c788f887cb02fc1f88965020e092c141813307c908ae15680bf12ca041c15781fd04960e7c1e283f102660bac104801d09e608ac1aa850d11f20dc414542af8496132410484f7091a0abc26784ad81ee14e2226c3d307ba101c2264467946600a451781ad01161914098862e872f1b343688a2e86a70ab412582eb041213dc2468397055f236c315890c83af1a3c346852682d702fc13a8353055a092c1008467095a023415184d7055e13bc47d816b03ae23c20b5c16b0a22022c43086811201133e46b82af1211119e1cf83c5099200720f4c3a30ae904ce1a982ad04960e840fe82a3041204cc00e84f7073e131c24688f703d202321d0c353099204cc2ba801c86df026c0408a5a86d707f419985ae855f135c2678222855b0abc1b5821f14de02fc157827506d6087c4ec824b08e2041c15688d5120e26241aa84270c410ab6100824b017e0abc259827506d6087c5198471020e0e842768091096a0dfc4ec800f06de119c21386db05590dae15780bf08e2041c25989651466092c10083a106d60f96175820909ee123446a862b120d0e8600780f701ca175c44d885106a60e841f2446787420d4c36086e30cb20d7c167864f0a5910064a28877026220ba1b7c3a106a60dbc1a585230a060d7c422806f11150f96134865d06bd0dae1518400855f118c05f836106d60fc41f2821f1466259425a83c70a920cfc157845f0b6617dc4bf86cd001a114406080c3026a1b243a843e587e20dac05f8965055e10044bf436b88c602fc1b083ad06d6088451989650a3614ac25a83c712d60cfc1f2855486d70eb423180bf06c2092c1f88a3312ca146c25a83c709d2117c19f82a3041217dc27b84f3061a14341b584670515175e07b80e5114106b6335866d145d053e06881ad029d163e22b88c48a4b0c5414544c98672235a178c24b053a200c14b40f983ea295a05fc0f9043e02fc1988293001a051405542eb8672235205fc385017e260429280bf055e0fc412582eb05e224fc21480bd09910bc605f88c085d7149405e80bf055e0fc412581f511820bac17884f7098e1324058842701560ca447942eb85360fc405f8525118202f4157824b05d6132626488f68a4b108c07c42eb884a109c1758972817f00cc1b0833f01f208841f8821f070a163c29287e50ffa09dc3fb800d0f520c5405f87f3065216b62f781410b59012e27a84a90095169601987fa8aeb0e844c0455588a2117c2fb45518662276a2a4c3a112fd145e194874084e70cac12982ec81f30e1407c824b07e200cc151820909f2128400c851703ea15ac2a884010a920efc13984ad09ba0e242a0c07b1281137626e88408a2f0fc401982a3011a092c10484f7091a131c28b85550a8115ae49f807b1075155640c88f707120efc13984ad11f515464a6807b10951526424807b129515064838401121106b60fa81ac8a730394451451786aa07a41cf801c85470ce404640f986c20e14125858f041213dc18684c7091a145c07c81f5054614e41cf83610b1e1502294c7ad00de1e9a07cc51704960d842c7820909ee0c341c280f90a921ff41cf824b041213e425080190a521fac3eb82730102)) (q (ReplayFast.packedGroup 6 0x244060831b051d021e42683891319016e160807d05d5010e0078359015a07ac4fe82cf128d002e005815700162594030805b03ea145c02680431092027c06e8086813f092c1c14087849623fc11a8864808725940928a33096a016c0fa80430a2e002c28d80610496021c103838701ba10e2043c4ef0496003c25b838701ba0d644658a4111a1016e0058025860e227407088b28017018400580250a2e0d5a012c00b107624fc030824b12ca0e2403d8019093e1234012808b00b6009c05481070652174a012c965049624fc03d897f1466146c2748201110a23dc01d84cb0c6e02b445f400b92ca002c01285171092206407d81f506b228cc0078201011a2104422813b091a12aa012c0250116028402dc08b004e00a425a813f026e056420e81e2804b002c4b2884912ca28cc005851b09d2092c0078201004a0ddc00c84970942202402d83591031016e28380c7059620fa012c0610496080451989650a3613a400584b5070a0094103829b04120cd422f832900b6027c055405b85b6203c0d68818804b13e401284a106b2006426a8814804b003c27784f90912128400c880900ea0b3c416400b92ca28cc09284b500c20e2400581f50a2e010c4c48025009b022c050402580c20e244b28a330a3613a4224838700c2146c51983590049010e1e0805a801701841c489650086002c1fc89888017010c0308389049625941c2804d0032126c2798209066a2624194800b0052009c054813f010d002e030838912ca092c0268019093613cc10489890652081c14d83350932142c519851b09d2020c05c839f013e0a2c005850f058e271a05cc0910652095c28d8a33034e02ac19481f907e60ba415f82d30565013603d806f10f1010e03089650086013404589c907f20e1a026c04314660184125886100de006424d84f30412081c19a829b009a271c0418029004e021c04f80a0810f0dd450a404d859e2402021c06107122594519851b09d2092c1ac80430116009c08383f91392112405c850b0a5a0a2c1c8830f015207e409b8161027e16342a9857b009a061417c81cd010d02e624c84d10032088c03d88b080870d644b28a330a3613a4030824b0402010c1cf838d0412081c19a829b013e009605c80aa8017095c1738379024a002c012823c8017002c0a3413b8496080411181070276051a05cc389049608041878329051614240c189830172222204fc3c10a3628cc0fc813f028600ac01382910122027c1f989f3057e0acc1ec853680870d640308389096a28cc125820112ca010c01480271392117c1c68209035a0cd41cb8a15065204dc054404386b201841c484b51466092c100896500860df422f81ad13860e5e42b8131119106b61ac824b040202b420084cb11162244444818788a20e9c18a8151865217ca021c061071212d4519824b040225940fc81fd013e058422f838d0412081c19a8151008600ac0888467035a04c43234043853608c411c89f306f61124458807b00850546519824b0402061c200807b02be05421c6c4f90942006403d84008707233c11a885c86ef133403a8081100d0dd609b80a086d71a2406e867280b710f402d827f08c211fc15d847a869f0c9c21d847e847b095c11e837505d9078e11b802500d90496092838302ae0d3c25a8061001a03041bb80c312ca078c1b58329070e03740464387920e2064484862511f50e0e092800d06ee1d541a7c68501ba19ba0c3c091030d04ee013808b146625941c1813b0ea9061e5198965011600941c1854702771a1c37186590dda0d3c3204125896a28cc030801d12ca003406180c1030e003409a813b0b2e0dfc4b289970b4e04f42d484b5146604942c5833308be16ac1c3846d132904961bf8965001a265c09a85a7027a16a406080c3096a0e5c4bf897d0da21b341c3815906d604942d5418784960804013808b030e0e0e34286570c7e1bac1a786e0830f02440c3818102c60ca42a643778d0e0374338435390360374408434f86b204c219cc019134a088a197c43507d90c6e1ee84b0851f08dc11889f313a20bb2030c061039312d410f837f029a003406180c103920ca40f180270c061d520f1c13b0152180c2d741c9801a030406184b5030e009c09d80a0830f149c0b1869a819b264c4c7898701362412030c21f1466007412584ed04ea0a3c259808313b201844c78847111e261c16489c680c3061c469405d80ba0184002822d019905ae40883891199045640d838911f903e608a80f902d60c6c01981c90712078a0e4c03303910c6e07c816b006615440ab430781ba03cc47541e38aa225ca0e4c551107505ae08a816b065d03e608a80f907860ee41e081c903c600cc1ab41e3822a03e41e183b90782078c0e442af8bf624fa11aca1b09ea26c423a865f01061d7a0f1c03302ad07263d487f30fd61fec31287fc822b03e40e48115046a00cc12581c503c60cd410484f9094200642a8856a83c715440e28033049620ec49f856b0032127c24d832909ca13cc103829b034e10940f1808c846b03e40e48033022a07141838234822b072401980f904ae092c1cf83c307720f044bf898104da0abc08a833506ee082427b853312d225dc47b8451021e0d641c841158066095c12588f7021e0d6408a856b127e00640f5849b110a13cc19482d713f2081a08ac25701f6) (ReplayFast.packedGroup 6 0x994283413786822852090c42301f1039618d833113b6025e072809702c2185a072c09702420f0c07281370c36037c3074137812e04841e180e501ee0daa072c121078619cc07280968243025c098867f0cd2037430a40e58c16039433040978242002c0bd8121012e0fac1f483db02f205bc09b83c3078a0f8c22d84eb02720cf437386f1052e16c42dc85b5071611ac2c2813f0b3104e609b812107861b9c09c817b0c52043c34241398242050c09c8137012e05e41f483c508b60f0c1f583db067a0a5c0b783db09d6170c2e485cb08d61bc20bdc0970dd5048604b831b02f2088c0bd812108e1084e1528212812f025c1df823904450a5e15186b6812f025c14b82fd026f1b3409b861685fb002c17e42978c120a5c01b8306812f05ec0b783b9076e04c43088615050206ac0148083057e025c32883258a8a18ea18dc1310d990c2e11389d6860f057435a42fd82ba1a4a14bc15d0c2503ae437806f1049036614b80eb01b21caa17dc09f0ee507460e8829684ab021414841eb84aa14fa0d6c0e103d5031e0058703035e1f8203cc079035a0ddc03e80c6835b01e40d642f9905e1d9c03e894085d729a43b942e9880a101c23c407985d20bac38380790e1d0bae038848e85d301ec1bb42df885a056a0cdc19b05a7244401b899c83371d5c48a80330f9505b60cd816c85830b24188807d048a088414f8a54840b092c10441cd848e08d20d8c0f90ecd058e26d878709120c34277836905be08120adc93d003a1d9a095c0ad033207340d8812b02b6138a04cc41f08b1024e14089ae80ab003406180c100aa026404981630a9a146202ac00d061602a40f780550a3100862e680210afd0afe045802884cf074c0ff40b9941202e417e4135826a099a0e5c1cb08310a5e47389c48523091c33d40cd849603320fcc25703f10a3e123867684fb090431c4275840610ba01ec2c90079096e06988dc829309140a44259848e0a5a128c26905f5092600a89fc805f09a4017423d868a0a9c22a830904fa27ea11cc0b708e108a611c837a841711cc16141d181e21a420bac07d136a0a7208fc1d103ba02a205bc22706620034149822902ea065416282c3053209c44ec80b714660acc10c82a507ae0b6205bc331044e0034149813d016e082c08f40cd819a0062114c227001a0cc41038292844718a435180310c2d082e0e881dd0b29081e09e81ec83f310ec51541e384fe0dea0e6c199019613840d841c981a60ec20d7c00b01f106b63b2870900e61c6a0c1c327087d018e25f84d900c504de01986288263185c01986290306185c01b823f0402002c51981370d3e19340d681610d5219e41ac81310c6906b60058617006e04dc5198183047e0a04014808302c218120d3c27b0431060e0c18693006e184a0c1c00b0c2600cc311416b86b6095c528415d8016010209bc15d026d05860b0866501ba19e20b0c0e901ae19820adc4c5015d056612b8a3882af092c07080190996125c002899f0649054e070836e8293093c12589528233092408c414781b6280a043c24b010d0186056801500c1012e0258206819b033424d413b864e10ec12b81a706ba0dea08ac03b148d018601d8199090e134c030400b822a002c35c413381ba0ce2021c2cf0a8a281c1148042822b04544b2800b12c504560998114826f022c014823700d904ce00586b6822b12d408a84ed0122146452c412581ba151208cc25104861db208ac00b0a361dcc45c8a11106a25441018a330016257c477835901ba04c443e806707f224f41b7895c8223020c2a240b9897e1482059c773106a257443e825114a502c61f3844680cf07d40264061815a02ca02dc3cb1181002e046805b0016259403087a3017211c408380b100cd02e600589650f12044410f837f017104464b2800b14661e6c02d87a30492080426b84ef00ce009c04587290026054c1aa875280cf18043a9406180b6002c0308249048e04440d7406180c2019c23881070231019e0e480619466016c0058201022a11c4259810700ce01841348013059e13fc3ce41159466002c08a878509ae13cc28683a30c6603d406f87430e9a145c31c874a82330454058c21f0016003405e874f01be02c208ac05b00161e72088c3030f21019e3cc86490e99018639386490e31016e02d8a330016259403380290116146c1c2879f09d20182033c00b12ca019c3cf40619422027c030878480cf019c508811080cf08dc0458066822309ec005809f04b204543c2406180c2044208ac00b070a0184519838500160446392879700260804167811109120d643a741118a1214943d040cd89e6082a05cc78904421dfa04fc78504421df2043c23f048e1e02030c3a70f41010e4f28a028017010c00580b900c2027a005c0b9001612cc238810700c200744b28043022a021c0b582230496123424f825b0031031e03788748173002c02dc2750dd1010e181800b80160184021805b013f0074125858906a604cc0fa804d046a046202dc01d0086002c4b28a330496027c00c805b03ea013412d409f8402033424b40438016145c2c4800b003a25944c983290156145c1fc800b02060ca44b28a330a3613a425a801d049608040fc81fd078e027c083811101721a2c33a80430cb502e605180910a4e0c6c1ed86b1088e056a04fc1fd03f212d401580270292)))) (q (q (q (ReplayFast.packedGroup 6 0x46c30c8725145e11d40f989c30f1d035601b8772819700e44728025050200a40418a33030200e4065882710e2035406e875c81ab08fc3ae85451261032e3ab881f10ce24641228124811301c4065402d804a0a040158107030200e4016893f01121e1449f82a90605022648a875b11c221ac12581ac805b00e401282810052020c0168181068603f4140802b020e022401b871302261cbc38b872b00e2066406a855e822700dc3b380370e9e044c0388724822700dc06587248113243c3ae8245104e044c0b88089093e08b4246814711c9044e44a81ad10a5022612280f3138e21c201cc965004b009417e80c70fd5009617e80e507720d6c012822f01f607d41478501018600e404483d307be04dc1cc40898226022201cc039022a05ec037883a8073002401c811580661c4c3b9872504821e3a01cc20310761e1404688f714220454442402585fa0994012803900661d9c012803900661c4c03f806b0f1d00e649f883b00f61e12012c025006600e43b3406b84ae01aa01cc025025200e2129c3290ae500e60198713041a00240088203011a28443b9874f02be036c05689ad066a094c3c7829f0072286a129c2d702d6094c0b487970f420c541948568804b20ec49f8785011a23dc4ab8a11004a06bc0af80ad0032108c1c7849e84cb00240088203060e00cc184808d0e4a1d9c132874e861300cc389430780120044101893f1076023447b826511090c1612589f08607023441d88f70196221217ec2f305fa0bfe533870285fb00cc53242f38f0a1fac01889288483090411082348197034c065409384ae0b5c049412b853e057c095804884e720dc440854512e10996056819901b6099401d827285df08fc1108235047207dc18b893885c300c439a406b85ae01aa166c07f03ca10ac4ea84e7015d0b0e14f87a6856f093c4d542ad81e6092c260416984ae05a41ff844105dd0aa6037807510090a8e07480d711310a8648d80410f9d031e00580c704421f8214cc4dd00fa1502129c257076a094a14bca330e050836141820d05f50a5611f82410edd0606045853a8113045c04481808527002c3dd428f81f60c8213fc083005109ce245822d0e7909c600587f284cb01c401d8013015a066424384b91351094e1ad8a1c847710ec174813a836714d41af418b8f6e002c45240af81ce057c21581b28097036c1544039809613dc27784c709f6121405782110072062a11cc221051d04e614f82e08197057c065406380c604e2113c431086d04fe11d813e82f301cc0bc422380de006210ac0330f9d07fe435819911c107ae020876c83b301044ac41d183a21f3408487c083a3043408788e0839f254c01987dc8393035433e4139840604e20dbc2790429050e13c8142836b09e40db41a9874a0bca030c0db00c106961348636833f00540e4418f848e29520a9c24f02a505d6127817482af01d40ab417781c20ab20b9c405089904be134817681b3073c0c781b503fd013e02783ef01b104b60b989bc81eb00cc3f140e381c603d406d890a81c7236407188a28257001405740cb833202b4095812f025a02bc06584c2833b00dc4c0417d80e205f20c9c9b305c905f6123817882f71c7c38680730f0103de04680f701ea1d9a0b8c07b105505be16b815881630f64058410584ba149207fc201047e141a06cc491081d02fe13f8a4c816f11541de8309056e1202059c00b0eb901e624482cb10dd014e19880a30662089c149800d00a60b0c13281d880a7020c198822705260a5400680b700a6088c1ec83d704e227640f58105016603fc05f82b3069a023c182839d0792104416283ff07ee11f40fb8593129201e40b785650352157205fc227001a014c11183d907ae041405f80d8820b0cc41138293012e003402a83bf056612ec3b440b38662089c04e800d0526025c11183d900a609c40f583d7052a02dc05f80b301b20acc1a68305073a0f24208843281b3014c19882270526025c0068769139a266205fc17d02e102ce11183d5016e0cc4113805307b209c40f5800d0526025c05f80ff01b227641eb80b30ed212ec1ca899905fe0eec0ca8193089606740d2825302f62532059c33100a6088c1ec827103d6089c0068293016e0a5406c89d907ae020c159834d011e0c141ce83c9020a02ca05fc0bf033d03660e880d8820b089c198805304460f6413881eb13b20f5c149800d07760b3420884bb058a1da41fd83f70566023c182847d054607dc03c81050b261582111c331044e0a4c11c822304cb11dc0554223844e0cc4029822284a7161c09685a08473014c1988227001a1054111c2c5053209c44ec82a483b30af41fa82c2817f073c0ec8594813b102c2a6406f813a02fc0378884842b08941a38218817f02fc037807b0416002c01985170f55082e037803710e102fe03e809d00de220401b886d001600cc3d7409d80de01f404e80bf00f1074e296835e817f08e419880ab0f5e07d4018886c813b094c1958227145a0c0c05f830b001a02ac149823703a609cc04e820a838317f422182a1065d068e2058409042906760e081a3121d05ee0bd859f08ca16720bdc46b08d216fa06fc35501be0db20bcc03b05960a7c50d84ef09ea267c25489b114c505be2ad819d0abd058e100824102c5015618f805482870d2410c413f866a287a09cc01506b2) (ReplayFast.packedGroup 6 0x17a42f6818d009d00b61d38451006e0c542f9823f005a09a43bc82c904021ccc0cf8746805b09a413d802d005e00ac1a2828b020e087c1c98511042e14bc04182a70a3a0c020a8c18702d5034e06a809b82d600842318025031603e4046815102d60084012875d047e08041d383150176034c0828509125e026c47240d38442247c0698821059204e205dc225017505460b583a7062a11440108463004a06440c08150832305ac1d384510042118c012800b122e06043ab857900fa207a017c02f068a00b20c5c1870303117c0ef84a482f7002c48d416b82d6062a09cc07d053a26cc09c416b8132009401b879e81f3002c01040998042009400589368043008404c80f90fd2249c018878282d3173c32585c481f3026401080f908a209a40b483a902d605ec0e880db0f8105ee04c80f902d205ac1d4826908a20434018874901b70d6406d825a82d70b843dc416981f2026401088a70eb61f341348451004a23840b5818081f30264010802502de24aa025c359021e06cc02540998172026207ac5f30c96177a04cc0210eba0854010c0f50f0a03d4012802104ae118c04c8797062a06443cf40f581ea25dc07a87eb08c6008407a8025038a03e4046818b08a2095c04c824b127e03cc0bd883b05ae057c03d81690ad9062e012897e81f3255c07ac0250042095c231809901ea03e401987f681f30c5407c82870316169207ac0f500661f7a07ac46304ae026418a80f503230e9c0c5c45102a1026604c8459037a078a010c021031624fc231819083030d640878a2701b714d41c84021832a1e5c0ca878f031600841008025008606543cf82c9011a1c0c3b380db0e9d008601284630252010c0ca879f08a20e9c0c0876f0df60b240c58761085606d422f81e1037a077c01041b58ec2153c06d8744832b00cc3fb80330252062c0da87f3011a06543eb41b58066010c0c081cf0fa606ae07981e88317009407d81f5051e1404060818a83470d8c33340db84da02b41ac810f01b609220cac0f304550646049808d01e61e120c5c12703ba02820bac2cb02e906060c580330e6105c6018878482d705ac1794087920603843cd40438292021c021876c82df1e2401887ee82d70ecc1d3893682c308c4114415980661ff20a3c1d5083504e6123813882870c9c11d402d84f600b205bc31d016d04de18f82dc824b00dc49c411b92a60c4c4aa406580ca24fa08bc2f905321c4c03f878e8157028c13380aa8197032c49f40fd83521e12065c90f006a00dc37c40b9806a025e01b870281271e140da895680cb01943c0807f0e190196040807b106d010e1228294805b069c15a821c804701fc016400180ca0004011402980ee21ba012c043004a025c0b580930172002c140802901fa020c30a81ab02c2194419286c6808702e404b800b0502010c4538735117a06045198029049e215445f82a30106151440640438172025c0658043010e1e140748281030228cc08ac02901060112021c0970172032c3b680e90502060451980290056020c08380428197002c1408181146600a404180ca804b02e4012896681fb056416a8567023628c205cc08d022e09dc05c80370172025c08a8281048a002c0148083126223944388125104d02e608b8277022e045404b80b90ace04c4005828106b600ac3c78257044a06dc0a38219144603f416c845c81730a040148083044a150c15387970e4a1c4c12e83110171046e11281b7065200340c881950589045e08a8097001600940698117047e046c01b82810052020c519800b124221a42a28820823700943be411780161df401b8912822b060404b4113848e050a069c1150eb2034c3a3409786b6045c09b8277036e044c12b816f023605c4222814707b6025c1a0837a82e324fc0cd81710f0a092c076818e82e3229c3e6875b124e208c156886a823703940b84113822e08942a182b104f2068c09b811b02260bca0a1c2590a2a04e2089c0e5077203ec08985008237045c112854305560ac40db8277026e24fc08d819b010e1b340a181c103ae22f446388a7117e03b411541d784ee03cc0da41c184ee1cd43ad87810f161e0c166870c82370d6c1dc80e5023506d64b98981045625da0d4c0310fd5063e3f5817b92ee221404280448227044c28c4171844a150c15581b70562050c13c81a30652095c1ad83b9001a030c28c80b503de06d4054414784f20ca411281b70346070209bc147022e00cc09b8a64823709e41cc811a828f051c17f414384f2068c0a183b5066607c411381a8828f045c09bc27906b60ee41cc813102370894006854301860ac405a8519073607bc0f080a0822f00944b380250efa00cc3f2411581ba03a446f40cb8196229a089c11703de052a01cc0350e0500b614f818e804b009401c8281030228cc014802b0106041c0168113114e1cd440688b710aa22fc151824b0a89044e1408029010628cc0c080cb0f0a03a4021824b0089010e476887b12aa010c41940cb922a1d6c470886b124e208c1258124805b009408d8039005a0a0401480831466060400d81310226032c08a80370e2603543068717145e11d40f989c30e6d0456396818b1016214c455824504160bbc01d82cf0a8a017c45480d10972111427981d68227088410680371235032e012802d019600dc38980d502620a0401480830302)) (q (ReplayFast.packedGroup 6 0x9401180030e421d740988143066a0ccc12b843b06ca08fc1008205006613bc27c84a1005e24c443888270d02088c1a88014800700940988143066a0ccc12b843b06ca08fc10084e9006e027c02280030ef61c2c3b1871d007601c40d2874680071e5c1d58335047e1c943b38713059e00ec038808d0412039c0af84ef09e626b44cf84fb0a1a000c02f828b05ee083a022c7150ed61e6c39482cf00e20824277899f135206643a9402380461d7401189230e420094497890f008a0144412838901c2238a028c2010582054c409404590520b04499402f921e1f44439801f11d1008e01b8025013e008c1d5878f00571e5c13e850b09e21872011c7150ed61e6c3c983110592008a013c04f13020094013802b04ae0ccc0c181f705aa02941a7402b804e255c49f833304ae10ec1b28025005624ac3ad8927123a092c017402b927e1e14199825708760d9417482a901da011410f814d0276014419a80cd08460a6c17382c5046e08cc09a802a80a3092c0c740458876095c176813f0609009e1998043004e01140fb843d090611fc208806d122a1db44aa887b106601440548083138e035c476406d8086021c0368928810f027c3c0871f046a1c32036c043035200940548083012229341f382b3054a0af410f863d04e6035c4794045808624fc02289150eda255443d883301da27ac2a24045927e028c041806d008a24a2036c09f0f021c7c0bc870c808b24fc0768044804f0ccc0128027004307dc21e802108fe10442098a1702ce070a013c977127e0094013895b0eda253c4a9820302a623b2013c33305e6022c15f80a9004e07ec043892900ca24fc3c2823701da0c1419a8161142a06e4036408783da108a03bc2c30fcd00be01788e0809f013c03b891a80f3102410d4077809e01dc027892880ef0104034c2150eb9013e033804f01a9019e027895680bb007c476404f80ba013c020809680bb00d402740578ae615c417a8578809f010407e402d833e23b2014c50b04f90086240853d1431005e12781aa802b03441c04005802a25dc002802107f200543cb80150042005c01b8945048a002c43788e3003f01d40708199035a0064083849f092e009c246899f0106017200bc037000a111401281c5048a095c00a886f1266005c18782ed058e08cc51680d10d06209200bc3a701d6094a002c01500420014021801712e21e0c00f89450102002c49381e501da006424f84e5107202bc45f401f8f0625c4012897b0116019c47a892701ae0afc11b80691072065c14e89a5112d005e0108005002a009400b801f0f1a1e6c01486250e2100a604582210a221dea00fc021002a001400b80290016007a014c037011600b4288800b124208843128824803f00dc49640178ee200dc04a4005802a008400b895512e2220c00f878312e200144a2802512f6055c47a400592e2091c10088f5004a25ec3c180770052249c00980d706b2006424f8497091a267c244840d09d20014331836680531e0c012897b051e23d40838133117d005e00a8021004a005c014878d00521dc418b8723009e1c42014c037128a025402b802900f2002c496407982ae002c4374057930a223418b842b010e0b8a00bc015002e1e5a027c2390522198c3bd4017806e008400a80170053002c47140178132097c02780210086005400d8463004a0d6404a8201005203ec0fa828f00f2077c00b85bd01ba026a00bc35904be114c00b4029801e24b4455886f01ba098a00bc1a108de02b403780170052154c0c48056815b006c04d80ad01ba006424f8499091a142c064828b0ac6041c11080fb1442248203cc079002e166c014c0fb005224b203cc201001e026c06e859b003203ec24b80791259026e14988aa812b002c48c402d804a00b2027c015004200941d3802d801624ca00ac16b08a202541d48269005a0054027809b0e92042406d87348137092c04d4015802a05ac04a83a9025200b4228802108c6009406281db0af212f449f81e501ea178c06c85db01a6156401f870c81a724fc03d8816809f034c100816b012a00b407c871f0e92004c167804e81eb04a4084816903be178c09680f481f300842318025030200b40b5809501a6080407c83a908a215e4037881681f3003c1d4826908a2042402780db059e2152069c02d02d602541d4826908a2026e45b88ed0212036a00ac09b012a00b40b580430f021db416482010e920054027409b82d6025401680210292034c04d40f58252042432a85ce81a708041d4845108c60094069808b01ea03e450b8459084201a207cc8f30af201f440b40f5801e0ea413484510212013c06d82c91179034e100800f00a2013c47983a908a2118c012885f00ee06042bc404f875209a41ac8109009d026e0a4802d12a6046c016802102d6025416488ed0136253c1d48359021209d40e9409b84f60ea4228835904a1025607c802d1251018e0a988e080a3007c1678880809f13f41af402f81c20d6443581ff059e01d4031402d82d611440108463004a0c541d3809b005a013c22f8a1708b2077c0bf81c7012a0f9c20b851f05660ca4017404f82a200b60108463004a0604016402f88c603d42ee85c70afa17ac0f281e702aa0424085840300a205b2016c0d3013605ac1d384510042156401683a7062a11442f982210bce0aec15c82b50bf2) (ReplayFast.packedGroup 6 0x1c5a004c28300121dcc04f82610f2e1e3c188803b0e2500260038283004a00243cf4023878204ec0fe89c9017e0d3a004c08d05061dcc0038003013e080400d85170efa00243cb81b10e9e008c02582d703f200d2013c2770506000c18f87410efa009c3b9823f000e04c4141800300aa087c130802500521e4c38a876b007605e418b8729007e1e92014c713047e04c4141800300aa087c3c78767008a05e43d0803f0e49009e3be8007050600943cf8009000e095c3b982010052008a003c0270506057401e800700661fe201ec0070f3900ee11f861e804f2584003c007004e0a0c00e8002804f0a0c01887e10066001a010c9f5089d001e1418003007600843b98a69000e1e5c0728027043e003430c878f05920c44389811300e6045c39281f504dd009e01087730506057453480070f2e009c121803d09ae13dc279830d0a1a037c13e874a807b1cdc37a82c90022058c1aa872a800f00f4003803b870a00ea01ec283000600f43b98a69067e0ca428b8041043e0a1400680f70b5901061218041020a142c278820880830e143d0403d80421e5a016c129000500861418003063e1d0401e8773004201040ad82df063e03940818a69067e00b422585b70be20c5c071404180421e3a01ec77301ca015410f803c807f023c4e4402184ee008201ec08d0f3e03dc319402185b628cc01f839f07460eb414482870f3e00f43b786ff0ef21cdc3ca84d70646008201ec31905a20a0c00182eb067e00ec01e85e480430084277403f811a0a0c12182eb0ee60bec26b84f7061a037c3a7403d83fa02da01dc3ad0f4100e6101803300121e8421d832d06ca008a01ac1590f4100c600580028027087c02a400183320b3c12e801306b2043c07f84a3097e0002016c3bd03fa18b40b9814b082604dc05a402b823e049a014c319011e0474053896880470234389874f0e4a01843b3401f881601e2007c39f050600143d040078506013a001c0071236003c00182fd0056013a001c0070eba00b411f8029000e0bf45198931000e243c00180230666013c21d825706ca209c17e803110a6007c44a403186ca03cc1768871046e09fc2a24029800e243c0018007005a1c8417e8a33073e023449780f3047e020400c8931093200a2016c007125100061678085000100ae01280ba800f003c0038773000e00dc4ab4007800e000c011832d005600b4020825708760d943b3808d0e261d3c0448724805b00e43c2402b800e000c011832d005a010421d80370546095c015402d806e06a2015c24b06ca28cc17682370229003e0188002800f001c01a8772800f001c00780370f1d003e0168041004a003c01a809f000600b45198007073e00aa01ac037000d00c652f8022805b02e4003c003000e118c011c3cf004a0f32003c04300ce0094003895305a6003c012895b129e080c5198955059213a401688b6800f019c01280fd001e001c3c2400f9466000c1128a210b46069c006820705b20aac15883cd08260f5c1998212800f019c012800701fa0d8402182a3146625fc4b9800f00b60e24406400f801e08044bb89670d9e20ec03e829f05e20e2414e833b066e108c24f84970936127425080bd098e04bc25389b1007a04ac1e882b68007008c0018005006a28cc0188068806b24a4018c023004a000c0028a33007e033c01883b3006e00d4065803b0e0a079437981230dee04240cc80468063008c01f8003000a033c5198025127e066c0b7803b00621eb437e8075049603b400c849f091a07243e040318006008c002803f019e00ec0128a3302de0ea449f81e50062043438f89df0246011e2e084950b8901161108624807f00fc01a80370006008c14b8004807f1e140118003000a28cc01280310f721fbc3f380e90f4e0a7424f848d04b61f02013c26104ba1c02011c03f0eba008c013403f808a00fc3b94045806e009a01fc02702ba02e2013c92902e2009c0ec87ec804f05c4022811901e2009c3f58329008228cc524883310f625540888a2c804f05c4022803f01e2000c1d781190006009c02380411466046c4a9883310f6109c0ba40478fb61f9c3d387ad0a5201dc21382cb03260a72013c0030fd601044a98833004e0132022c1eb0df900fe001893f085203bc1d78045007e000c2318100808b000c49f842901de07941d7811902e2118c0228047055201243ed805d10f501260ae824d0695011e19482d70a62292401d893f0fd21e9c03d85770ade02c40a382b300ad0116001893f008a28cc3f5404588c6024a01fc329044a000c23180ab139a0032013c427004d00ee18f89e2804f009c0df81650aa6158c01f858c804f155c2dd8577007e06ec2ec402189f6084411e826a8007009c3ae80031466008401980270f9d00be165803b14120a3417280470092072c0c284df095e0162013c003004228cc05c402380660a82010c9290f0a000c51981a88007000c3d08003033a24e2001c003009e008c3ae8021004a02ec01c4023809e000c0118021004a02ec10a4023809e000c01b802186660094011891500420094495892704d21d6c1258201066624fc013825708760d9441182a910d60b3c01d849311c1009e49f875b040224ac031892480471e1401280bb0351000e0018027024a1e82001c04f004e297c00140158f1e1c9423a87128007000c48d80d50007))) (q (q (ReplayFast.packedGroup 4 0x10e000882b00790006000806480830004157403f800225fa01ec001127d00ee000883a807300044be40378002230a01ac00112e500ce000895680630004442402d80022152015c00112ed00a60008980804f00043684023800223da00ac001117d004600088c6801f000445e400980021e12003c7eb000300041418007004a002401887fa8013002401b82830062003c00087cf011a000400480c70fca09dc3fb801104e20b2418887a9029e04e2008c08d0002002400385170fae01ac3e281770f61003e000817b0fc10026141802d01661c0c000c03300020024003828300060e140074009800e0a0c01280090f3e0a0c001877304ee027c1d387a11392020c047801480130a0c0038277004a033c3cf800704ae0e9c01c877c8003009c1308011000200241008797004600a43c787a10e9e11441ac810f034500a61418007004a1e7a011c283070a000a004c28300060024112800d0182030c000800704c2004400d80250e621dbc3ba877106221d141ac810f00461ddc00284510096050409e81a30ec2152c22c81bd0ba20f540b340238506000c003802507820ccc01585c68003001c14180250f3e0024003828300061dcc1128517003e01ac000879700461e843a7804b0ecd008e1418003000e04c4012802280031ce4395872f0002) (ReplayFast.packedGroup 3 0x514008803d000a004c0be400d80a6003c01680e5039a087c02a801506e20952000c00103ea028402980e5004e27d401f800c800300840298001007a03941258017044a09dc006801f017a27d44e480410032127c24d84c7094e00a402280348053003c00a822b0021005e0108053007a06bc02980e5043e0dcc006805513ea016c4e48029006a005c0154021804200fe10f81ae8043014c28b803d06520394125800d00aa0274010803f01e600ac2608030807f00540168041098100860728020804b0094029803e8073014c001402580722684012403980a600cc01c8003003a014c004402f80e600ba022c07f0255)) (q (ReplayFast.packedGroup 2 0x14c01d8053006600e400d812100020084029801d000a003406e8022801b014c0128021017a00740008005001a0684037824b0032127c2468a27006a01bc1258019093a26c424d84a7092e267c14f802f00610036125803d008603cc24f849b006a131c2538044800b014c072802d006e003c00681fd03ea) (ReplayFast.packedGroup 0 0x530006002c00380530012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15991 : (runProg 6 (evenMask 217) (s15991,get4 s15991 0) p15991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h66 h68 h78 h80 h85 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15991 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7175 u74 74) u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 (R u27 Z3003 27) 57),Z5922⟩,⟨⟨Z691,Z7371,Z691,Z691⟩,(R u101 Z2000 101),Z3315,(R Z6425 u85 85)⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R (R Z7623 u52 52) u85 85) u116 116),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,Z2407,Z3665,(R Z6896 u70 70)⟩,⟨⟨(R u91 Z1393 91),(R (R Z7814 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2803,Z5321,(R Z7010 u70 70)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z7229 u74 74),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1819,(R u121 Z3143 121),Z6122⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R Z7499 u82 82) u85 85),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,(R u108 Z2144 108),Z3380,(R (R Z6477 u52 52) u116 116)⟩,⟨⟨(R Z1196 u85 85),Z7655,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u80 Z2470 80),Z3757,(R Z6926 u70 70)⟩,⟨Z1500,Z2861,Z5463,(R (R (R Z7033 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨Z472,(R (R (R Z7279 u52 52) u74 74) u116 116),Z472,Z472⟩,(R u37 Z1907 37),Z3201,(R (R (R Z6220 u52 52) u74 74) u116 116)⟩,⟨⟨(R u68 Z1021 68),(R (R (R Z7542 u52 52) u82 82) u116 116),(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u108 (R Z2273 u76 76) 108),Z3460,(R (R Z6588 u52 52) u116 116)⟩,⟨⟨Z1240,(R (R Z7719 u52 52) u116 116),Z1240,Z1240⟩,(R (R (R Z2591 u82 82) u98 98) u116 116),Z3864,(R (R Z6959 u70 70) u85 85)⟩,⟨Z1548,Z2900,Z5528,(R Z7099 u85 85)⟩⟩,⟨⟨⟨Z642,(R (R (R Z7328 u52 52) u85 85) u116 116),Z642,Z642⟩,(R u37 Z1962 37),Z3263,(R (R Z6350 u82 82) u85 85)⟩,⟨⟨Z1103,(R Z7570 u85 85),Z1103,Z1103⟩,Z2351,Z3598,(R (R Z6674 u52 52) u116 116)⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R (R (R Z7763 u52 52) u98 98) u116 116),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,Z2753,(R Z5096 u78 78),(R (R Z6982 u70 70) u98 98)⟩,⟨(R u91 Z1598 91),(R u121 Z2937 121),Z5739,(R (R (R Z7133 u52 52) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R (R Z7184 u52 52) u74 74) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1735 u2 2),(R u121 (R u91 Z3040 91) 121),(R Z6030 u70 70)⟩,⟨⟨(R u80 Z751 80),(R (R Z7384 u52 52) u116 116),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u8 Z2031 8),Z3323,(R Z6438 u85 85)⟩,⟨⟨Z1152,(R (R (R Z7629 u52 52) u85 85) u116 116),Z1152,Z1152⟩,Z2429,Z3689,(R (R Z6906 u70 70) u74 74)⟩,⟨⟨(R u27 Z1400 27),(R (R Z7838 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2815,Z5431,(R Z7014 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R Z7236 u74 74),(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,(R u37 Z1876 37),Z3173,(R (R Z6154 u52 52) u116 116)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z7506 u82 82),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,Z2181,Z3417,Z6486⟩,⟨⟨Z1201,(R (R Z7663 u52 52) u116 116),Z1201,Z1201⟩,(R u108 (R u80 Z2474 80) 108),Z3817,(R Z6930 u70 70)⟩,⟨Z1507,Z2868,Z5469,(R (R (R Z7049 u52 52) u74 74) u116 116)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R (R (R Z7288 u52 52) u74 74) u116 116),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u37 Z1911 37),Z3207,(R Z6241 u85 85)⟩,⟨⟨Z1065,(R Z7552 u82 82),Z1065,Z1065⟩,(R u37 Z2278 37),Z3496,Z6612⟩,⟨⟨(R Z1250 u72 72),(R (R Z7727 u52 52) u116 116),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2639,Z3881,(R (R Z6963 u70 70) u85 85)⟩,⟨(R u27 Z1560 27),(R Z2907 u116 116),Z5574,(R Z7106 u85 85)⟩⟩,⟨⟨⟨(R (R Z668 u69 69) u78 78),Z7334,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R u37 Z1972 37),Z3268,(R Z6370 u82 82)⟩,⟨⟨Z1107,(R Z7576 u85 85),Z1107,Z1107⟩,(R Z2377 u78 78),Z3613,(R (R Z6693 u52 52) u116 116)⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z7774,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,Z2774,(R Z5120 u78 78),(R Z6989 u70 70)⟩,⟨(R Z1627 u16 16),(R u121 Z2941 121),Z5813,Z7147⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7212 u74 74) u82 82),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1788,(R u108 Z3090 108),(R Z6054 u70 70)⟩,⟨⟨(R u80 Z755 80),(R (R Z7394 u52 52) u116 116),(R u80 Z755 80),(R u80 Z755 80)⟩,(R Z2061 u72 72),Z3337,Z6449⟩,⟨⟨Z1180,Z7640,Z1180,Z1180⟩,Z2437,Z3706,(R (R Z6912 u70 70) u74 74)⟩,⟨⟨(R u91 Z1422 91),Z7848,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2830,Z5442,(R Z7024 u70 70)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z7245 u74 74),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u101 Z1889 101),Z3186,(R (R Z6181 u74 74) u85 85)⟩,⟨⟨(R Z906 u2 2),(R Z7516 u82 82),(R Z906 u2 2),(R Z906 u2 2)⟩,(R u108 Z2205 108),Z3436,Z6522⟩,⟨⟨(R u8 Z1220 8),(R (R Z7678 u52 52) u116 116),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u108 (R u80 Z2479 80) 108),Z3823,(R (R (R Z6949 u70 70) u82 82) u98 98)⟩,⟨Z1521,Z2875,Z5494,(R (R Z7064 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u27 Z531 27),(R (R Z7307 u82 82) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u37 Z1915 37),Z3219,Z6262⟩,⟨⟨Z1095,(R (R (R Z7557 u52 52) u82 82) u116 116),Z1095,Z1095⟩,(R u101 Z2304 101),Z3519,(R (R Z6616 u52 52) u116 116)⟩,⟨⟨Z1254,(R (R (R Z7737 u52 52) u98 98) u116 116),Z1254,Z1254⟩,Z2700,(R (R Z4917 u76 76) u78 78),(R (R Z6968 u70 70) u85 85)⟩,⟨(R u91 Z1584 91),(R u57 Z2929 57),Z5593,Z7116⟩⟩,⟨⟨⟨Z677,(R (R Z7339 u52 52) u116 116),Z677,Z677⟩,(R u101 Z1986 101),Z3293,(R (R (R Z6388 u52 52) u82 82) u116 116)⟩,⟨⟨Z1111,(R (R (R Z7601 u52 52) u85 85) u116 116),Z1111,Z1111⟩,(R Z2381 u78 78),Z3633,(R (R Z6698 u52 52) u116 116)⟩,⟨⟨(R u91 Z1379 91),Z7803,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2778,(R Z5168 u78 78),(R (R Z6996 u70 70) u98 98)⟩,⟨(R u80 Z1642 80),(R u57 Z2950 57),Z5841,Z7151⟩⟩⟩,⟨⟨⟨⟨(R Z272 u2 2),(R (R (R (R Z7223 u52 52) u74 74) u85 85) u116 116),(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1814 u67 67) u97 97),(R u57 Z3112 57),(R (R (R Z6088 u52 52) u70 70) u116 116)⟩,⟨⟨(R u80 Z760 80),(R (R Z7493 u82 82) u85 85),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u121 Z2093 121),Z3373,Z6462⟩,⟨⟨Z1184,(R Z7647 u98 98),Z1184,Z1184⟩,(R u80 Z2465 80),Z3750,(R (R Z6919 u70 70) u85 85)⟩,⟨Z1455,Z2853,Z5458,(R Z7028 u70 70)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z7267 u74 74),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u101 Z1896 101),Z3197,(R Z6201 u74 74)⟩,⟨⟨(R u91 Z971 91),(R (R (R (R Z7527 u52 52) u82 82) u98 98) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2260 108),Z3445,(R (R (R Z6556 u52 52) u98 98) u116 116)⟩,⟨⟨Z1231,(R (R Z7684 u52 52) u116 116),Z1231,Z1231⟩,Z2560,Z3833,(R (R Z6954 u70 70) u82 82)⟩,⟨Z1535,Z2889,Z5498,(R Z7087 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z7316 u52 52) u82 82) u116 116),(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,Z1958,Z3258,(R (R Z6280 u52 52) u116 116)⟩,⟨⟨Z1099,(R Z7565 u82 82),Z1099,Z1099⟩,(R u101 Z2317 101),Z3525,(R (R Z6657 u52 52) u116 116)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z7745 u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u37 Z2716 37),(R Z5053 u76 76),(R Z6973 u70 70)⟩,⟨(R u91 Z1591 91),(R u121 Z2933 121),Z5648,Z7126⟩⟩,⟨⟨⟨Z681,Z7351,Z681,Z681⟩,(R u101 Z1996 101),Z3311,(R Z6402 u85 85)⟩,⟨⟨Z1115,(R Z7610 u85 85),Z1115,Z1115⟩,Z2392,Z3641,(R Z6890 u70 70)⟩,⟨⟨(R u91 Z1383 91),Z7809,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2794,(R Z5189 u78 78),(R Z7003 u70 70)⟩,⟨(R u80 Z1649 80),(R u121 Z2979 121),Z5870,(R (R Z7167 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z7177 u74 74),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 (R u27 Z3015 27) 57),Z5934⟩,⟨⟨Z724,Z7372,Z724,Z724⟩,Z2011,Z3316,(R (R (R Z6433 u52 52) u85 85) u116 116)⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R Z7625 u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,Z2418,Z3666,(R (R (R Z6897 u52 52) u70 70) u116 116)⟩,⟨⟨Z1394,(R (R Z7833 u52 52) u116 116),Z1394,Z1394⟩,Z2804,Z5421,(R Z7011 u70 70)⟩⟩,⟨⟨⟨Z326,(R Z7230 u74 74),Z326,Z326⟩,(R u68 Z1851 68),(R u121 Z3144 121),(R Z6130 u98 98)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z7500 u82 82) u85 85),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,(R u108 Z2155 108),Z3390,(R (R Z6478 u52 52) u116 116)⟩,⟨⟨(R Z1197 u85 85),(R (R Z7656 u52 52) u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u80 Z2471 80),Z3810,(R Z6927 u70 70)⟩,⟨Z1501,Z2862,Z5466,(R Z7034 u70 70)⟩⟩,⟨⟨⟨Z475,(R Z7280 u74 74),Z475,Z475⟩,(R u37 Z1908 37),Z3203,(R Z6221 u74 74)⟩,⟨⟨(R u68 Z1032 68),(R Z7543 u82 82),(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u108 (R Z2274 u76 76) 108),Z3488,Z6605⟩,⟨⟨Z1242,Z7720,Z1242,Z1242⟩,(R (R (R Z2593 u82 82) u98 98) u116 116),Z3866,(R (R Z6960 u70 70) u85 85)⟩,⟨(R Z1549 u78 78),Z2901,Z5536,(R Z7101 u85 85)⟩⟩,⟨⟨⟨Z643,(R Z7329 u85 85),Z643,Z643⟩,(R u37 Z1969 37),Z3264,(R Z6353 u82 82)⟩,⟨⟨Z1104,(R Z7573 u85 85),Z1104,Z1104⟩,Z2353,Z3601,(R (R Z6676 u52 52) u116 116)⟩,⟨⟨(R Z1355 u82 82),(R (R (R Z7764 u52 52) u98 98) u116 116),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2758,(R Z5098 u78 78),(R Z6983 u70 70)⟩,⟨Z1606,(R u121 Z2938 121),Z5749,(R Z7135 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R (R Z7203 u74 74) u82 82),(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,(R Z1737 u2 2),(R u121 (R u91 Z3041 91) 121),(R (R Z6046 u70 70) u82 82)⟩,⟨⟨(R u80 Z752 80),(R (R Z7388 u52 52) u116 116),(R u80 Z752 80),(R u80 Z752 80)⟩,Z2032,Z3325,(R Z6440 u85 85)⟩,⟨⟨Z1155,(R Z7631 u85 85),Z1155,Z1155⟩,Z2431,Z3690,(R (R Z6908 u70 70) u74 74)⟩,⟨⟨(R u27 Z1402 27),(R (R Z7839 u52 52) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2824,Z5432,(R Z7015 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R Z7242 u74 74),(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,(R u37 Z1880 37),Z3174,(R Z6169 u74 74)⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z7507 u82 82),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,(R u108 Z2198 108),Z3418,Z6509⟩,⟨⟨(R u8 Z1207 8),Z7665,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u80 Z2476 80),Z3818,(R (R (R Z6946 u70 70) u82 82) u85 85)⟩,⟨Z1510,Z2869,Z5472,Z7057⟩⟩,⟨⟨⟨(R Z485 u2 2),(R (R (R Z7289 u52 52) u74 74) u116 116),(R Z485 u2 2),(R Z485 u2 2)⟩,(R u37 Z1912 37),Z3208,Z6245⟩,⟨⟨Z1066,(R (R (R Z7553 u52 52) u82 82) u116 116),Z1066,Z1066⟩,(R u37 Z2285 37),Z3510,(R (R Z6613 u52 52) u116 116)⟩,⟨⟨(R Z1251 u72 72),(R (R Z7728 u52 52) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R Z2642 u116 116),Z4419,(R (R Z6965 u70 70) u85 85)⟩,⟨(R u27 Z1565 27),(R Z2908 u116 116),Z5576,(R Z7108 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z7335,(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,(R u37 Z1973 37),Z3271,(R Z6382 u82 82)⟩,⟨⟨Z1108,(R (R (R Z7584 u52 52) u85 85) u116 116),Z1108,Z1108⟩,(R Z2378 u78 78),Z3616,(R (R Z6694 u52 52) u116 116)⟩,⟨⟨(R u27 Z1365 27),(R (R Z7787 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2775,(R Z5123 u78 78),(R Z6990 u70 70)⟩,⟨(R Z1629 u16 16),(R u121 Z2943 121),Z5819,(R (R Z7148 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7215 u74 74) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1799,(R u108 Z3097 108),(R (R Z6062 u70 70) u98 98)⟩,⟨⟨(R u80 Z757 80),Z7397,(R u80 Z757 80),(R u80 Z757 80)⟩,(R Z2062 u72 72),Z3339,(R Z6454 u98 98)⟩,⟨⟨Z1181,(R Z7643 u98 98),Z1181,Z1181⟩,Z2438,Z3742,(R (R (R (R Z6913 u52 52) u70 70) u74 74) u116 116)⟩,⟨⟨(R u91 Z1425 91),(R (R Z7849 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2831,Z5443,(R Z7025 u70 70)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R (R Z7249 u74 74) u98 98),(R u8 Z357 8),(R u8 Z357 8)⟩,(R u101 Z1891 101),Z3188,(R Z6185 u74 74)⟩,⟨⟨(R Z908 u2 2),(R (R (R Z7518 u52 52) u82 82) u116 116),(R Z908 u2 2),(R Z908 u2 2)⟩,Z2222,Z3437,Z6525⟩,⟨⟨(R u8 Z1221 8),Z7680,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u108 (R u80 Z2480 80) 108),Z3824,(R (R Z6950 u70 70) u82 82)⟩,⟨Z1526,Z2879,Z5495,(R (R Z7082 u82 82) u85 85)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R Z7308 u82 82),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u101 Z1933 101),Z3220,Z6269⟩,⟨⟨Z1096,(R (R (R Z7561 u52 52) u82 82) u116 116),Z1096,Z1096⟩,(R u101 Z2307 101),Z3521,Z6621⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7742 u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u37 Z2703 37),(R Z4962 u76 76),(R (R Z6969 u70 70) u85 85)⟩,⟨(R u91 Z1585 91),(R u121 Z2930 121),Z5594,(R Z7118 u98 98)⟩⟩,⟨⟨⟨Z678,Z7341,Z678,Z678⟩,(R u101 Z1987 101),Z3301,(R Z6390 u82 82)⟩,⟨⟨Z1112,(R Z7606 u85 85),Z1112,Z1112⟩,Z2385,Z3635,(R Z6885 u70 70)⟩,⟨⟨(R u91 Z1380 91),(R (R Z7804 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2779,(R Z5174 u78 78),(R (R (R (R Z6997 u52 52) u70 70) u98 98) u116 116)⟩,⟨(R u80 Z1644 80),(R u121 Z2973 121),Z5849,(R (R Z7159 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R Z7224 u74 74) u85 85),Z300,Z300⟩,(R (R Z1815 u67 67) u97 97),(R u121 Z3132 121),(R Z6090 u70 70)⟩,⟨⟨Z765,(R (R Z7496 u82 82) u85 85),Z765,Z765⟩,Z2117,Z3375,Z6469⟩,⟨⟨Z1193,(R (R (R Z7648 u52 52) u98 98) u116 116),Z1193,Z1193⟩,(R u108 Z2466 108),Z3752,(R Z6921 u70 70)⟩,⟨Z1469,Z2856,Z5460,(R Z7029 u70 70)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R (R Z7268 u52 52) u74 74) u116 116),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u101 Z1901 101),Z3198,(R Z6202 u74 74)⟩,⟨⟨(R u91 Z980 91),(R (R (R Z7535 u52 52) u82 82) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z2266 108),Z3446,Z6569⟩,⟨⟨Z1232,Z7687,Z1232,Z1232⟩,Z2561,Z3854,(R (R (R (R Z6955 u52 52) u70 70) u82 82) u116 116)⟩,⟨Z1537,Z2893,Z5504,(R Z7090 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),(R Z7317 u82 82),(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,(R u37 Z1959 37),Z3259,Z6284⟩,⟨⟨Z1100,(R Z7566 u82 82),Z1100,Z1100⟩,Z2329,Z3574,(R (R Z6658 u52 52) u116 116)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7746 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2729 101),(R Z5058 u78 78),(R Z6974 u70 70)⟩,⟨(R u91 Z1592 91),(R u121 Z2934 121),Z5649,(R Z7129 u98 98)⟩⟩,⟨⟨⟨Z688,(R Z7354 u98 98),Z688,Z688⟩,(R u101 Z1997 101),Z3312,(R Z6405 u85 85)⟩,⟨⟨Z1136,(R (R (R Z7619 u52 52) u85 85) u116 116),Z1136,Z1136⟩,Z2403,Z3642,(R (R Z6891 u70 70) u98 98)⟩,⟨⟨(R u91 Z1384 91),Z7810,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2800,Z5218,(R Z7004 u70 70)⟩,⟨(R u80 Z1651 80),(R u121 Z2980 121),Z5890,(R (R Z7168 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7180 u74 74),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1733,(R u121 (R u91 Z3029 91) 121),(R (R Z5938 u52 52) u116 116)⟩,⟨⟨Z739,(R (R Z7373 u52 52) u116 116),Z739,Z739⟩,(R u8 Z2029 8),Z3317,(R (R (R Z6434 u52 52) u85 85) u116 116)⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R (R Z7627 u52 52) u85 85) u116 116),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,Z2427,Z3668,(R Z6899 u70 70)⟩,⟨⟨(R u27 Z1397 27),Z7835,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2805,Z5425,(R (R (R Z7012 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨Z346,(R Z7233 u74 74),Z346,Z346⟩,(R u108 (R u68 Z1853 68) 108),Z3158,Z6138⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z7502 u82 82) u98 98),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,(R (R Z2168 u74 74) u98 98),Z3412,(R (R Z6480 u52 52) u116 116)⟩,⟨⟨(R Z1198 u85 85),Z7661,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2472 108),Z3813,(R (R (R Z6928 u52 52) u70 70) u116 116)⟩,⟨Z1504,Z2863,Z5467,(R Z7036 u70 70)⟩⟩,⟨⟨⟨Z478,(R (R (R Z7283 u52 52) u74 74) u116 116),Z478,Z478⟩,(R u37 Z1909 37),Z3204,(R Z6238 u82 82)⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z7544 u82 82),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u108 (R Z2275 u76 76) 108),Z3491,Z6609⟩,⟨⟨Z1245,(R (R Z7723 u52 52) u116 116),Z1245,Z1245⟩,Z2594,Z3868,(R (R (R Z6961 u70 70) u85 85) u98 98)⟩,⟨(R Z1552 u78 78),Z2905,Z5538,(R (R (R Z7103 u52 52) u85 85) u116 116)⟩⟩,⟨⟨⟨Z644,(R Z7330 u85 85),Z644,Z644⟩,(R u37 Z1970 37),Z3265,(R Z6354 u82 82)⟩,⟨⟨Z1105,(R (R (R Z7574 u52 52) u85 85) u116 116),Z1105,Z1105⟩,Z2354,Z3603,(R (R Z6689 u52 52) u116 116)⟩,⟨⟨(R Z1356 u74 74),Z7771,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2766,(R Z5100 u78 78),(R Z6986 u70 70)⟩,⟨Z1621,(R u121 Z2939 121),Z5768,(R (R Z7141 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u72 72) u76 76),(R (R Z7207 u74 74) u82 82),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u76 76),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u76 76)⟩,Z1765,(R Z3074 u52 52),(R (R Z6048 u70 70) u82 82)⟩,⟨⟨(R u80 Z753 80),Z7390,(R u80 Z753 80),(R u80 Z753 80)⟩,(R Z2059 u72 72),Z3326,(R Z6442 u85 85)⟩,⟨⟨Z1158,(R Z7632 u85 85),Z1158,Z1158⟩,Z2433,Z3691,(R (R Z6909 u70 70) u74 74)⟩,⟨⟨(R u27 Z1404 27),Z7840,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2827,Z5439,(R Z7022 u70 70)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R Z7243 u74 74),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u37 Z1885 37),Z3178,(R (R Z6177 u74 74) u82 82)⟩,⟨⟨(R u1 Z836 1),(R (R (R Z7508 u52 52) u82 82) u116 116),(R u1 Z836 1),(R u1 Z836 1)⟩,(R u108 Z2201 108),Z3432,Z6513⟩,⟨⟨(R u8 Z1209 8),Z7673,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u80 Z2477 80),Z3820,(R (R Z6947 u70 70) u82 82)⟩,⟨Z1513,Z2873,Z5488,Z7060⟩⟩,⟨⟨⟨(R u27 Z518 27),(R Z7290 u74 74),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u37 Z1913 37),Z3209,Z6246⟩,⟨⟨Z1067,(R Z7554 u82 82),Z1067,Z1067⟩,(R u37 Z2290 37),Z3512,(R (R Z6614 u52 52) u116 116)⟩,⟨⟨(R Z1252 u72 72),(R (R Z7729 u52 52) u116 116),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R Z2644 u116 116),Z4677,(R (R Z6966 u70 70) u85 85)⟩,⟨(R u27 Z1572 27),(R Z2910 u116 116),Z5582,Z7110⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),Z7337,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u37 Z1974 37),Z3273,(R Z6384 u82 82)⟩,⟨⟨Z1109,(R (R Z7589 u85 85) u98 98),Z1109,Z1109⟩,(R Z2379 u78 78),Z3619,(R (R Z6696 u52 52) u116 116)⟩,⟨⟨(R u27 Z1377 27),Z7789,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2776,(R Z5126 u78 78),(R (R Z6993 u70 70) u98 98)⟩,⟨(R Z1631 u16 16),(R u121 Z2945 121),Z5834,Z7149⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z7216 u74 74) u85 85),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R Z1812 u97 97),(R Z3100 u116 116),(R Z6070 u70 70)⟩,⟨⟨(R u80 Z758 80),(R (R Z7489 u82 82) u85 85),(R u80 Z758 80),(R u80 Z758 80)⟩,(R Z2063 u72 72),Z3341,Z6457⟩,⟨⟨Z1182,(R Z7644 u98 98),Z1182,Z1182⟩,Z2443,Z3746,(R (R Z6915 u70 70) u74 74)⟩,⟨⟨(R u91 Z1429 91),(R (R Z7851 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2837,Z5452,(R Z7026 u70 70)⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R (R (R Z7253 u52 52) u74 74) u98 98) u116 116),(R u8 Z363 8),(R u8 Z363 8)⟩,(R u101 Z1892 101),Z3194,(R Z6186 u74 74)⟩,⟨⟨(R u27 Z945 27),(R Z7519 u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z2254 108),Z3441,(R Z6538 u98 98)⟩,⟨⟨Z1228,(R (R Z7682 u52 52) u116 116),Z1228,Z1228⟩,Z2541,Z3825,(R (R Z6951 u70 70) u82 82)⟩,⟨Z1527,Z2887,Z5496,(R Z7084 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R Z7312 u82 82),(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,(R u101 Z1934 101),Z3245,(R (R Z6277 u52 52) u116 116)⟩,⟨⟨Z1097,(R (R (R Z7562 u52 52) u82 82) u116 116),Z1097,Z1097⟩,(R u101 Z2310 101),Z3522,Z6625⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7743 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u37 Z2710 37),(R Z5043 u76 76),(R Z6971 u70 70)⟩,⟨(R u91 Z1586 91),(R u121 Z2931 121),Z5597,Z7122⟩⟩,⟨⟨⟨Z679,Z7347,Z679,Z679⟩,(R u101 Z1988 101),Z3306,(R Z6392 u82 82)⟩,⟨⟨Z1113,(R Z7607 u85 85),Z1113,Z1113⟩,Z2388,Z3637,(R (R Z6887 u70 70) u82 82)⟩,⟨⟨(R u91 Z1381 91),Z7806,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2781,(R Z5179 u78 78),(R (R Z6999 u70 70) u98 98)⟩,⟨(R u80 Z1646 80),(R u121 Z2975 121),Z5857,Z7162⟩⟩⟩,⟨⟨⟨⟨(R u8 Z305 8),(R (R Z7225 u74 74) u85 85),(R u8 Z305 8),(R u8 Z305 8)⟩,(R (R Z1817 u67 67) u97 97),(R u121 Z3138 121),(R Z6098 u70 70)⟩,⟨⟨Z776,(R (R (R (R Z7497 u52 52) u82 82) u85 85) u116 116),Z776,Z776⟩,Z2124,Z3376,Z6473⟩,⟨⟨Z1194,Z7652,Z1194,Z1194⟩,(R u108 Z2467 108),Z3754,(R Z6923 u70 70)⟩,⟨(R Z1494 u85 85),Z2858,Z5461,(R (R (R Z7031 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z7269 u74 74),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3199,(R (R (R Z6217 u52 52) u74 74) u116 116)⟩,⟨⟨Z989,(R Z7540 u82 82),Z989,Z989⟩,(R u108 (R Z2271 u76 76) 108),Z3447,(R (R Z6585 u52 52) u116 116)⟩,⟨⟨Z1234,(R (R (R Z7693 u52 52) u98 98) u116 116),Z1234,Z1234⟩,(R (R Z2589 u82 82) u116 116),Z3861,(R (R Z6956 u70 70) u82 82)⟩,⟨Z1539,Z2894,Z5505,(R (R (R Z7091 u52 52) u82 82) u116 116)⟩⟩,⟨⟨⟨Z639,(R Z7318 u82 82),Z639,Z639⟩,(R u37 Z1960 37),Z3260,Z6285⟩,⟨⟨Z1101,(R Z7567 u85 85),Z1101,Z1101⟩,Z2339,Z3591,Z6665⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7755 u52 52) u98 98) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u101 Z2732 101),(R Z5089 u78 78),(R (R (R Z6978 u52 52) u70 70) u116 116)⟩,⟨(R u91 Z1596 91),(R u121 Z2935 121),Z5689,(R Z7131 u98 98)⟩⟩,⟨⟨⟨Z689,(R (R (R Z7358 u52 52) u98 98) u116 116),Z689,Z689⟩,(R u101 Z1998 101),Z3313,(R Z6417 u85 85)⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z7620 u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,Z2404,Z3661,(R Z6893 u70 70)⟩,⟨⟨(R u91 Z1387 91),(R (R Z7812 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2801,Z5294,(R (R (R Z7005 u52 52) u70 70) u116 116)⟩,⟨(R u80 Z1652 80),(R u121 Z2981 121),(R Z5902 u85 85),(R (R Z7169 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7182 u74 74),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1734 u2 2),(R u121 (R u91 Z3038 91) 121),Z5946⟩,⟨⟨(R Z749 u16 16),Z7374,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u8 Z2030 8),Z3321,(R (R (R Z6436 u52 52) u85 85) u116 116)⟩,⟨⟨Z1148,(R (R (R Z7628 u52 52) u85 85) u116 116),Z1148,Z1148⟩,Z2428,Z3670,(R (R Z6901 u70 70) u74 74)⟩,⟨⟨(R u27 Z1399 27),(R (R Z7837 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2811,Z5430,(R Z7013 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z7234 u52 52) u74 74) u116 116),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,(R u108 (R u68 Z1862 68) 108),Z3172,(R (R Z6153 u52 52) u116 116)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z7504 u82 82),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,Z2170,Z3415,Z6481⟩,⟨⟨(R Z1200 u85 85),Z7662,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u108 Z2473 108),Z3816,(R Z6929 u70 70)⟩,⟨Z1506,Z2867,Z5468,(R Z7045 u74 74)⟩⟩,⟨⟨⟨(R Z481 u2 2),(R (R (R Z7287 u52 52) u74 74) u116 116),(R Z481 u2 2),(R Z481 u2 2)⟩,(R u37 Z1910 37),Z3206,(R Z6240 u82 82)⟩,⟨⟨Z1063,(R Z7545 u82 82),Z1063,Z1063⟩,Z2276,Z3495,Z6610⟩,⟨⟨(R Z1248 u72 72),Z7724,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2632,Z3873,(R (R Z6962 u70 70) u85 85)⟩,⟨Z1553,(R Z2906 u116 116),Z5568,(R Z7105 u85 85)⟩⟩,⟨⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),(R Z7333 u98 98),(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,(R u37 Z1971 37),Z3267,(R Z6369 u82 82)⟩,⟨⟨Z1106,(R Z7575 u85 85),Z1106,Z1106⟩,Z2376,Z3604,(R (R Z6690 u52 52) u116 116)⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R (R Z7772 u52 52) u116 116),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2771,(R Z5102 u78 78),(R (R (R Z6988 u52 52) u70 70) u116 116)⟩,⟨Z1624,(R u121 Z2940 121),Z5785,Z7146⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R (R Z7211 u52 52) u74 74) u82 82) u116 116),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1787,(R (R Z3076 u44 44) u52 52),(R (R Z6050 u70 70) u85 85)⟩,⟨⟨(R u80 Z754 80),(R (R Z7392 u52 52) u116 116),(R u80 Z754 80),(R u80 Z754 80)⟩,(R Z2060 u72 72),Z3331,(R Z6444 u85 85)⟩,⟨⟨Z1164,(R (R Z7639 u52 52) u116 116),Z1164,Z1164⟩,Z2435,Z3694,(R (R Z6911 u70 70) u74 74)⟩,⟨⟨(R u91 Z1421 91),(R (R Z7843 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2829,Z5441,(R (R (R Z7023 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z7244 u52 52) u74 74) u116 116),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u37 Z1888 37),Z3180,(R (R Z6178 u74 74) u82 82)⟩,⟨⟨(R Z904 u2 2),(R Z7509 u82 82),(R Z904 u2 2),(R Z904 u2 2)⟩,(R u108 Z2203 108),Z3434,(R (R Z6517 u52 52) u116 116)⟩,⟨⟨(R u8 Z1218 8),(R (R Z7674 u52 52) u116 116),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u108 Z2478 108),Z3822,(R (R Z6948 u70 70) u82 82)⟩,⟨Z1519,Z2874,Z5490,Z7062⟩⟩,⟨⟨⟨(R u27 Z522 27),(R Z7292 u74 74),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u37 Z1914 37),Z3210,Z6261⟩,⟨⟨Z1068,(R Z7555 u82 82),Z1068,Z1068⟩,(R u37 Z2291 37),Z3517,(R (R Z6615 u52 52) u116 116)⟩,⟨⟨(R Z1253 u72 72),(R Z7733 u98 98),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R Z2645 u116 116),Z4719,(R (R (R (R Z6967 u52 52) u70 70) u85 85) u116 116)⟩,⟨(R u91 Z1580 91),(R Z2911 u116 116),Z5583,(R (R Z7114 u52 52) u116 116)⟩⟩,⟨⟨⟨Z676,Z7338,Z676,Z676⟩,(R u101 Z1985 101),Z3274,(R (R (R Z6386 u52 52) u82 82) u116 116)⟩,⟨⟨Z1110,(R (R (R (R Z7593 u52 52) u85 85) u98 98) u116 116),Z1110,Z1110⟩,(R Z2380 u78 78),Z3632,(R (R Z6697 u52 52) u116 116)⟩,⟨⟨(R u91 Z1378 91),(R (R Z7792 u52 52) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2777,(R Z5144 u78 78),(R (R Z6995 u70 70) u98 98)⟩,⟨(R u80 Z1640 80),(R u57 Z2949 57),Z5839,Z7150⟩⟩⟩,⟨⟨⟨⟨(R u8 Z261 8),(R (R Z7219 u74 74) u85 85),(R u8 Z261 8),(R u8 Z261 8)⟩,(R (R Z1813 u67 67) u97 97),Z3105,(R (R (R Z6086 u52 52) u70 70) u116 116)⟩,⟨⟨(R u80 Z759 80),(R (R Z7490 u82 82) u85 85),(R u80 Z759 80),(R u80 Z759 80)⟩,Z2086,Z3372,Z6461⟩,⟨⟨Z1183,(R Z7646 u98 98),Z1183,Z1183⟩,Z2449,Z3749,(R (R Z6918 u70 70) u82 82)⟩,⟨Z1447,Z2839,Z5454,(R (R (R Z7027 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨(R u8 Z369 8),(R Z7266 u74 74),(R u8 Z369 8),(R u8 Z369 8)⟩,(R u101 Z1895 101),Z3195,(R Z6197 u74 74)⟩,⟨⟨(R u91 Z967 91),(R (R Z7523 u82 82) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2257 108),Z3443,(R (R (R Z6554 u52 52) u98 98) u116 116)⟩,⟨⟨Z1229,(R (R Z7683 u52 52) u116 116),Z1229,Z1229⟩,Z2551,Z3830,(R (R Z6953 u70 70) u82 82)⟩,⟨Z1530,Z2888,Z5497,(R (R Z7085 u82 82) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),(R Z7314 u82 82),(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,(R u101 Z1939 101),Z3246,(R (R Z6278 u52 52) u116 116)⟩,⟨⟨Z1098,(R (R (R Z7563 u52 52) u82 82) u116 116),Z1098,Z1098⟩,(R u101 Z2311 101),Z3524,Z6653⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7744 u52 52) u98 98) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u37 Z2714 37),(R Z5052 u76 76),(R (R Z6972 u70 70) u98 98)⟩,⟨(R u91 Z1590 91),(R u121 Z2932 121),Z5639,(R (R Z7124 u52 52) u116 116)⟩⟩,⟨⟨⟨Z680,(R (R Z7349 u52 52) u116 116),Z680,Z680⟩,(R u101 Z1995 101),Z3308,(R Z6401 u85 85)⟩,⟨⟨Z1114,(R (R (R Z7608 u52 52) u85 85) u116 116),Z1114,Z1114⟩,Z2389,Z3639,(R (R Z6888 u70 70) u85 85)⟩,⟨⟨(R u91 Z1382 91),(R (R Z7808 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2790,(R Z5188 u78 78),(R (R Z7000 u70 70) u98 98)⟩,⟨(R u80 Z1648 80),(R u121 Z2978 121),Z5859,(R (R Z7163 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z306 8),(R (R Z7228 u74 74) u98 98),(R u8 Z306 8),(R u8 Z306 8)⟩,Z1818,(R u121 Z3142 121),(R Z6100 u70 70)⟩,⟨⟨(R u80 Z813 80),(R (R Z7498 u82 82) u85 85),(R u80 Z813 80),(R u80 Z813 80)⟩,Z2135,Z3378,Z6474⟩,⟨⟨(R Z1195 u85 85),Z7654,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 (R u80 Z2468 80) 108),Z3756,(R Z6924 u70 70)⟩,⟨(R Z1495 u85 85),Z2859,Z5462,(R (R (R Z7032 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨Z471,(R Z7278 u74 74),Z471,Z471⟩,(R u37 Z1906 37),Z3200,(R (R (R Z6218 u52 52) u74 74) u116 116)⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R Z7541 u82 82),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,(R u108 (R Z2272 u76 76) 108),Z3449,(R (R Z6586 u52 52) u116 116)⟩,⟨⟨Z1236,(R (R Z7708 u52 52) u116 116),Z1236,Z1236⟩,(R (R (R Z2590 u82 82) u98 98) u116 116),Z3863,(R (R Z6958 u70 70) u82 82)⟩,⟨Z1541,Z2895,Z5506,(R Z7096 u85 85)⟩⟩,⟨⟨⟨Z640,(R Z7324 u85 85),Z640,Z640⟩,(R u37 Z1961 37),Z3262,(R (R Z6349 u82 82) u85 85)⟩,⟨⟨Z1102,(R Z7569 u85 85),Z1102,Z1102⟩,Z2341,Z3593,(R (R Z6673 u52 52) u116 116)⟩,⟨⟨Z1324,(R (R (R Z7759 u52 52) u98 98) u116 116),Z1324,Z1324⟩,(R u101 Z2734 101),(R Z5090 u78 78),(R Z6979 u70 70)⟩,⟨(R u91 Z1597 91),(R u121 Z2936 121),Z5734,(R Z7132 u98 98)⟩⟩,⟨⟨⟨Z690,(R (R Z7366 u52 52) u116 116),Z690,Z690⟩,(R u101 Z1999 101),Z3314,(R Z6418 u85 85)⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z7621 u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,Z2406,Z3663,(R Z6895 u70 70)⟩,⟨⟨(R u91 Z1388 91),(R (R Z7813 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2802,Z5308,(R Z7007 u70 70)⟩,⟨Z1654,(R u121 Z2982 121),Z5910,Z7172⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15991 ok15991)
