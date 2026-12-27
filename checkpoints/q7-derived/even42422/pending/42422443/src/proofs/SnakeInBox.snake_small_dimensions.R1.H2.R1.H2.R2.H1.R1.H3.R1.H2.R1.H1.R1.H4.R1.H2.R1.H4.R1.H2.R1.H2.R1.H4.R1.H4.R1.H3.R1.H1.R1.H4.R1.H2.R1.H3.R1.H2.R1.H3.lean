import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s16614 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9297996775047603634216) (lf 548869) (lf 548869)) (node (lf 1071953480082833550) (lf 114361021104176) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6376087579) (lf 70927023841345)) (node (node (lf 99516071190675) (lf 8855274920576303972398) (lf 99516071190675) (lf 99516071190675)) (lf 8120639513) (lf 1108016365720617126) (lf 3391803)) (node (node (lf 1302559) (lf 9372026978707803340900) (lf 1302559) (lf 1302559)) (lf 17114325167) (lf 140203907735727) (lf 3408255)) (node (node (lf 1368103) (lf 96766553096206) (lf 1368103) (lf 1368103)) (lf 1712333) (lf 16443547861) (lf 8486340029205837201436))) (node (node (node (lf 1171591) (lf 9150620980841263448104) (lf 1171591) (lf 1171591)) (node (lf 106114751783081) (lf 129755660517446) (lf 106114751783081) (lf 106114751783081)) (lf 12839492372788972978204) (lf 17249018049)) (node (node (lf 14429642899) (lf 9372080992216517935150) (lf 14429642899) (lf 14429642899)) (lf 138001394393243) (lf 8120999977) (lf 3342667)) (node (node (lf 122606352326799) (lf 12013797408) (lf 122606352326799) (lf 122606352326799)) (lf 141300197695665) (lf 8657969261) (lf 1135039056821846128)) (node (node (lf 97318121824421) (lf 120956211920916) (lf 97318121824421) (lf 97318121824421)) (lf 14027448519) (lf 16980599019) (lf 8486529180390187106332))) (node (node (node (lf 352267) (lf 810742495758942252) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 140753327095916) (lf 1466531) (lf 1466531)) (lf 14967087265) (lf 3195157)) (node (node (lf 1515673) (lf 9372026955618059157562) (lf 1515673) (lf 1515673)) (lf 68723839311925) (lf 68727060930605) (lf 3318163)) (node (node (lf 10805829789) (lf 14899634270) (lf 10805829789) (lf 10805829789)) (lf 56630687899719) (lf 132507057660081) (lf 6420223628153316507676)) (node (node (lf 33538124898341) (lf 90170691190816) (lf 33538124898341) (lf 33538124898341)) (lf 14430134419) (lf 114852675792886373586534460) (lf 7822194193255813709854))) (node (node (node (lf 149536802865166) (lf 1144008871808401452) (lf 149536802865166) (lf 149536802865166)) (node (lf 1564857) (lf 8781650092559614853200) (lf 1564857) (lf 1564857)) (lf 15906676963) (lf 3326245)) (node (node (lf 51131384569883) (lf 1117024657037197384) (lf 51131384569883) (lf 51131384569883)) (lf 9298023808194401632412) (lf 139104127393965) (lf 3482023)) (node (node (lf 88255274414894044227608580) (lf 130853897093162) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 876635) (lf 2056419) (lf 9150359765465805717532)) (node (node (lf 1433647) (lf 120957285662756) (lf 1433647) (lf 1433647)) (lf 14967038163) (lf 70927023726687) (lf 6420241649148895789096)))) (node (node (node (node (lf 548883) (lf 1116985074618269736) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 130853695766576) (lf 1450033) (lf 1450033)) (lf 14832853147) (lf 70926889590897)) (node (node (lf 117110136316053) (lf 1035923578652524590) (lf 117110136316053) (lf 117110136316053)) (lf 16711622837) (lf 6913040457) (lf 3522875)) (node (node (lf 52228882915351) (lf 9298276032309361573990) (lf 52228882915351) (lf 52228882915351)) (lf 70922862567457) (lf 9372026984762365821102) (lf 1080956278874701864)) (node (node (lf 11745435815) (lf 120955809267726) (lf 11745435815) (lf 11745435815)) (lf 15906611405) (lf 1040503) (lf 8855301932278463594524))) (node (node (node (lf 10134610055) (lf 9372026945722454507560) (lf 10134610055) (lf 10134610055)) (node (lf 132503030833321) (lf 122059750096976) (lf 132503030833321) (lf 132503030833321)) (lf 16980353229) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 1080962874132201524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 7583899689) (lf 3260753)) (node (node (lf 122608365592731) (lf 1466410) (lf 122608365592731) (lf 122608365592731)) (lf 9445602264933595545760) (lf 62129722499121) (lf 8855211858086892765208)) (node (node (lf 11879653541) (lf 140747421515796) (lf 11879653541) (lf 11879653541)) (lf 14966972615) (lf 17114816731) (lf 9298194926834138529820))) (node (node (node (lf 2080497671) (lf 837764093523214380) (lf 2080497671) (lf 2080497671)) (node (lf 93091568025198314593337364) (lf 8117360104038119899150) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810641) (lf 3195163)) (node (node (lf 85232590957988797898440714) (lf 9298239982621621616704) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 106115557187765) (lf 110016824881924623630434348) (lf 3195245)) (node (node (lf 12953329821) (lf 15973376110) (lf 12953329821) (lf 12953329821)) (lf 126457663250566) (lf 1153054011731607728) (lf 8412471988117571960860)) (node (node (lf 59926672416805) (lf 108862389141536) (lf 59926672416805) (lf 59926672416805)) (lf 1531287651155091538) (lf 141304224719085) (lf 8486285987109820284958))) (node (node (node (lf 10403094675) (lf 9371900847131911159852) (lf 10403094675) (lf 10403094675)) (lf 1564851) (lf 134706081079461) (lf 3244331)) (node (node (lf 51131384569877) (lf 8855473099850629562452) (lf 51131384569877) (lf 51131384569877)) (lf 4228341807) (lf 9298240007368015970476) (lf 3449251)) (node (node (lf 99517413499043) (lf 1071955129416925232) (lf 99517413499043) (lf 99517413499043)) (lf 1925325) (lf 8389599349) (lf 8855220867485170778140)) (node (node (lf 61027123585067) (lf 140748495257636) (lf 61027123585067) (lf 61027123585067)) (lf 9076798001593970114710) (lf 141304358887615) (lf 8486276985408123666472)))) (node (node (node (node (lf 1204359) (lf 8855392010868080934952) (lf 1204359) (lf 1204359)) (node (lf 4362477615) (lf 120958896275516) (lf 4362477615) (lf 4362477615)) (lf 14698569883) (lf 141304359002361)) (node (node (lf 954862087519273109) (lf 8486529190285791756334) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416524441) (lf 7584145449) (lf 3162439)) (node (node (lf 86441664369572614550798350) (lf 9372081028500401651824) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 141300197744829) (lf 7584211053) (lf 1080969473014235200)) (node (node (lf 15503515811) (lf 140747018862606) (lf 15503515811) (lf 15503515811)) (lf 7449747535) (lf 2023639) (lf 1035913683047874588))) (node (node (node (lf 11342651527) (lf 7084333445201925619756) (lf 11342651527) (lf 11342651527)) (node (lf 1080961229026328744) (lf 122060555403356) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12913148743045081579550) (lf 3326211)) (node (node (lf 10805780631) (lf 8855392020763685584954) (lf 10805780631) (lf 10805780631)) (lf 68723839311931) (lf 7315742763) (lf 3178845)) (node (node (lf 8191075032088930599054) (lf 12617932860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 581699) (lf 141303419363565) (lf 9372026936926361485336)) (node (node (lf 32438747504683) (lf 96767358402586) (lf 32438747504683) (lf 32438747504683)) (lf 14966972559) (lf 70926889492573) (lf 9298275991627431346204))) (node (node (node (lf 927828394254614662) (lf 9297996777246626889772) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702859460757) (lf 8781587005880947834894) (lf 134702859460757) (lf 134702859460757)) (lf 1712289) (lf 3326235)) (node (node (lf 8043618171440365453450) (lf 9372081002112122585152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 139101174472885) (lf 132507057823949) (lf 3342701)) (node (node (lf 11208532131) (lf 98415820488718) (lf 11208532131) (lf 11208532131)) (lf 180325276262470) (lf 2056437) (lf 9297915703657241051164)) (node (node (lf 103915728511141) (lf 129753110380576) (lf 103915728511141) (lf 103915728511141)) (lf 14295916693) (lf 139104664527037) (lf 9150539910550412492830))) (node (node (node (lf 7748434236364146507923) (lf 9150620983040286703660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564823) (lf 1892455) (lf 3457325)) (node (node (lf 103914654638229) (lf 9372026969911710318676) (lf 103914654638229) (lf 103914654638229)) (lf 12953575611) (lf 69826572574823) (lf 3375485)) (node (node (lf 125905692598437) (lf 1071986465699643500) (lf 125905692598437) (lf 125905692598437)) (lf 1695883) (lf 8389566517) (lf 7084360458003596869660)) (node (node (lf 131403519221927) (lf 13959299114) (lf 131403519221927) (lf 131403519221927)) (lf 1761433) (lf 9445881521099734106334) (lf 7822203205952626606120)))) (node (node (node (node (lf 89070240874630) (lf 8486529186987256873000) (lf 89070240874630) (lf 89070240874630)) (node (lf 7583703085) (lf 140750105870396) (lf 7583703085) (lf 7583703085)) (lf 68725718556701) (lf 17249067201)) (node (node (lf 10268893331) (lf 9298194936729743179822) (lf 10268893331) (lf 10268893331)) (lf 94905178124558541550665770) (lf 8121098341) (lf 3162443)) (node (node (lf 122606352326811) (lf 12013699092) (lf 122606352326811) (lf 122606352326811)) (lf 106115557171361) (lf 8657969263) (lf 126450682888203)) (node (node (lf 8486285992611741450374) (lf 96766955749396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5302181903) (lf 8523849851) (lf 1144000075715379228))) (node (node (node (lf 11275534470) (lf 9150368781461153497132) (lf 11275534470) (lf 11275534470)) (node (lf 434227) (lf 129757271130206) (lf 434227) (lf 434227)) (lf 17114587343) (lf 3260687)) (node (node (lf 12416393365) (lf 8855473085556978401338) (lf 12416393365) (lf 12416393365)) (lf 33539064438813) (lf 16846266603) (lf 3162463)) (node (node (lf 1318945) (lf 13960110160) (lf 1318945) (lf 1318945)) (lf 1867980) (lf 141303419363505) (lf 8486213928416270598172)) (node (node (lf 1417261) (lf 120956614574106) (lf 1417261) (lf 1417261)) (lf 12396716465226540220488) (lf 114852675792889672658419772) (lf 756691603649003550))) (node (node (node (lf 3288604687) (lf 9298023798844391161900) (lf 3288604687) (lf 3288604687)) (node (lf 9002839869819446395028) (lf 1071953475719790634) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15369789603) (lf 3195173)) (node (node (lf 33537319477275) (lf 1080989262411497544) (lf 33537319477275) (lf 33537319477275)) (lf 139100905906333) (lf 132507057627309) (lf 3260783)) (node (node (lf 29140078338083) (lf 1071955127135223822) (lf 29140078338083) (lf 29140078338083)) (lf 745551) (lf 2056439) (lf 7084324429206577840156)) (node (node (lf 129754184655012) (lf 96768029491236) (lf 129754184655012) (lf 129754184655012)) (lf 2007253) (lf 9445872513900345000124) (lf 9150666011339979096094))) (node (node (node (lf 29139004497941) (lf 9372026947921477763116) (lf 29139004497941) (lf 29139004497941)) (lf 9076653869361316282518) (lf 131407143297191) (lf 3359031)) (node (node (lf 990879889489084564) (lf 9372026971011221946454) (lf 990879889489084564) (lf 990879889489084564)) (lf 12819325103) (lf 110621361578709332567834702) (lf 3473789)) (node (node (lf 1026915284316102818) (lf 84671925010446) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1679437) (lf 16712114357) (lf 8855247889082935050268)) (node (node (lf 131403384938639) (lf 15972810794) (lf 131403384938639) (lf 131403384938639)) (lf 136353804877976) (lf 9408965512754617893054) (lf 7822257249148155150376))))) (node (node (node (node (node (lf 286727) (lf 1026913080728682536) (lf 286727) (lf 286727)) (node (lf 1071961176731410574) (lf 120958090969136) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14967087323) (lf 70927023808625)) (node (node (lf 99516339626131) (lf 8486367060699206123566) (lf 99516339626131) (lf 99516339626131)) (lf 12953526453) (lf 9076870067985174806694) (lf 3440955)) (node (node (lf 18144022454287) (lf 9150666050922397696102) (lf 18144022454287) (lf 18144022454287)) (lf 17114325151) (lf 9372026984762366017742) (lf 3539327)) (node (node (lf 3154452519) (lf 103363622961166) (lf 3154452519) (lf 3154452519)) (lf 15906513101) (lf 16443547829) (lf 8855274910680699322396))) (node (node (node (lf 1237127) (lf 9298194933431208296488) (lf 1237127) (lf 1237127)) (node (lf 132503030849705) (lf 130855172161606) (lf 132503030849705) (lf 132503030849705)) (lf 12839492372788570325020) (lf 17248952513)) (node (node (lf 10671546503) (lf 7084387492795500675124) (lf 10671546503) (lf 10671546503)) (lf 855787295844221082) (lf 6778593321) (lf 3178833)) (node (node (lf 87421577519247) (lf 16577200160) (lf 87421577519247) (lf 87421577519247)) (lf 141300197630113) (lf 7584194641) (lf 1135043454868357240)) (node (node (lf 11342766245) (lf 122055723565076) (lf 11342766245) (lf 11342766245)) (lf 14966989007) (lf 16980599003) (lf 9150611967044938924060))) (node (node (node (lf 1171595) (lf 8855247897879028072492) (lf 1171595) (lf 1171595)) (node (lf 1466515) (lf 7305577264003856629774) (lf 1466515) (lf 1466515)) (lf 1827025) (lf 3408153)) (node (node (lf 1269787) (lf 9298276008120105762874) (lf 1269787) (lf 1269787)) (lf 35738221912093) (lf 110016824881924623630630988) (lf 3342687)) (node (node (lf 106113677910169) (lf 16577708126) (lf 106113677910169) (lf 106113677910169)) (lf 98530627489893313900199942) (lf 141303419117745) (lf 6862945485923151052828)) (node (node (lf 59926403964965) (lf 10737762336) (lf 59926403964965) (lf 59926403964965)) (lf 14698569875) (lf 141304224768237) (lf 8855211861385427648542))) (node (node (node (lf 1204243) (lf 7896161321232462676012) (lf 1204243) (lf 1204243)) (lf 1515687) (lf 130307497681061) (lf 3457321)) (node (node (lf 33537319477269) (lf 1135039055815114824) (lf 33537319477269) (lf 33537319477269)) (lf 9298010295745849426076) (lf 9298240007368016167116) (lf 3252619)) (node (node (lf 95119098552483) (lf 891811144321777712) (lf 95119098552483) (lf 95119098552483)) (lf 99740291233317385855844362) (lf 2056371) (lf 9297933718055750565916)) (node (node (lf 26941189349391) (lf 122056797306916) (lf 26941189349391) (lf 26941189349391)) (lf 14430134471) (lf 115457138711704186634747966) (lf 6862963506918730334248)))) (node (node (node (node (lf 548899) (lf 1134999473396187176) (lf 548899) (lf 548899)) (node (lf 26941189365801) (lf 140749300564016) (lf 26941189365801) (lf 26941189365801)) (lf 14967070931) (lf 70926889590849)) (node (node (lf 810733705035423890) (lf 1116988373153153070) (lf 810733705035423890) (lf 810733705035423890)) (lf 12953526441) (lf 6913040425) (lf 3350935)) (node (node (lf 52228882915343) (lf 9372081023002843512934) (lf 52228882915343) (lf 52228882915343)) (lf 96716463925156082222497824) (lf 9372026984762097385646) (lf 1080958477897957420)) (node (node (lf 11342766215) (lf 122055320911886) (lf 11342766215) (lf 11342766215)) (lf 1695823) (lf 2040055) (lf 9298023790048298139676))) (node (node (node (lf 11208351879) (lf 9298275998224501112872) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607917) (lf 129756331606096) (lf 132504104607917) (lf 132504104607917)) (lf 9298154428528259072156) (lf 3260675)) (node (node (lf 10330428900450345598996) (lf 1116991671688036404) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35738222026805) (lf 8120770601) (lf 3293521)) (node (node (lf 122606218043535) (lf 2023466) (lf 122606218043535) (lf 122606218043535)) (lf 9445602264933595480224) (lf 8657969233) (lf 1080947480969412632)) (node (node (lf 12416524453) (lf 87971265249306) (lf 12416524453) (lf 12416524453)) (lf 16040714439) (lf 17114816699) (lf 9150666010240467468316))) (node (node (node (lf 3154370575) (lf 7822257251347178405932) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447589) (lf 8781442890692871716878) (lf 103916265447589) (lf 103916265447589)) (lf 2105565) (lf 3244315)) (node (node (lf 6862900449933387776138) (lf 9372026958916594040896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 139101174472891) (lf 110016824868412175078228012) (lf 3244397)) (node (node (lf 12953329817) (lf 16577839214) (lf 12953329817) (lf 12953329817)) (lf 126458200121478) (lf 1153054011597390000) (lf 8486258964412544385052)) (node (node (lf 59927477755949) (lf 114359947362336) (lf 59927477755949) (lf 59927477755949)) (lf 1531287650685304852) (lf 141304224653533) (lf 9297942726354516951070))) (node (node (node (lf 14161191059) (lf 9150548925446248644652) (lf 14161191059) (lf 14161191059)) (lf 1466535) (lf 15906676901) (lf 3260715)) (node (node (lf 88521223397525) (lf 9150621005030519259220) (lf 88521223397525) (lf 88521223397525)) (lf 4228341791) (lf 9298226494919463764140) (lf 3473785)) (node (node (lf 125905692565667) (lf 936857586157355078) (lf 125905692565667) (lf 125905692565667)) (lf 1679499) (lf 8121131093) (lf 9150368772665060474908)) (node (node (lf 61026049810447) (lf 11811553322) (lf 61026049810447) (lf 61026049810447)) (lf 1761493) (lf 140204578824415) (lf 8855211866882985787432)))) (node (node (node (node (lf 1335431) (lf 9150539916047970631720) (lf 1335431) (lf 1335431)) (node (lf 7583703087) (lf 122058407919676) (lf 7583703087) (lf 7583703087)) (lf 16846119067) (lf 17249067261)) (node (node (lf 2080579607) (lf 9150611976940543574062) (lf 2080579607) (lf 2080579607)) (lf 16711622825) (lf 8121016393) (lf 3227975)) (node (node (lf 88521357615255) (lf 9372081032898448162936) (lf 88521357615255) (lf 88521357615255)) (lf 106115691323553) (lf 70926084202605) (lf 1116998270033264704)) (node (node (lf 11745419399) (lf 84672327663636) (lf 11745419399) (lf 11745419399)) (lf 5436465167) (lf 2039929) (lf 1080949679992668188))) (node (node (node (lf 11275534470) (lf 783720897994670124) (lf 11275534470) (lf 11275534470)) (node (lf 1080969475564880044) (lf 129757136912476) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12913288357382577569822) (lf 3383707)) (node (node (lf 1253527) (lf 9150539925943575281722) (lf 1253527) (lf 1253527)) (lf 33539064504365) (lf 7449960491) (lf 3195229)) (node (node (lf 8191210140627843104918) (lf 16577429564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15369674957) (lf 132507192107217) (lf 6198817663272125448220)) (node (node (lf 90068884478223274941366282) (lf 103364428267546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16040714383) (lf 70926889492541) (lf 9372062967922403770396))) (node (node (node (lf 927837190347636870) (lf 9371783753541599313964) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 6936804533563976614036) (lf 8781496940485470027802) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2105505) (lf 3359007)) (node (node (lf 8043618172539877081226) (lf 1080980466318344264) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 139101174472877) (lf 132507057823917) (lf 3162479)) (node (node (lf 15235063971) (lf 806241099852414990) (lf 15235063971) (lf 15235063971)) (lf 647245) (lf 2007267) (lf 9371702679952213475356)) (node (node (lf 130304007577765) (lf 130852622024736) (lf 130304007577765) (lf 130304007577765)) (lf 1810645) (lf 139104127525053) (lf 9298113863140357341214))) (node (node (node (lf 1220629) (lf 9298194935630231552044) (lf 1220629) (lf 1220629)) (lf 2023615) (lf 7449927751) (lf 3440943)) (node (node (lf 121506840682645) (lf 9298276022413756923988) (lf 121506840682645) (lf 121506840682645)) (lf 12953575599) (lf 62129856897071) (lf 3391869)) (node (node (lf 125906229469349) (lf 1112519965682810988) (lf 125906229469349) (lf 125906229469349)) (lf 1925339) (lf 7852433461) (lf 810733699665920028)) (node (node (lf 105015240155279) (lf 14764703786) (lf 105015240155279) (lf 105015240155279)) (lf 2040021) (lf 9445881521099734106302) (lf 8486285992607378423848)))) (node (node (node (node (lf 2483200005) (lf 8855464068462118993960) (lf 2483200005) (lf 2483200005)) (node (lf 7583834161) (lf 114362497499206) (lf 7583834161) (lf 7583834161)) (lf 12839492372788973043788) (lf 141304224751809)) (node (node (lf 10671562903) (lf 9371981913024715604014) (lf 10671562903) (lf 10671562903)) (lf 94905178124558541550665754) (lf 7584129097) (lf 3195211)) (node (node (lf 88521357582479) (lf 16577101844) (lf 88521357582479) (lf 88521357582479)) (lf 106115557105825) (lf 7584211025) (lf 1135023663659057236)) (node (node (lf 1384489) (lf 103364025614356) (lf 1384489) (lf 1384489)) (lf 7449862223) (lf 8389615675) (lf 8855392004271011168284))) (node (node (node (lf 1376408) (lf 9371729710346070769708) (lf 1376408) (lf 1376408)) (node (lf 483379) (lf 130856782774366) (lf 483379) (lf 483379)) (lf 17114587295) (lf 3293455)) (node (node (lf 1253525) (lf 9150620990736868098106) (lf 1253525) (lf 1253525)) (lf 68723570860061) (lf 16040943843) (lf 3211615)) (node (node (lf 2214846493) (lf 16577593424) (lf 2214846493) (lf 2214846493)) (lf 1867988) (lf 132507191877809) (lf 8855148809891132719132)) (node (node (lf 26941055131685) (lf 122056126218266) (lf 26941055131685) (lf 26941055131685)) (lf 131955422773452) (lf 114852675792889672658288700) (lf 8855193846986918133790))) (node (node (node (lf 5436088335) (lf 963864884029227052) (lf 5436088335) (lf 5436088335)) (node (lf 9002857884217955877012) (lf 990895278289027114) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15504007331) (lf 3227941)) (node (node (lf 51129505521691) (lf 1117018059967332424) (lf 51129505521691) (lf 51129505521691)) (lf 7084401006900703232156) (lf 139104127590605) (lf 3285391)) (node (node (lf 88253503491431971867082756) (lf 806241101328810020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 876623) (lf 2023651) (lf 774704902646890524)) (node (node (lf 129754989985965) (lf 103365099356196) (lf 129754989985965) (lf 129754989985965)) (lf 1745045) (lf 9445872513899808129212) (lf 9298239963929923944478))) (node (node (node (lf 46732801155093) (lf 9298276000423524368428) (lf 46732801155093) (lf 46732801155093)) (lf 4362543157) (lf 1108016365720846534) (lf 3408183)) (node (node (lf 990895282853224602) (lf 8855473108646722584676) (lf 990895282853224602) (lf 990895282853224602)) (lf 12819325087) (lf 110620845065368920025317422) (lf 3539325)) (node (node (lf 1026919682362613922) (lf 87970459942926) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 6241787981) (lf 16980549861) (lf 9297969746852769595420)) (node (node (lf 131404458745999) (lf 17180917802) (lf 131404458745999) (lf 131404458745999)) (lf 1794139) (lf 2105473) (lf 8486340035802906968104))))) (node (node (node (node (node (lf 548871) (lf 1035920280117641256) (lf 548871) (lf 548871)) (node (lf 8781505959783715618958) (lf 122057602613296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14832853203) (lf 70927023808577)) (node (node (lf 117110136283283) (lf 8855301942174068244526) (lf 117110136283283) (lf 117110136283283)) (lf 12416622761) (lf 7584145509) (lf 3473723)) (node (node (lf 52229017165851) (lf 9298240003512342544486) (lf 52229017165851) (lf 52229017165851)) (lf 9371810785588751483038) (lf 9372026984762366017710) (lf 711654512359882780)) (node (node (lf 6912548903) (lf 108861181181966) (lf 6912548903) (lf 6912548903)) (lf 1810637) (lf 16443416757) (lf 9150422815860589019164))) (node (node (node (lf 1368199) (lf 9150666016837537234984) (lf 1368199) (lf 1368199)) (node (lf 132504104607919) (lf 140750776959046) (lf 132504104607919) (lf 132504104607919)) (lf 16980353243) (lf 3162371)) (node (node (lf 14429708439) (lf 8855274923874838855732) (lf 14429708439) (lf 14429708439)) (lf 1126004373065261234) (lf 8121098313) (lf 3211601)) (node (node (lf 122606218076311) (lf 12013830180) (lf 122606218076311) (lf 122606218076311)) (lf 7121298999747529801888) (lf 70926084186193) (lf 1144050653250650179)) (node (node (lf 11879653543) (lf 129752305074196) (lf 11879653543) (lf 11879653543)) (lf 16040730831) (lf 16980598971) (lf 8855473069064303984668))) (node (node (node (lf 1269899) (lf 9297969755648862617644) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 7674584203072756809742) (lf 1482805) (lf 1482805)) (lf 2105567) (lf 3473689)) (node (node (lf 32437673631771) (lf 1080969471201968192) (lf 32437673631771) (lf 32437673631771)) (lf 33538661785629) (lf 110016824881924623630630956) (lf 3514795)) (node (node (lf 12953329823) (lf 15839158380) (lf 12953329823) (lf 12953329823)) (lf 98531217785703672605851654) (lf 1153054011731837136) (lf 756690504137375772)) (node (node (lf 59927477723179) (lf 96767761055776) (lf 59927477723179) (lf 59927477723179)) (lf 981902380739747986) (lf 139105067180253) (lf 9150359766565317345310))) (node (node (node (lf 1812111379) (lf 8855392013067104190508) (lf 1812111379) (lf 1812111379)) (lf 1515671) (lf 15369789605) (lf 3162411)) (node (node (lf 51129505521685) (lf 1144046255204073544) (lf 51129505521685) (lf 51129505521685)) (lf 9298023808193998979228) (lf 9298240007368016167084) (lf 3375481)) (node (node (lf 99517145063587) (lf 990890336124108848) (lf 99517145063587) (lf 99517145063587)) (lf 1695949) (lf 1859763) (lf 9371720694350722990108)) (node (node (lf 61026184060971) (lf 129753378816036) (lf 61026184060971) (lf 61026184060971)) (lf 14967038151) (lf 115457138711704186634616894) (lf 7822194198753371848744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144006672785145896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719405) (lf 108864268189756) (lf 3288719405) (lf 3288719405)) (lf 16846151899) (lf 70926889525313)) (node (node (lf 954848893111279762) (lf 8855392014166615818286) (lf 954848893111279762) (lf 954848893111279762)) (lf 12953526425) (lf 8121098343) (lf 3408193)) (node (node (lf 86440483642843358226989070) (lf 9298276037806919712880) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115691421873) (lf 9372022478413690945710) (lf 1144009971319988270)) (node (node (lf 15503532199) (lf 129751902421006) (lf 15503532199) (lf 15503532199)) (lf 5436465223) (lf 2089207) (lf 963856087936204828))) (node (node (node (lf 13355835527) (lf 9372062974519473537064) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607913) (lf 130855843250256) (lf 132504104607913) (lf 132504104607913)) (lf 1826911) (lf 3293443)) (node (node (lf 1261038683667218452) (lf 9298239976024551850036) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 35738222026797) (lf 1925227) (lf 3391829)) (node (node (lf 122608365592719) (lf 12013928496) (lf 122608365592719) (lf 122608365592719)) (lf 9445602264933327044768) (lf 8657969201) (lf 8855473066865280729112)) (node (node (lf 12416589993) (lf 90170288537626) (lf 12416589993) (lf 12416589993)) (lf 13893165199) (lf 9372081034554964132026) (lf 9298239962830412316700))) (node (node (node (lf 81605370723245044522893318) (lf 8855274919476792344620) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 101716973625493) (lf 7674737325460087685134) (lf 101716973625493) (lf 101716973625493)) (lf 1810593) (lf 3277083)) (node (node (lf 8043492070650799079562) (lf 9298276011418640646208) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115557138605) (lf 110016824881924623227781164) (lf 3260781)) (node (node (lf 864779649745649816) (lf 17181335680) (lf 864779649745649816) (lf 864779649745649816)) (lf 1035945575865442438) (lf 1007733) (lf 8855193845887406506012)) (node (node (lf 59927477723173) (lf 120957017227296) (lf 59927477723173) (lf 59927477723173)) (lf 14832804051) (lf 141304224653501) (lf 810734799177547806))) (node (node (node (lf 14161207443) (lf 9150611975841031946284) (lf 14161207443) (lf 14161207443)) (lf 1466519) (lf 16443547813) (lf 3309867)) (node (node (lf 103914654638235) (lf 9150666041026793046100) (lf 103914654638235) (lf 103914654638235)) (lf 8523341883) (lf 9298240007367613317292) (lf 3187075)) (node (node (lf 125906229436579) (lf 1062958375723958342) (lf 125906229436579) (lf 125906229436579)) (lf 1794255) (lf 8121131061) (lf 9297942725255005323292)) (node (node (lf 91276186993368266130636814) (lf 12616957994) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 14430150809) (lf 140204578824383) (lf 9297933724652820332584)))) (node (node (node (node (lf 1204363) (lf 9298113868637915480104) (lf 1204363) (lf 1204363)) (node (lf 62125695672361) (lf 129754989428796) (lf 62125695672361) (lf 62125695672361)) (lf 9224371956933029675162) (lf 141304359002305)) (node (node (lf 5838675991) (lf 8855473078959908634670) (lf 5838675991) (lf 5838675991)) (lf 1531963) (lf 8121016361) (lf 3293511)) (node (node (lf 88521357615247) (lf 12013649934) (lf 88521357615247) (lf 88521357615247)) (lf 141300197744817) (lf 62129856946257) (lf 1135012668542779456)) (node (node (lf 15503581351) (lf 87970862596116) (lf 15503581351) (lf 15503581351)) (lf 6375989319) (lf 13872528070710259515448) (lf 1116978477548503068))) (node (node (node (lf 1245318) (lf 8486285994806401679404) (lf 1245318) (lf 1245318)) (node (lf 1080969475564880040) (lf 130856648556636) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 12913288357382309134366) (lf 3162383)) (node (node (lf 10805780629) (lf 9298113878533520130106) (lf 10805780629) (lf 10805780629)) (lf 33539064504349) (lf 16040960235) (lf 3277149)) (node (node (lf 8191210140627843104910) (lf 13289021510) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 15302557900) (lf 132507192107185) (lf 711654507863588892)) (node (node (lf 90068884532266470469812234) (lf 108861986488346) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8781650092566125265038) (lf 70926889361469) (lf 9372080982320913285148))) (node (node (node (lf 927837191354310794) (lf 864785691287486508) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9002857885867424759972) (lf 8191291202118238208026) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1153043565163184288) (lf 3490079)) (node (node (lf 1286173) (lf 1135023662652096584) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 139104396091597) (lf 3211631)) (node (node (lf 1017911383462019235) (lf 1112497969141694478) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 745549) (lf 2007251) (lf 6641602571436743295004)) (node (node (lf 130304812916909) (lf 140748226822176) (lf 130304812916909) (lf 130304812916909)) (lf 16443482325) (lf 9445872513900345131228) (lf 8855473070163815612446))) (node (node (node (lf 29139004465171) (lf 9150666019036560490540) (lf 29139004465171) (lf 29139004465171)) (lf 2023591) (lf 131407143526599) (lf 3457327)) (node (node (lf 121508719763613) (lf 9372062998708729348180) (lf 121508719763613) (lf 121508719763613)) (lf 12953575583) (lf 69826572574767) (lf 3416479)) (node (node (lf 125906229502117) (lf 1153051258992459884) (lf 125906229502117) (lf 125906229502117)) (lf 1794187) (lf 16980582645) (lf 7896017197248293535772)) (node (node (lf 131404458762415) (lf 14898937898) (lf 131404458762415) (lf 131404458762415)) (lf 1745049) (lf 9445881521099733975230) (lf 9297942731852075089960)))) (node (node (node (node (lf 1105927) (lf 9150611973642008690728) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 120959567364166) (lf 106114751783085) (lf 106114751783085)) (lf 12839352759550854397980) (lf 17249050817)) (node (node (lf 10268893319) (lf 9298239972726016966702) (lf 10268893319) (lf 10268893319)) (lf 105016045559963) (lf 7584129065) (lf 3260747)) (node (node (lf 122606352326807) (lf 12013748250) (lf 122606352326807) (lf 122606352326807)) (lf 141300197728433) (lf 7584210993) (lf 1080990363735162982)) (node (node (lf 3288670245) (lf 108861583835156) (lf 3288670245) (lf 3288670245)) (lf 6375989263) (lf 8523833403) (lf 9150539909450900865052))) (node (node (node (lf 122891) (lf 6862999537914772619308) (lf 122891) (lf 122891)) (node (lf 1482931) (lf 140752387571806) (lf 1482931) (lf 1482931)) (lf 9371950412022486253726) (lf 3326223)) (node (node (lf 12416458905) (lf 9150666026733141884986) (lf 12416458905) (lf 12416458905)) (lf 35738221977645) (lf 16846282987) (lf 3277151)) (node (node (lf 35736342749213) (lf 14765416540) (lf 35736342749213) (lf 35736342749213)) (lf 15302557900) (lf 141303419347153) (lf 9150296715071022415900)) (node (node (lf 33538393350187) (lf 129752707727386) (lf 33538393350187) (lf 33538393350187)) (lf 5839167571) (lf 114852675792889672121417788) (lf 9150341752166807830558))) (node (node (node (lf 5436219407) (lf 1080958476085690412) (lf 5436219407) (lf 5436219407)) (node (lf 93696104730989123072213014) (lf 8781587024572645507120) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1876069) (lf 3260709)) (node (node (lf 33537051025429) (lf 1080990361923141704) (lf 33537051025429) (lf 33537051025429)) (lf 9298023808194401697964) (lf 139104127590573) (lf 3309935)) (node (node (lf 88255274378863047984037892) (lf 98418102239274) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 745539) (lf 2023635) (lf 8486276978811053899804)) (node (node (lf 129754989961380) (lf 108862657576996) (lf 129754989961380) (lf 129754989961380)) (lf 14832803989) (lf 9445872510601273245884) (lf 9372026940224896368670))) (node (node (node (lf 46732801187861) (lf 9372062976718496792620) (lf 46732801187861) (lf 46732801187861)) (lf 3825639449) (lf 1108016365720846502) (lf 3424567)) (node (node (lf 990895282651873428) (lf 9150621013826612281444) (lf 990895282651873428) (lf 990895282651873428)) (lf 17114325179) (lf 110621361578709332567638062) (lf 3359103)) (node (node (lf 1026919682631049378) (lf 90169483231246) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 7315529805) (lf 16980549845) (lf 7084387479601361141788)) (node (node (lf 855780697969049742) (lf 103365904662576) (lf 855780697969049742) (lf 855780697969049742)) (lf 6376104027) (lf 70927023841401) (lf 8855274917277769089064))))) (node (node (node (node (node (lf 286739) (lf 1080956277062434856) (lf 286739) (lf 286739)) (node (lf 1071961176664227982) (lf 129754184122416) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16846135515) (lf 70927023743041)) (node (node (lf 99516339658901) (lf 1026916379263565870) (lf 99516339658901) (lf 99516339658901)) (lf 12416622745) (lf 8121016421) (lf 3506491)) (node (node (lf 52229017165839) (lf 9372026979807314968678) (lf 52229017165839) (lf 52229017165839)) (lf 1581121) (lf 8855513644349823500462) (lf 1035920282600914984)) (node (node (lf 11342766243) (lf 114358739402766) (lf 11342766243) (lf 11342766243)) (lf 1941709) (lf 991351) (lf 9297996768450533867548))) (node (node (node (lf 1630343) (lf 9298239969427482083368) (lf 1630343) (lf 1630343)) (node (lf 106114751766697) (lf 120960238452816) (lf 106114751766697) (lf 106114751766697)) (lf 16980353237) (lf 3195139)) (node (node (lf 14429642887) (lf 864790089333997620) (lf 14429642887) (lf 14429642887)) (lf 1126004372998078618) (lf 8121098281) (lf 3244369)) (node (node (lf 122606218076303) (lf 16577232932) (lf 122606218076303) (lf 122606218076303)) (lf 9445602264933595545776) (lf 70926084186161) (lf 1144052853146370172)) (node (node (lf 101716705222821) (lf 130851816718356) (lf 101716705222821) (lf 101716705222821)) (lf 14027448463) (lf 17114816747) (lf 9150620974244193681436))) (node (node (node (lf 1171471) (lf 7084387488397454164012) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 936826793187688462) (lf 33538661720085) (lf 33538661720085)) (lf 1826977) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 9150666030031676768320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 68723570810909) (lf 110016382146554406048989228) (lf 3178861)) (node (node (lf 106113677893785) (lf 16577822828) (lf 106113677893785) (lf 106113677893785)) (lf 117661570228358) (lf 1153054011731837104) (lf 7822176177757792567324)) (node (node (lf 33538393350181) (lf 103364830920736) (lf 33538393350181) (lf 33538393350181)) (lf 1744981) (lf 139105067180221) (lf 9371720695450234617886))) (node (node (node (lf 10134659219) (lf 9150539918246993887276) (lf 10134659219) (lf 10134659219)) (lf 2023609) (lf 16443613413) (lf 3195179)) (node (node (lf 51131384602653) (lf 1135043453861691464) (lf 51131384602653) (lf 51131384602653)) (lf 4362592287) (lf 8855504637150434525356) (lf 3424633)) (node (node (lf 125905424130211) (lf 1062947930162167856) (lf 125905424130211) (lf 125905424130211)) (lf 1794253) (lf 9224480056518695862450) (lf 783712101901647900)) (node (node (lf 61026184060943) (lf 130852890460196) (lf 61026184060943) (lf 61026184060943)) (lf 14967038103) (lf 141304358985967) (lf 7895981175048344272936)))) (node (node (node (node (lf 1138823) (lf 8486457129393218813992) (lf 1138823) (lf 1138823)) (node (lf 62125695688749) (lf 114361826410556) (lf 62125695688749) (lf 62125695688749)) (lf 14967070875) (lf 70926621089857)) (node (node (lf 954862087250813074) (lf 9150539919346505515054) (lf 954862087250813074) (lf 954862087250813074)) (lf 16711688377) (lf 7584145481) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 9372063014101892137072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691421857) (lf 1974385) (lf 1144013269854871604)) (node (node (lf 11745419427) (lf 130851414065166) (lf 11745419427) (lf 11745419427)) (lf 6376005711) (lf 2023655) (lf 1026906483658915868))) (node (node (node (lf 13356032135) (lf 9372080988917983051816) (lf 13356032135) (lf 13356032135)) (node (lf 864788446912544936) (lf 140751448047696) (lf 864788446912544936) (lf 864788446912544936)) (lf 69825364418591) (lf 3318163)) (node (node (lf 1261038684137005078) (lf 9372026952319524274228) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 35738222026781) (lf 7449976939) (lf 3424597)) (node (node (lf 7010483411371519295630) (lf 16577331248) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9445602263833815416992) (lf 7583965233) (lf 9298239960631389061144)) (node (node (lf 828759099802173604) (lf 10335109146) (lf 828759099802173604) (lf 828759099802173604)) (lf 16040845519) (lf 2072701) (lf 9372026939125384740892))) (node (node (node (lf 783713206178758790) (lf 9150422824656682041388) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 8191246159524894654478) (lf 103915996881045) (lf 103915996881045)) (lf 2105553) (lf 3293467)) (node (node (lf 8043618172539944263818) (lf 9372062987713613070400) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115557138589) (lf 139104396091621) (lf 3309933)) (node (node (lf 2885984291) (lf 17181892736) (lf 2885984291) (lf 2885984291)) (lf 5436416071) (lf 2023669) (lf 9150341751067296202780)) (node (node (lf 11068532865974057410596) (lf 122056528871456) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 1745107) (lf 139104664527069) (lf 8855392005370522796062))) (node (node (node (lf 14161240211) (lf 8855473077860397006892) (lf 14161240211) (lf 14161240211)) (lf 1564839) (lf 1099008066820260004) (lf 3326251)) (node (node (lf 103914386186389) (lf 9298239993616737894484) (lf 103914386186389) (lf 103914386186389)) (lf 8523341871) (lf 1957999) (lf 3219847)) (node (node (lf 99517413531813) (lf 1062963873282097232) (lf 99517413531813) (lf 99517413531813)) (lf 1925327) (lf 8389566549) (lf 6862999529118679597084)) (node (node (lf 97318524477583) (lf 13288128554) (lf 97318524477583) (lf 97318524477583)) (lf 2040023) (lf 140203773386943) (lf 9371720700947792756776)))) (node (node (node (node (lf 1335443) (lf 9371900844932887904296) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 130854501072956) (lf 4362477613) (lf 4362477613)) (lf 1810525) (lf 141304358904001)) (node (node (lf 5838725143) (lf 9150620984139798331438) (lf 5838725143) (lf 5838725143)) (lf 33539064422427) (lf 6912811049) (lf 3457353)) (node (node (lf 105014166282395) (lf 16577052686) (lf 105014166282395) (lf 105014166282395)) (lf 106115557171377) (lf 62129856946225) (lf 1144019866924638272)) (node (node (lf 15503515783) (lf 9932455956) (lf 15503515783) (lf 15503515783)) (lf 7449731143) (lf 1153058410315284664) (lf 1134992876326420508))) (node (node (node (lf 1376390) (lf 8855220876281263800364) (lf 1376390) (lf 1376390)) (node (lf 1080969475564863656) (lf 140752253354076) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 17114587355) (lf 3211535)) (node (node (lf 10805780629) (lf 9150611983537613340730) (lf 10805780629) (lf 10805780629)) (lf 68723570860085) (lf 15906726115) (lf 3293533)) (node (node (lf 8191210140627843072142) (lf 16577511494) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1736908) (lf 141303419363537) (lf 7895918118056491204636)) (node (node (lf 90068884532267569981440010) (lf 114359544709146) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1712209) (lf 68726792364093) (lf 6346436652957855711262))) (node (node (node (lf 7600842271574514024582) (lf 8855301941074556616748) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857885867424759956) (lf 990888681219162154) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15504023779) (lf 3178789)) (node (node (lf 18143888236565) (lf 1035953265466703944) (lf 18143888236565) (lf 18143888236565)) (lf 139100905971869) (lf 139104396091565) (lf 3244399)) (node (node (lf 1351717) (lf 1062947927880466446) (lf 1351717) (lf 1351717)) (lf 876621) (lf 2007219) (lf 6862963500321660567580)) (node (node (lf 130304812884133) (lf 11006197796) (lf 130304812884133) (lf 130304812884133)) (lf 14832803989) (lf 9445872513900345131196) (lf 9298194927933650157598))) (node (node (node (lf 46732801122323) (lf 9298239971626505338924) (lf 46732801122323) (lf 46732801122323)) (lf 2023575) (lf 131407143526567) (lf 3391797)) (node (node (lf 846764701413228692) (lf 9372081013107238862932) (lf 846764701413228692) (lf 846764701413228692)) (lf 17114341567) (lf 69826438291503) (lf 3441021)) (node (node (lf 810742502202319010) (lf 81373390077966) (lf 810742502202319010) (lf 810742502202319010)) (lf 1053962173398220938) (lf 16712114405) (lf 8486313007608072929308)) (node (node (lf 131403519221903) (lf 15838576682) (lf 131403519221903) (lf 131403519221903)) (lf 2039961) (lf 9445881518900173848766) (lf 837761894499958824)))) (node (node (node (node (lf 4764852231) (lf 8855473075661373751336) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849709) (lf 122059079008326) (lf 132503030849709) (lf 132503030849709)) (lf 12839492372788973043740) (lf 17249018097)) (node (node (lf 10671546515) (lf 9298276001523035996206) (lf 10671546515) (lf 10671546515)) (lf 138001528627387) (lf 8121000009) (lf 3293515)) (node (node (lf 105014166282383) (lf 16577151002) (lf 105014166282383) (lf 105014166282383)) (lf 106115288670369) (lf 70926084202577) (lf 1117024658312331376)) (node (node (lf 10920724719606218145828) (lf 114359142055956) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7449731087) (lf 17114833147) (lf 9298113862040845713436))) (node (node (node (lf 221195) (lf 7084360466799689891884) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 130857722298476) (lf 1532083) (lf 1532083)) (lf 1827037) (lf 3375377)) (node (node (lf 1319065) (lf 9298239979323086733370) (lf 1319065) (lf 1319065)) (lf 35738221977629) (lf 1941613) (lf 3293535)) (node (node (lf 2214846489) (lf 16577691740) (lf 2214846489) (lf 2214846489)) (lf 1630279) (lf 141303419347121) (lf 6346436651858344083484)) (node (node (lf 59926672416811) (lf 130852219371546) (lf 59926672416811) (lf 59926672416811)) (lf 14295916691) (lf 114852565098911132447113276) (lf 774706002158518302))) (node (node (node (lf 5436219425) (lf 1135001672419442732) (lf 5436219425) (lf 5436219425)) (node (lf 1515699) (lf 8191291226307494019142) (lf 1515699) (lf 1515699)) (lf 7315693605) (lf 3309861)) (node (node (lf 51129237069845) (lf 1117019159478976584) (lf 51129237069845) (lf 51129237069845)) (lf 9298023808194401697948) (lf 130307497500845) (lf 3342703)) (node (node (lf 88255274414894044026257412) (lf 129754385449002) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 876611) (lf 2023603) (lf 8855211860285916020764)) (node (node (lf 1062952877965025444) (lf 114360215797796) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1761367) (lf 2089087) (lf 9372080983420424912926))) (node (node (node (lf 83418980840616371454885892) (lf 9372080991117006307372) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8120639529) (lf 1108012517094375590) (lf 3359035)) (node (node (lf 990895282853224596) (lf 9150666049822886068324) (lf 990895282853224596) (lf 990895282853224596)) (lf 12819226783) (lf 132507192058063) (lf 3383707)) (node (node (lf 1026919682631073957) (lf 9529802766) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 7315628109) (lf 16980549813) (lf 837755297430192156)) (node (node (lf 1071961176731410598) (lf 108863462883376) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6241869851) (lf 70927023841393) (lf 9150422822457658785832))))))
set_option maxRecDepth 524288 in
private def p16614 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b8629a81a904622b9c11b81f114e61b82581c3fd083929ce05e8a7296030e1c23384eb0afa0cf257fc3db066d2bf62be85d895f70e1c235833895f3009c01a4af78d9e18b257ac06501be031a051c09f01460062537c04d14de06ca579c37f0b62149c2664af1802200d2577c14f036529fe1d78a7e95db16042374ae988ba0f1c19e4acb804e0062561c3ed068d18c6258814f0c621a8255dc0bf007505660ac81b295670f1c19b4a8595ca00ca0acc66f0d4101fe03f81590c6129f60f581b28e071a243814a6d81d62aea232c46508da159a058c0b10349299636084fa8e3f009c01b46ff80ca032237ac47306891bce1a284fb0d2b1b0434a46ef835208da376c1a900651ba603480cc86270c4c57446e383ee2a1a370cae900651b4e1d583468d730ecc02a41a5834a06b413c4113808a044a052c02101490d6e1d9835a87cb00fc55943a987520f920dac041036906de02081b68bcb010453e45958b0e16522c4c5890bc9178e2c485e2819300fc064434586620d12357c48714c9031e01f80c6809b00f4026434386620d0a347c23f15951a26347868884bb1ba412e468b8dd21aba318c68b0c6119be345866e8cc31a2c33046518d16194231ec68b0c791a6637786988c4f1bbc31346598dde1962338c6e10ce11a5e37086968d3f1bd437946818dea1a02329c6ff0ca518a637186288d271b8c349467b8dda19ea312c6ed0c491a7637686d28d371bb435c43638d3a0d8a34cc69b06c519f634f83628cf71a641b1425d8cfa0972315c67b04b90036315800c8c4f189c00646318c620032316c62d001918a6314800c8c4b189400642ef85de1c7a463c045118d299e2c78a848903163c24040cf808a033a065c0450195034602280d081a70114069404f8086013a531c04314cd015e02180568be316342f842a7847e0a9a2fcc58d0bf117ce2c685f2819b011406645f78b1a17da038c24300e1095e11e825688ff163c23f44838b1e120a23dc58f08f51b762c78a6288fb163c23e415584820552028c04300a11b6e0218a6c87d316441f440538766014a2afc55f15851af636c84078db61af2202c40708091b0636086dc870b0e141e9833c89fb178427e4aeb870a0f4c19b4ae3816a2b8a574c31f15cb008c5724ae7862607d411a4ae5804a09e2571cadf01192b8625784fc95bf00440194add8b6e1082029c043005607e40294405880a159a324c6ef0c912b6e1c0833695b3271c4d980db14212b5e0df89ec958f16a42fa45e983b621da1adc5e903f614221acc35901b2039c4dc4359939a03844d5435386b60d641a985b7158d0a9611f82a4851b0a340194ac7958e1322362c01302f11956362865495ab11742634ad3883a2b4635986a48d931b2437786a48c831bbc3204acf897a12ec2b3405580860152356c17b049a09e2321c6430d592b3605e81ab00752b2e2d282a48ccb19943634ac9816a00d2359c6ef0d652b1e366866d08412b16021802100a12b0e135856508f9193636d864c958302dc55fc3db01192af605b83db157701a40464ab98d9e1ada391c243048200621eec38507ba0cda08dc11b023e09e2367c6c10d9d19e62c682fd0cf117d62c685f48e3f16642c485ff09ea178a389c23d010e0a1c12b46e78dce1c4c391860d0e3d1a863508362956f1bbc364461785ee185c196429b8476031414d4ab584760a6a37ec6ff0df92ace200810b018d2ac634886c6955f02ec01a467f8dfe19fa556c18903fa09840d7468d8d1a0fd400780348d1b0dac19b430b8d1a0c2a555c43d08a92aa603c80ab815608e208ec58b02390f361e68566954f003c552c0bf00690a4e2c5829302392a8e180850695430c9c13781ae8b2f162c1498596952f162c2cb47218afe0962124c0dd01d226e211cc23904911c562c6859f0be11c4611e82d1050615fc12b46eb8b1e2a5a373c6e70c16182438846e78e42183c38a46638dd21b9a151c57b0bb1096e11e825a84e3011411f82a2826b198c37086ea826304c41388134953f037c4d54a9d8afe176254dc99f132a016c4bb42a385e20a8a54cc58b0af20a242cb40ab953202aa321c6f50c852a6633b8642952f115c23f46778dea19da33cc5ab0be918ce319867904b904762ba859681530f8408e80a8952b160c12c4a93817e00e2548c99501b6268212ac23d04a9096611e8258951f02ec01c4a8d93b227ac0e18a0685330ba40d8859b040708ec14c4201840209bc101419982a20662463c4090199044e08b811301a2177611f82a50ab209e2129c23d04a5176e2ee85510bb50cbe11f82a286570cbc130832a8c03231c4868601121d2a2e190831504f10f961f28346951309bc193467384ba19cc374867c8ceb1b8433a4481831a1202543c04300a52a160ca845708f90296021805100a600dc01a80a505fe0a4453441b3808206ca332c6ed0cc91ad614183288cdb1b6c35a462f8c5e19b2541c4b506ed197e360865e9503102c2b346678dde199a537ca6f0ccd29fe207837694fb12cc0f281b294f70a440d746918dda1a4253cc013006d29de0d4803694eb0e941dd46358dda18d2539c0b104f1191e376864694e31924537c6ef0c6d196e371865a94db0e9c0294a6b88be131a534c58f031a09e2533c3b300ad12162428903093a2082242c48509162092532c48509122382531c18d08f9) (q (ReplayFast.packedGroup 6 0x1c8a02ac1f300aa0bd4119412b805204aa093c12714c6004406942e586360b92016c58f0b2200b41a640a58042010c39180a4975f07545d74b31829e2cc25e9c36517a52f861c8851b07712d061fe84b3168129561ff83fd14a92f7e11e823f05c52f76121823f01a12f6e1d88bd9824e01425ebc1ab00652c262098b088497092c0bf4b918b06095227ec2dd01da0a9a1cdc39b09f92dae23985190bc2241a33cc24f02fd058600d816085871c5433c42af85860aba309c38f0c25002e1c88b6a8013002c0044805972220122c4c2ed0b112df61768b7c878b102c1e2457f85a215fa266c28709992f562bb859697a70dbc2744bd1896606d25d7c389175d2f3e18d823687430e841dd443187fa10c25e6c3a117852b2608080d286bb2b2405a80eb01620c4c1ae4aa39546140a5e5c4570db9045e076829d022e032a058cbcb006a02c401b4bcb804a008c53981a500752f0e1c18bc2979300845524bc787420d1a334c65b0cd12f160408018884b10941bb4b3381ae2cca53ac53b14e90e5619883fd072a19ea5b2c40f16c92f0e2a083ba96230e1c5884bc187fa2d021a2c34f06892efe29d838114e9142e176859d04061c0c2f145058a160dbc2824bbd80d2032a33cc5f70cf20bdc17045bb8b3616ea56cc0df14650d661ac8ad8977716140448b3c815f02540574bb98cc6165232fc65f0c5915fe141857f04a903de04380f695ef12c40a78af7098d2ede0d48178976b0c042fb4631803618c22c4c59d0b1120f629a883c97670a142c1817304b12ec617a832885130a2412b453f8a7e17342744baf8ba613a25c1c2ff170529c608583e514e22e2a148c29104f117960a785e484a70a1c1294b8786f62e1a5d6c01f06892b46568842096bf2d7c1dc4ba989f619bc36f46db8742193e013834888f7115c23d435f80421b6a1aec117029900261ae800906be2ea414b864f175718bc0da4ba9852e03840644b9f850a094a5c9c1a302a205da5b4c46908c6159a56ec36716d1228e07383fd06fe2b72423c6c9098d15f62b58594884f109c2be85d4907f10ec18185f69013063401b437582a20dd4012801885870b0c16282b911451d5e3ab82af0eaa0aac3ac42af8eae0abc15a883e900b2e4c404848d100920f60e98b708eaf1d5c41e82bf108d216648e894102162452428c9db029e27b2422cb9f10b221141558850973f2e7c42382b7107d2e7e15882c1107913360448b9e898b027404c801886af13141ab84cc974f245c02e893a97432e844964161833a091c0b04ba580ba25f25d1c53116e12e8649c805d122902860508018973f161412c4b9d92ee01744cf4b9b940e263402e8a2a8d3f16645bc85bb0d3e1c025c5c01f07320132401cb8b10052e6624a87a4972f125445c4b958cfe1bc25c9c4a70922237a5c8c48f094a12a44104b8f86e60db45c6c58f0b1a140a5a9c091011a08f45a94b8b97162e34254849b10392e365c58825094623fa5c5c4a50956127c40d480390062e2c46c84a111c12e2e24e84a711b5200e40388090932200a5c4c027068d2e1e1fe838f0d312d2e0208b4a970b00d401b818914f52e0e01a803703122d0a5c0c5e108652bd618d82328dc70ffc57a44ed80421b8a272c4e506d213b25bfc19508f9063e00c8723031e09e22d1c5a10b460dda309c3fd06f619f22cfc59f0c2617525bec59d15692dee2b784190b752de62cc85e296ef009c1a383f100692dd61c0833896e72dcc4048805090e200a5b9cb730942125446b4b7391be122c46d4b71896a13a25b7c59f0be92db61fe84208807100c1d7837696d7147c1dc44ad895a16bc2744b6986e6139a1b1c36316cf19b420d4b6581d604643744b6383a608da5b0c14f0c4d0c8e191823696bf19ec351463180ca0ffc31846d183860df429184b108be131c0ae86618cc21b421c2c46b07092d7623581d3067a12dc273415d829e05725adc3b90d261a9a5acc3ff0d312c160328b0496af103c09b4b55896a14225a6c58316992d4e033827894cb299433e412b825601425a8c40d08162d125a7c4b10cf52d360ba8254969712c434c4b49896206ca052c3ad004e02921d4c0270751108e2d88422966701945994b478d3e16e2537c1eb14dd10462098411168b118423385668c771b0431d400d8c9a003259bc38706720cdc23084b7166e2b9a5a1c0c1016609e25a0c39b0cf502961a380a506912cfe0fc81fb04f12cf60608256967704ac09682789673008453b4b3788260dda59ac16d00312cce0828401018d2cc625981b2965b00a401582788b570e1c59642fd85fa16ac15243e1870e2bfa05cc0b915c90f161f083c4965f12d453fc04514fd2cb623586f496570a2c0d74b2980262c82593c1650031048609083b11589046e1d9805302362b12371c3b30dc52c9626784dd046d2c8e2c28254964305dc0bc846904ad2c7e1c3846b03a606a419e817f02f216140098033016a02f412b4a7d8966053c53e4b1d893e1d3a58dc38706ed0f8e1f183c49633005c0bc4b098822159a2e7c5cf080a0dda37ac4b503a62c221a2c3970de9000e0018344962f0e2458ac5cb09c52c4e05f8af88dc3074c3704b1188d60cf22fcc2fd0b5617e2587c45708f92c361b2836f09cd2c2e25a8b098a6a139a583c64d06c52c1620086a10ca2031a25bc4b9096e2b9e1e783d90acd) (ReplayFast.packedGroup 6 0x2f125d6c55105492d1e501805d131117760a885dc83172cd45c841878316061a32fc59b05da2de42858701037e2d1a0aec14f0cbe0572211c37f084512f625e837685230ecc0108053006a00dc17f809b05212e1e4e3805b1305061e0c380188b4f169c2f84a8383120812339c67303d929be02183b315051f7e2598a6e88b311640aa47cb8fb61f2c27a87de96bb124440e481b96ba2e1c40d8487103d2e1e250849511f52d76253848d0932206258dcab706ad2b1625a83af1635232e1c38336822b045456241f38dc607cc21841ef803e07ba2e0c03b006e00945a145bd8b3616e45ca8ab48a9b16f42a685c08c170bd40a281368b5b0db41b785ac885f1f1443e842f10d5180642c86010c16232a1a5c02715f200dc1f68bcb06952cde013803890b3177c42c463186fe18c2599c37d17fd0eb61bd83ac8bcb06ec2f2443785da10da4b7c0b512dd2bde0208af69013065c404415980820562576c38716b92b0e2d3837694db0fc421e4973816e0f6c536496186622fca4acc33906760d94561491d866e0eac5618af88e431c841704695975a1a54466c51108e612bc1cb84fa9157004401b48a78c161804306c60b0c19216645386010c162162453c6030c0e17fc466460d8c1a244a305c60f0c0a182a42cc6030bfa2322305c60b12211df6110828b17e90be6130830f05f2302235ec3db15b510d621a86bd09f11d5e2098b328d53011459b466f804e0d245e5803688b717345d142bd86722bb419b42af8322116c23f42ad88d62dd204ec757055e02743b782ad0ee1027615e82b30ef9026e04d809d00a11946508899b01be26ca21cc6110a050bfe54382ff00a110de2ce820285c710e421b8376800f1944337800681eb02d425f86610ac6155c11f823d06362e1c0e880f50baa0b7205ac945016a08cc48a40b58cc22f94119823f047a0e4c05a82e3063607545ed893d05ba256406a80f101da0dec2d7894d1232247429583ff08421ac433686470d521b8c1dc8859069e0ea449a40b58cc22f944b0838704d609a412f826d047a24c44b98c05123e01145658935069e022c48c824715760cdc42082270452114c1f988a71152253430788aa811708f412180b5011530165f28961126209a412f826d04d630641c38297180a2bfc48c4c05818624c411f823d00e6091c06e876f15d603f25f2c233076e2e825edc23f047a0c6c0ea82da85c707541714bd183d62572201c4b50712100a5c3c23f047a0c6c0e882da92c32d244924959847e08f40ea8b8692a306ec60c42e3847e08f42e980f505c5078e0f181e503ce25420f1c95903c62582120c1d7048119863308bd1122a016c4904bd1805a24b25d4c14f003630725c3c5cd05b92d260e98b388483090411e846b02f92ce60d48c0a959709041218aca856f1e2c15b877c966701a41508be488570db421546138d9e184a583c37b170e1a941d6406f80de0f12005c37b001510060828b330802305236bc1c1052e2f42318c5b1180913b658386e283df0dfc0208630805b2ce40164003895e0e5c27d86d50dae199c3498003169100b60f7802d09da252a016c02103de15742ad827504ee010c5d4802d12862f6c0aa8019155e01c2016c02d126e308c610892a98470dec575893e984312cc020834f0a360cc41d686a515d62e1c49f4ba9975224ec0f74ba983de156c2a783a716ea2f0c2374b3188e61272391c1c30e45211e1b283368e4712c422f8523108e0ee20f7c02100861c8c0f746c380361b420f7c1ef004230820f9c6510d8507be01081ef03e6307a24ec4b317522cc20adc49d02b530865438365006a0fd419b4c1f968600d25e8c14f17a13076123815e82570ec40954c1b889228ca48fc91f123a09e260cc92b125209e260bc5190735305632486bb086525ce49481c1126125c6129803a8ec725c44b982788eb314ac1dc475581a6033407682a4865f1d5419787568eab1d5406887590d1e0b043b14b578f261e442468794900f201447088dd092a201a0d3cb5701a106860d381a104f12f1e0138bc6840f091c3b941b5831e064c13c411384c6098410340c982260332003c0c9000e06d2609c5b516d903ae1b9842a811703ac0454c118ba60e2427540b9806e02e401d4c0f85ee14225fdc1f117f530361868ae4981708f4120817697f707d413c46ad97d2004c01486ac95172a2c11a4677847a2fea185c67706153026170872105b519ee1ce867a980f004c01a434b804e0d2a602c4af0a26130a571c36d06ce0eea079c0f315c50f5618d83d49807009c53b4c0183522aea5ffc4af0a2a131a1eac1d1046d0f361ea83cc823716c421040bd804202f408d4127881e049a165c2f105961a3a5fec15300312fee1418278809f00840274a65895e29925fccab906ad2f5e12680908d931b241dc4b4f80822d3a05ec0bd17ad2fde364835697eb0bcc1934bf3895e0e5c33d4bf18c460caa5f7c2f70bed0f461e8806b07892fb625881bf09912d060208b4097d72d0c0194b05807e2c125f4c23d048205ea1a6c47306992f9e0d581a304f12f9607780d095df12c40e18aee97c72b3c28643ad871e0ee21a6c4b3069900b61d6802c94c716cc264466180be2482265c661099507ee35b86cf15e504b60fd812d14c52f661d8802117b118ae02f89fe8b231a04315434d83ca13ea119c0430042))) (q (q (ReplayFast.packedGroup 6 0x129c48847a1810e0b4415482ed0b3a0a6c5be85890bc6030c21681430f961f6c43684f10fad12a62a687450c46021c2fd817505a21b941b9890d0952239a3ccc27f0b2915363a28623010e0fd40ba82d10a9a23bc25388f28f03167433f86fd05362df42c487810fa515363a2862307ea05d404382c90a9a22cc25388b08a9b1d1426686190c4617ec1fa8175010e0aa42cd82a511da23d4260854d0de219fc37e829b16fa16243c087d0854b021c2fd82a904fe15a415285ba8e8b1e5430c86230bf60fd40ba808705920b4415487451026205c40887f9102a0bb42b4869f09e213d4407886d0fe11e562668087063a02240b9847d889611f23a2c08702ea0b2416882a90e891e3e5be85890f03030c21681428e8b186431185fb088a1e043a280c3018a050c3dd87bd094a1ee23c0c7f70ffe12943fe47458e8a20b440684a510511d165be859d0d121bec5bd882b1016129441344cd8c32188c04385fb02960fd40ba8089059a0b3c16482d1055202ec5d9844b099a0efc06187450fca1fb43f187810fdd1d163a28867094e21923a2c3bf01861d14426887710f21e063848b9516f91d161df80c30e921c243a284a7109d1d2643d84ab10bd1c262b787088e8b1bc433f84a716fa21f2266c7610ebe129c39f447d93c2280c0dd89f282eb02ec0ba442b85ee17d20c7c2f30326063a0bac08902ea021a1dfc7451372268406b89cc82eb2ecc2c5823d0b820c4454c40898676133404382cd0d5e02fc04382cd0676133424582cf01120b2421587490cee0bd41df833906ce05d423e43bf877e03da3a4cb7507c51d163a28a9f13291d1607280db13251cf606f89b08bbb2a340e485dc8e3b06c452b4709816e2dec2cc88528d5f06a421546218b360a6c5ca80b68c3b0bb4278869e8c1720e443688708bbb06fc4eb448f8b1e19dc3468270825f0bd4247812e8afb016c4be4517810e093c1388677061a2a3224dc2f50c16123e016832c8917068c357447d86d600c45934155849e05545e2442b8d8a00da1f1c923125e017c49d434794da115215dc9cd144e016c4c44175819e01c2043c28702ea021c13780bf06490a6e175829a854b2ee437b40b7857616ea043c2870856021c2aa8175016e03de14381af006205943468018816f05d41a380b681b3036415287a281b303643a484870e95036624a84a10f4102de04380f70aaa036405b82730e122eec14388030b062e440c5823d02e6094c375845707c611f2215c579116d051e2b5856f0f6103de0a380f686e709fc2be425584aa10aa12bc73d00961daa12ac25509462c7212ac7a309561d22043c0b705ea05d412a825706e6021c067425782ea095c043c1470656112c043448388fe126a215c5dd0f1d095e12b8175068f052c5f842578e12095405b82f5019e0db40658011050e2ef412b85830af2154c0c5850907e20d1a06cc0b705ea1c240c5817504aa0a1c06a814b0656188c31080d9177a032c067825707e200441b683730aa6160c2848347868e120c245848e81b305d40a5832b0c3a188c384818b17760a1c06a835901d6076c28480d9162e2d341c484e883b70d9421540d983b6235c38e8517135e03644e14517838a1d144df851713611d160e280d9138a145c4e9471d93fa2b5c4f68a170a2f145c0f288368e272d1c51340b7850e05d405b470982ea0a1c17980b7864a02dc33b414382860bd4099419385e6064c33b4555850e02042aa41a78286069a24cc4990c1217f43d74707931e016c4e946af82a205e2328c7450ca10da641089f081d70da407546038f3217f43ca40b9834a02e224cc7ad0f62180c3da417587ee05d2246c81b100e201424984ab103d094e12983dd0e9612343a643dd894e2e62129c74f0f5612443d341a785ea069a0bac1750b060a1c45b421d8efe124c3c0419f95b60cdc1ee836506ce2aaa0c5c58d05ee19da0bac1750456094c24c881882eb094c24c818b046205d4401413584fe067c09a859483171abc24c825304aa0a1c10e82f3044a21b4242858304ae1c4c040818b032619dc38384a7092a22e4437881d0f491c1e383848d0e961fa440e87fa8e0f1d343fe881d0fd5062e38e818b091a1c2459a418b8e0e062a38ec4a7092a1c740c546af89321abc112886d104a1212436c2f30b1e065433b48258d5e089424c8287047a206c2c78bfb14cd206e40388051206125c41241a7834e04ba357c28704aa1abc40d88df10da160c45bc0bb04ad21b645b889310da06c446e48df8932094c0ba88de9037126412987130b06206a46fc22b100523763d182b913d9207615c8932816f153c05b82568d5f207424cc1a904a50f8e1d5850906e60f8c567448b8d5e122c46f849911b9021e04380fe91fb274447dca2b11b7016c4c648d7942a26f406c89d09043270c02d897e903b1174129881b900608ac40cc6c514ed1d16124899301c226822eec74509421e5224dc49b16e5155612b855500e1126e24d84890946127c410449b8936124c24b881c8937206425588fc891f126c24788fb094a23f2247c493091e23fa24dc8db11ae123446c448b8936127c48142538176094a152c7a709161d3a0d3c1a7019509c60c882a484ab0a1c1788271175a0952242c81b090a23fc5ae88fc854b065c5e2427185e20a1c11e82a50ab22b94138828705e20a942a882570bba) (ReplayFast.packedGroup 6 0x1efa0aac14b055221e43e382f5065a089441d82e9156a04be061812e8287166c2fe814316f504d6018814b07ea05d404382cd05920b4415487e510ce212c13f859b039e21a42fe8155026a2df406d89d4826b04d434141cf87ea021c16482cd109608ec0ba88670b0e00c4154828703160fc40c7818110c61f04175829b012e16420aac3f5010e0b24166884b02ea219c2b482d1016e050e37b81358cc6042207bc3f502ea021c1668155050e021c15482c9059a05d41fa8031026a03dc2b78143031e073c30484a704071f8c31087b6839f15bc0ba8087059a0b24154884f0b361f1414d86890df602dc29085be831f052c21d849a828715bc0ba8087059a0b241548143109e21f42ff82ed0d3e13d4278860a8287182438486f10cfe1bf425387ef0fc616643c7829b0f6d04d60ba8087059a0b443f684a710f503de20c81548063063c0e780f7006210640a18619010e0c742fd814b07ea05d416682c9055205542608203041604d43fc84a7116504d6107856911ea04d45be88eb0d0221b438082ef111d083e2de82ed11ea129c40b420b81b62712101c215041e204c40b87f90fe215a4436865f09e2203a0aac7e5094e219a09ac2ed09e22df43818b788063021c18883f501120b4409a871b040620545d98081030e19dc2ad803102a9080e04382a905a20fd42fd80f7026a0b2445a861911ee1e043728175021223ca09ac143010e05d416482d1026a230c0c784a71001063e044818581762eca09ac1430c32188c0438311063a17ec0ba82d10406244c2b5818f0cee163c48580bb02ea021c1688913059a21fc0448287152a2ecc0ab882f042a061409a418f82ea021c16889130112063c5d984a7105d063e13a808705a21c9c166887f050e02041388187031e242c4178505114213cc10a81b114b1080e0a180f7039e1864311808706220c742fd814b05520bb42ce82030dca082c2f187010d022df406d821d124619dc1b981890a0a274a1b9c623054b05d4246421d81ee073c06f8417010e0c440a5848f1521082e0ba808705a213d4278820b06e6227c43689088417021c16682d1050e082c44c8823031219dc4398219125d082e11e886d14d21fd2101c67f0dfa1e820a1c0f7039e186431185fb07ea05d404382c905a20aa410582030dca19fc37e8143083224443d088be828723c4458859d16fa162414d80c3085a050c3e7420b921a1064476420381ee073c30c8623010e0c442fd83f5059a0b2416882a9050e08f4101820b10da087420c88e90926234a10ec623120a124c471420b843a106443b8827113a244445f8a690362082c482421d90ca204444688f1116229a40d888e9041713dc2854203810e0b441fa85fb021309fc2ca856b0ad212ac46a40f78c32188c0438311063a17ec0ba82cd059e0b2416882a9050e08f4105821d0f561d7c3d687af0ad2166c08486e501ee1da40d8850b09ee1e9453487990e9903de04382cf063a188c0ba821d0f56022443683dd0e9a2ecc0c4808101ed04261768587047619fc37e820316fa16242f18769018610b4277814303fe1cec0c0818902121d3413f8632843b08f41438087059e0b340ba83110c460a943b084a7043a1cfa152c2a5047a0a1c04382a905a20b24167817507ea17ec18886230c32082c21b87b10f6a112c372847d0ea20876534821c88971674176867f0dfa080c2f1876d09e221b43d444378b3613042dc81470ad21e72152c23d050e021c15482c9059e0b340ba83110c46082c37b86f10cc619fc21b819b089611f42cd84a704060a943b5447d810e17ec1fa8175059e0b443d883730f3d112e2538760886f1bc437e823d050e021c16882c9059e0b340ba85fb0622188c30c820b089610dc3b2873f05da2de453484f10eb9112e3a887b514d20bb42ce85e309e21ea221bc6f10dfa19fc11e8287010e0aa416482cf02ea17ec18886230c32082c21b8753049e0bb45bc886d09e21d2a21bc6f10dfa08f4143808705920b3c0ba85fb0622188c30c820b14d208743d387b305da13c45bc421d894a2d5a105c7830f0a129c3a18a690439073e3118175010e0b3c1648795039e082c3c18785094e1d0a105c1cf0f2a133430c8623010e0c742fd83f502ea0b3c16882a904161a0434487010df610dc436844b08fa12443a9875105de1d02248c4a7042a1c743b5447d8f561e6c3d6856b0b7510de0e787950c4605d404382cf04a5082e0e78795099a188c0ba8087059e0b44154820b0f5a166c1018769054b21b4129420b8f2a021c188823d0416163c2e0424f8ea610dc3a0420b839e1e5430c85fb07ea05d404382cf05a20aa4105874f0e961d1c3a987510ad61872105c1cf0c3217ec1fa8175010e0b3c16882a90416051c3ce82a50f3d082e25387a70f6218743d941cf899a021c18e85fb05521d142a684a90ade082c2cd85bb0dee1bc437c86630cfe1bf4338829b0922085426081cf049e11f2248c6190c4617ec0ba8087055212443ec878f121d12462fd8798840706c41748202886f06c421b41cf899a021c04482a9050e2a540ab81ce84171d142668623010e0c740ba82c9092221b42258a03042a082c44044918f4622ec24888bc8f47129c5cb44a98e8a188c043817505920b4425488bf094e230a254c7450c32188c2fd84a90cfe1bf43d08175010e0b4430c89130c46)) (q (ReplayFast.packedGroup 6 0x4dc06980f881d703d449a80b5097e03aa07ac0f5016a12fc06585650aae24942378523069e117c46c40f59802198206bc859114e2342065c26b04d2097c13680f51832251406580d7037e24b207ac0d701ee24a40de80f5126103de065892c81eb03d4120892481eb032c06b826b04d2097c13689511259032e06b80cb0a8203d407b894481eb035c0dc8b391249032e07a84bf019503d607a892501ae25bc07bc1c3125103d606b81b91671035e07a802d01ea15942ab810f0a82035c59c810881af043c06b80f50abe1b6c12f85570a862a5c13485630be6150407b821f045604bc4ab897512da11cc09d81eb12bd04ee441889b0c0a225a097c0f5021e04bc2a085570aca11bc2a180d70abe1b6c114825f152e09ac241412f81ea08a408785430a822fa422e812e821f043c49c413583d62cc2097c25f0aae2a5c134856301ae17cc2af80f701ea09ac1368915129a04bc6058223045a30640f588311076181441c412f81ee0e7c4a682690ac6035c2f980f50a1e155c135825f04da087c11481d10bae306449881eb0b6604ec44f84950fe9043e05a84bf01ee03d408780eb122a24d422f810d15622cca087c66118022492086c01f068903de06b894881eb035c07a826901ee09ac0ff835e81ef035c09780d701ee04344a9810f04d609a410280f50a1e04d209dc4af09f6226c44b86d50bfa2c6a09ac96912ce12bc2af86db12c604d434a88cd0fe6128c36a8aeb156e25941bf84c6821b03dc4a980d712d20e7c08780f50a1e157c097895d021a256c5f484d3181504364b4849d0db604d207bc26b04d2035c10280f50aae097c136813b03c603dc0a187630a7a2a5c086414381ee035c07a810f02761b6c0f1826b04d2081449a855704be11cc3f98835128a14f42698a971122128444b40f781ae03d409d86db03c625242878143095e2dd407b8ad48287050c36340f786fe03da0a1c69d119a24d209dc0d70abd04d64b4847312c5043e13580d704d20814087812f83c625a45e88952821f097c13581af01ae157c07a8557021e151c30f81351066222c4448171025d04d609a813b092620e40b88892827720d40b88890826b122424f8896821f14f42cb810d821a043c419888b09a604be2438886821f1224249883909a6224a086c889106a225c269849f112103d61198ba081af03d429b853b01ae0434492856307020cdc2138b7504d2097c1fa803b02e2043c196832702922f7a087c23f047a0b744228930821b155c07a80d70aca055c084c46f16e903d606b850f12de08cc5d08539127209ac134825f04da245460c8393096225341be80eb126a0d3c39183b9124a1a9407a8ab714c624c207bcaeb127903ae2b28c03057a0dac56540d7897e14cc065c0b5127102de198839903dd025e01280368113016c4c0408780b22812018c089030a00c2040c3a3077500c61438087059e052c01880d70102025c57583bf059202dc097849a816f021c16782c901950206018814b07ea05d414380b701020cb417a82f707e2067a05bc58f0919020604382c9059e0204104830d07e202dc0d3804301d619da05bc0b70062052c1fa8337033e0dac2c682a5070e145a075c2710549035e05d8287029600c407b809707ea021c16782c905a208f4087810901d6076c21f8449093622ac01b88c7004a062c2868549061a043448f892301ae246a084c3bf021204be20788ab01a1043e044845707e22024587847f09fe2e22086c30d0b81042624d80cb9156032a04bc031029605d404382cf050e025c43680f704a5025e04382cf012e1d043b38087059e05d4255876a812f02dc0ba8087059e0b2416882a9041a025c3d887850e9e0ba40d8829903061a1433a81ed008e095c45581a6812f02dc04382d105920b3c0ba83f5012e043c154810d021212ac37287970efe19fc14c410f812e021c16882cf02ea0fd408780b705920224018820d0b060aa43a88743049e1d4c2cd81b10d1217f428586fb141613bc27b85b90e9612fc22b8b0f032e29dc2374097810e0b4416780b7050e0b24018820d0552062c1f8818f0302025c3a887430e660ba40d8829900961a1433a81ec812f161c13f84ab012d043e0a385690f3d025e106877f0e6a1e3411d82e90362012c04b8672821b04342558796821b12ac30140b7810e0b3c16680b702ea1d6c3b084ab0e7d03de1798225065902de04382cd05a202dc3f6808705a20b340ba8748816f03dc0ba8087059a04d405b8875021a0fc4435410d82ea021c166828700620b24427859b021a21f420c814b0552043c09d812f16f904ee1de856f0d061a2c1e4410f87be21f4176842f0f8a031414d80970d0e195409d810e821b052c15483f1031e185c43587c5044a025c06282eb0536043441c40b7810e0b3416480b70fc612ac42440b7826a15bc20c80f70062021c16682c905520a1c2cd80b70fd6050c3f785fd04062dec378867f0dfa1e3a0a1c14b05520fc40c786170fce1edc1128097018a0bac14d87e1021b1a1c09d804b0caa043205bc59b0476161c2b78419010e0b34154827f02860bac14d86830d121bec05b85fd095605540c583f10302097404b885a82ab021c16688608287166c2b7841900620fd404382cd05a20aa414381cf0416050c0aa420b8d121bec05b85fd095621820e7c031010e0b34143818f0956) (ReplayFast.packedGroup 6 0x3a44ef8a01070e0ce422e8aa702c2069c32e8a290cda0ff419b83c70839092e0eb824a86bb1384197c5a31539037602080dc865318143d743278712102453742a59302261c02f800281bb006c0a7829703820374032835c84e30a94500403f936e00fc19889df133e27c44c3801b00ca0a5c0a781c106bd093e083827083c70ca4298846308d2078a126c253064d066654c83f882d3116c59041538a0e2a8c0fe408587ae2b1a041c04508220dda015c153008600ac5fe817b178a020c042832e80cf0d6c1d98b8d008600ac2008169049a093c5e2808300d6019c042832f0ace2cfc23b8198880305ec1fd82af08710fee0bd82af090906460c886ea87db16d4517423b94de095c11d43d784de1bac55140f387ae03ca1eec1d3035209d4549826716510f661ed80bb0121045605e8559017a0ecc53781210aba045420a423984722da21eac1d718210c8e0e98535096a09d40d4854f0ab22e3419183d50bb22f4a194c3890a620ca21e6c979165e262a114c18d045200e21e5c0ed0542033a1e4c1eb13e50f1606a822b08c21174465838715fe12fc05a8917130225dc573816101ca037c4c1800312f202fc150841315e203421decb4506690eee5758a0287632bac4c443a7805a263a1d1c5ed0a090e2e1be837b14650dce10480eb0161047e0ea8af4809f047c02743078962070c183435f803e03741aec62d06c22eaa1a4c01b16c10d1e3628a9281bb0374032803f029e0a5c314864b0dfd0cbe5eb8b5284a70ebc129400781c2001a0c9c1d70cf1004e0098023032605da194c4b5162903be05d806901de2afa17ac4bb15cd01560108054841f083c19682f50d710c9e1d78b8d15020dda18ec03f16b1000e00189c885e314d4193418b854216b2001c31d0652000c1a7838d06622bac4e689d10a4600b44bd803d124619844e184b10316273c19781a914ee170401d8023004a07d4178853915150bc62f783af139a0df41db89d505e20fec1ff89ab02520d1a197c9c313a20df439189c0863b19840018329069e16ac18e4329800600b44bd834f13a611cc28d89c3044b007c112431d95d6248c1c3853507c2232c19c8581079e11842b3831d064f07542e38b70863b26544e089c704b603fc071820682e70f6c05d833b00762bc40b9808e8007097c00189230cc20a420bac4b115de1994183400382ea274c4e285290006270a0bac9230cc227440ba829104bd05d657d89d308e62714297838d138205d44e14311848e1dda112c1eb09660892186c1c114f90c2e5cf897084bf097c4e2430786fa148c535415b82b62ea2178c393007a14945af42ed8962070417642ef87fa060a001c1bf069e000a176c4cb1751001e25983ff052e001c07a42eb839a271a174c1c11751015e59d8056850b16dc1be84c906a61b2212cc585050a09620c6c18d0dd50b3e5e386db16ea2b6c5e583ed166d07962db81e4832f0a140b98b90832306440cb8018836b0c040da42c9958e2b0c2fa42c78aee0f6419d42bf804e1b4a03ec2bf00f90aee4f381c113f10ade1458aa085572e9c49742a983d627aa152c0591395015602a8a8685372d24576419f86fe067a14cc1d50a7d03d619880f484ff0c1c13f41c78c0e071a0edc3ab03b5026604c8554841715d4105402f875600ba147c2a9065d0a260e18af6850f0df4391402b80561ab213fc859114d071e287860c82370dfc08d408b81160d720b0c1c702c109d65a486e084e3042c4d5426d87ea00d2135c2d10d69098e1798c0e812b098c544407b84fa01ec04a426996861bb2107c28b041d097e02e897a84bb01744c842578762010c129c40d0979093e0b480188487289c4e682bb00be00b45014241936e267c06f8a26847f0adc15582c10f0d088e1c7875883df14ac50540e3844607bc07380e3134108f60ca86eb0a0508ee2058b6884730f341e241a7834e08ae1c383388453009c0cb847e844b0e5c379413d8e7a280a03ec07d027a0c2a111c1ef132a03a44e6421f93320394501421d938606fc4e24215835600ec53c828702ed07be4e381ef142102561de80950c860f2a107c2f304420cb2055c27d00f215c416380aa8417186c09b42058eee0d043ba4057965a015a101c56d1551065628181950a1107fe1c3846b09cd07be07280e7133507b6157801883cb0ffc07081cd17f210820f1c4b507120ecc5c6840514dd076e23a864e839f117c1ab41b18a6a2dc203ec07d0471069e5a88ac483430a0c145817a833f0ff42d8841a82eb06ec0ba418f8d661a64256842082870ff40a1418b86f60ff45af418587ca284a066c40f019904ce17f8132805f00bc23c834883070dec56983b8830311cc0bac1e50939000e23981e5000505561fe837f15e616c45b386cc828f009c557405597060142014ca87005208c402a81a0828700f433d413b8852109209bc28f152d04be1948bb105e2033a056cb87141d029e2bc82888143029c0504031898a00c204ac0950159043e2d3871509d1042632383e481ef13bc2fd85190bc21c5447289070926125c4878597105103d602084b3072e1a82075c92d019703ac49c844901d624e41c080cb04d609a412f826d14ea0eec571894907160e8c4a080f517ba247c228844f0d7a24844a689190bc2100207ac0eb1272032c1c083bb07460e9c571826904da08fc12184510d7a)))) (q (q (ReplayFast.packedGroup 6 0x5ac0f18021025a010c1d784b5171a08f42f58b6900da014c5f5416b8436003c0b5853501f9078e2688937047505ae0178133075e086c25a8b8d047a0f5c2f58b6902d605c4036836b16e105ae0b5818516c600ba0b5c00f043600bc09983af096a2e3413a80fc826704cc0b5825b0a6212d42718365171a0a420b5c02f03e204cc298821b096a118c234816b09be096c02183b30042078c5378019171a097c11e403f84de0bdc179803e84bf16a458483c30829096e007821b03e200bc0e980fc83e300bc099853109ca2e8c1b584b517a62e3410d83d7042e179c5b4806d03e1059e5c9825a80db06ac0b3806d17cd07c601781330a6212d45e98b8d09ca086c1eb8037042a2b920b1c5310ddd04ce12f802f04d207c419380210766086c007809b026624dc05e409b8042014417f804304ca09dc04d80a302c62a12134c25f0712086c017800f096a13ac231846903e229bc49b840484bf00bc10d800f03e224dc05e8454837b06f450641f183e2097610d818284b71bac12d41bd93fe06f44f7425b896a0d94268815281430f040504217896a0d94268823c83e300bc25a853503a620f45e98389171a09d422a4013805e074c0f88012826f04dc10b40a181420fa20fac1f5145d0926220832a847f0a3419642238b8e0a7c16e421b87562dda10cc28b0495085e5ea823680eb0c6c03a4213813a283a0d8c1b11431083626b84d5065e05fa103c85510820b0442f4203847e1dbc3bd82b10ee107d612e8a0a83df07bc10c8217041a22120f7c1ef106e084442b41ef8436084c4184185830a022612f805f0111071e0e98535046d06c64d480e9146d035e42c80d70c02071c30488ce834f0dec5b6419184fa080a0c7c0e9182504ce0998050805f00bc1d98021150e00b45c2418584e2261a017c02f004e0e1c48e4183801e03f20b0c05b130900be017800f143626140adc05b0005050629781ee807f1bac282402f801e00fc07e8af90e3e00bc53d40fd9436261402e89fe807f032c29a800f096a00fc5c68b1302c102a61c78393149d00fe1d5893702c100a65c68028801f003c01f83b300420bfc05483e30466014c60f40ad940a2f644d840a9805a00fe007833f007e02a4056853503a62d240d48231046e07d40f8893b002706a400940a9807e003c19f84bf016a000c02d82a5122e14d40e981a9046208dc0fa81f10027004c134403f95d600fc054833f001e02b410480eb03aa14d425a838705e2139c49d8b4501a30f3c46540a9807e003c19f800300b60e3419884b5070e0a94121834f0a6a075414c837b036226441b485af0eb2010435280a901ca032657f8a9a81531acc1bd818f16da0ffc1e6403f867e003c054803f015b09c4152403f870e2bfc0c3800f01c603fc54d85350152283c4ef8243007e091c0228779001e2a6c4ef801b130e007c1cc803d139614d41c38331067e12d41b4803f029e056c53f8657145218d434d8625020e0ff4031804d086607842ef822b03221412054c38715fe003c19f8003015a090c073834f00b625f454d80ff030e081a007cafb1792003a03ac4fd05c9004608586e2801f0f84068820901d60cfc29a84b5070e00440ea811f05320bc45e78b01161607d40f881ad031a116400785f50a060dc4054893b01a2082407585350022047c1c382f103aa2c2c5e781ad067e07c422c84b5031a07d414c8b01001e17d4281837101522ecc0c28917071a08240758535023e0e1c17881d516162f3c0d6833f03e2116425a818d03ea0a64580800f0bea140c1b880a9175e0cc401e801f01fa24fc4958927129e0d3c1bd83fd0a56088c3528349031e01d445440a983ea0322007c46103e207d41c38535096a0ebc1268b8d002a003c5fd8b4514e602a207ec1f50a6a12d42fa850306e2250c064cbfb168a01b6572806d00310046068820901d60cfc008891702c100460c180d1041203ac19f853501fa2a9455d8161002200940d682730ab22e3c06481410ea9056e0a781c1048e006c0ad4185923605861c38535157608ac1b98337031a11840b040fd81fa26b44eb89db124e069a07ec01f007a061c198825b003603f442889b300ca18a43258aeb088e19440c240fd869e096c1238aeb049203f43b9425b9326266c4cb891b034f0a5c1a78aeb154a02fc1b980fd0ca20c4c0a682fb0efd067600e8aa4830703441c3820901d614d419f83370672118449d818282c305845734187870e096c2c284670679060e05880bf15ce08a40b0c1f5074503461c38aff01a105761bd85b515a21d62068c15d071a2e84155833f01a226041a7852f02c2061c35286b30cb20dec4be838703060cdc4c583c707fa0f1420e418786f60ee20b0c3b101a305745d082ab00ba26640c3819d13fa060c20b805d17420aac0b080d5027a0e1c05f822b066e2bc4230841101a20a84573419d82ba2e8415580e9030605861a7805d071a0584502418782ba01741dd4183954e069a0b0c3fd070e0cdc1e381830a56114c505415d870e2bfc4c3801f007a2e84155816113be267c00d8a01033a0e1c198833706720f3c22e80bf15762a9c5a28af104b2061c0d785c7051627c40dd815d00ca26dc07682a105bd05864cf844d0e26283c1af835501d2277c5008387066e0ce41e3845d02c21974336845307da107a1afc44d0e262e84155899f141e) (q (ReplayFast.packedGroup 6 0x1de2038c8750c0a215a02bc14100ad01b626d85a3054501ae46288e10c0a2392033c7ab06521e2200cc0190f55015e28c852d14b9014e2fb85f104c2154454b405186f61d62021c51d069900fe1bd841c805706ec0154039838605d2019c38d015100c621680f6805f0dfc0f2402b8a3a0602014c4bf0bb900662c98498802b0e7c3ef40138152297c1ce8a4c801f003c10d8029002a12fc007821b00620064015861500261734298802f096a0ecc1ad8b8d047a140c15780bd03420c92015c0150a6212d401c83b3171a00bc01584bf001e086c018835b017a2f9c01080430032173401f8013037a172c50680510136048c051809f15ba0d6407d8165051d00ae01f802b007200bc00a8531096a12fc007821b006200642e685c30b92008424283fb055e05e40338b3d006500ae01f84bf001e086c0188019002a1734298802f096a162c308803907660d6c0ca8503055e11fc0bd802b014d00fe25a821b002a14c425f800f0062006426d84dd005e118c2e185c90b9a172c01c804307660d6c5378021022a2e343478b0916d2283407d83c3166a027201cc21b001e00a607e8013805e074c25f800f043600c400c80150a6212d4014861500262c342818b55055e08840bc40138052003c10d8937002a12fc007821b0062006430a84b50a6208f41b8805309b600bc190831503a6170c5b4801315ca14140f682af00d605a2014c02f03a6058c00ac4bf001e086c0188019007200bc03685d3002a010c1d9802908060cac038803f09ae00841a3877d150d00fe10d84bf001e00c400c801500da010c2018071005e00e40148056802b12fc007821b0062006403685d3071200e4017803f002a1bd41244015880600541d784bf001e086c01880190b8a00bc25a8463099e2e3411c403f801e086c0368389005e00fc37a80fc807f12fc007821b0062006403685c5007210ac2e984cf007e021404a86eb03fa1412042c4bf001e086c018801900da171401c842b099e00bc2e98053010a03cc1ee406d807212fc007821b006200640178099008600a408e80d900d9047601784bf001e086c01880190072026401483b3008601c402b84d5023a0454145820e80af0ecc25a8263171a02f402b411d89ae05fc168820c80e3133c26d807080530ecc25a853503a607dc0144099801e086c04c80fc81b312d42318469099e136c126409981320ebc01c84bf001e086c0188019005e12d429a81d304c62e340d48323002609ac28382af02ed0266007821b01fa00e425f800f043600c400c802f096a14d40e981a906460214586817f04c609aa042c02f0352074c29a8039097e003c10d8031003200fc5b7826b02ee0abc28289370025014e0c682210a0900e602980390d1a100a01cc053007212fc007821b006200640178085023a010c0908021013204b406c812b07c62f9a06cc3af0266135c26a820d02fe2c64597819305ae07b41df80d8826712141fd82af02f2075c1ae41278aa615842ec411d801e086c04280fc81332a6408e82930aea092c0bf85d909c2095a042c039043600bc29a81d303522edc0bf82af15321212029c4bf001e086c0188019096a02140298043076604ea042c053076612fc007821b0062006401784b508aa045405e84d51719014e007821b01fa014c0d4802e80a700bc01c84bf001e086c0188019010a135c3628b1909aa12d402980430766049c5fe8099041a24dc2e74127805e00e425f800f043600c400c808509ae0d1a042c039097e003c10d8031003200bc25a808500a6010c1d98099024e0654281847f0aa6158409d85d8824f2dbc18183010d7102661ea8454810b12fc007821b006200bc25a805307662e3405e405384ba071c0174039897e003c10d8031003200bc25a846308d2133c26d8053075e09340218039031a141c0c481a902a500e625a84bf001e086c0188019099e136c017846308d2014c1268043007203f2029c21b097e003c0188019099e014c26d80fd00e312d41d98a6f010a08f2029c4bf001e086c0188019099e00bc26e86ee8073086c25f800f00622c9400c4031816a25aa00cc133088a0064099821b005e003c25a8031107a00e427581d70656048407e4039805e00c441e8019026600e40108121047604b4133832c807300bc018883d04b900c600c8133005e00c401c805300db0084090812d00af0cac10c832c80a700bc10d80310072060a018c36b005e0064099821b042e137c2c685ef0bd62da403680530062059c0108121047d00c6036816d050600c45424053805e0dac099821b042e17bc2c685eb16d201b400c84d109be004c11840398a6a074c272401982660264010812d0086100c090802f003212d4029821b001e00e402b8b2f09d6095c15381d702de03ec1ac82031419015e1b38937034606ac010812d075e2f9c02b8b3b07ce140421e403982660264090802f096a014c0218403004204b40938b2f09d629bc0eb840b01f60d6401c8a8f04aa030405980710b160dd413c412782660264090802f00a6006429a8021025a13641f1802109162faa04cc0190a6a097200cc02f096a04cc1d78b8d02d60084096801902562f9a00cc05302d604cc010812d005e13940eb84b509c60dac1d78b8d00722d0c0a8819503f205ec00c82fd024e02620b5c02f00a613940e9825c80a704cc10d802f001e) (ReplayFast.packedGroup 6 0x27bc0048a0c8143006c22f828880af12cc02b409d8386073452d409993ba27bc4ce82e91419024628d898e810b146c51a40798bf20b0c2e682e080eb0e1c25c84b7077901ae1a7815c80bb0d3c5f0405783d60e6a028c51b021a0d3c5ad404f81aa03a407089a5157a26f201ac38f086100660e2897e80130ffc25980410dae070431780090cf9005e29180508017002c229854b001e1522005c00b002e003c04a400b97922bac07e8035002e003c050801914120d3c0278a490016014e3518691033a0d12027c34f021a280c34986a7001500d650080199792005c57d8017097e006405a800f014217ec1c380bf0456232c2338aa7006a2aec0128597165606bc1338261096e2a0c0f784dd01ae0b8c0274019802e2bec029801701422bac00c8bc9149a2914053802b148d014e0298afb002d014e023801701460e7c07e89df005627c200cc00f14a2048400c8a608053171c274401781322bac00b80a1005216c4501402997922c4c0508029002e014c07e80bf069e2aec49682ab006a008c5f38173133200945788c070a4a17ec02b80a9022e04f447180750f260a4c0dc82d700d605f4236859e80af14942fd85db069e238a029ca01002f014c0508bc9002e16c404e4017954e2c4c029805717920284293805d019e005a02bcb131792014c05085270bf6176c471834f01f9014e04b80a10a4e2f2458980530b5e289c22380fd130e28a44f8833107320ff4057405380a602fc01a8023004a2bc40148acd15762a9c5e480a10a4e015c51389390b6221dc155817101520cec46480bd07e606d413f40538142149c2fd85db141e072c2d985e880a30df4142835306c22b441dc402995d62c4c02989d900a627fc014807900a60284501838d069e014203cca0100a7014c5e48ba5017e072457c80a10a4e02145758bc900a617ec04e85b1018a005e5e480bf014217ec00b8b9d01fa0d3c03ac72b10ba238c16c82d500ea1e4a029caeb144e02fc57c80a10bf6149c0298aeb0b62031404b8bc90122111c03c80d501da29542108987136e28a43588065021101e603980bf157602842fd8aeb018a2f2403c81d9155a07ba048c0a10bf6149c0298aeb0b620314042899f002f02fc1ed80f1011a02442238017033103160ef80c480a3117c29285b117ee0142067c1bf12fd03162ed8876817b2324108889c815f2d3c3638bec80f302bc16987110e521d7c03c8842815f1cbc43b87ad00f20b3445640ab8bb61d5c2ea40a986320c3c13c40a7873e0e5c52640a5812a0ed2050cbc908a607d204fc63d171502260528088813b01741d8409b81e22b0204ccbc91735025e1bf8a26810b0764385407580f222a202ac36500a901c6375818d012d01561f1805480db0b6c109406787c60a4202bc1bf13e1005e00b80a080a707244ef401980320e1c2fd800f08aa04e403385e100a61c540368057045602fc2308467066e239439883f307d6243c47c8281015e191434b835100620cfc114406d8bf6014c22a8071162601b2038c5fb00a6003c03384550ba202f408f405380ea17ec029807080eb17ec029845517922e8404f405380ce17ec22a8019001e01d45078053144e17842da8519122101c6042845480cf028c00cc5fb00ce01c400c800f097e02d404a8099089a01b62fd800f0d1a08ac5e483b500d902662e38bc90556024a04ac38706720d2c465409381a22d141154071803217ec03380850bf601c4033404f870e17ec00780d70dce17dc054804f04de09841da8afb035e1c7a042c5fb15f6027415b8aba80f7017c5044071897e02d42fd8bc9013d006600c85fb00cf2bac22a4019889a01c42f0851f001e17ec03380190e2a01ec4878139024e2bec04281450292052c2bf87dd0f5e1cc4457809303220ad416588c0810b178428f85fb00f6243c00780851202121c4838b7f0dba08d2042c00f08ce137411b86dd006101ee1c38293041608dc26e809a803317ec007801900a72fbc02980848033244409c83870bf62bec03d80d7063e05140a4814b0fba00643988093015622bc5c88b23067901ee54c83f707e60fbc457873111e223e42b8807a80e314ac03380710132025204dc3f30669026626e822a810b0e1c2fd800f01090256295806700e202541138aba812b17ec00783870136021637380d7015200b40534071889a17ec0078099012a1a3406f822b01320e1c2fd8467026e01b4151807106da16940a281490afe033c42680850f861d7c0628a52814f2c4c1da4095870a025204cc3870bf613942358467026e037c43a8099014d037e15d8a1680cf17ec033845507a6232a06cc0d913a5019e00780670bf6047c03a85d1017b08ac533803080cf047c18d81d5046e003c226852b070e17ec0878075052616bc57d83e100ce03b417c894b06e501c62fd8071014d019e05e8a35137e0dec18d8b6d00ce1ac40788647134e01941f283a681b3016c1d340bd934e28d406f89be8153169c2f885a906ed029e0878878809f17dc5da804e8147003c516409f801e01d404f8319061e0aac572814b0069027e007807515f60276007809b01ae17dc1378261035e2aea04dc3f3119501d61c381d50636139408784e908ce035c25c8a971532098403a40998bfa21da04acb1103fe168457e4085810a1d7c42182b51099021604282c505722292042c7830566))) (q (q (ReplayFast.packedGroup 6 0x2fe02c89cc816f003c1d28383011612d411e83d7059102d62d88521098502ce02c8a08810712d400783a501162e340418b748163039451a40af9572108a056c3ff0069027614a8ac88137011c0c2409981b600d204bc41700020102014c1d500510246102877280fb09ec03e4043872e010a045c533001d020e1c3808281130e7c09a407d85ce01f2042c413079501fe55c8630809300f403286e3009201fa015c397005501ee08381031375019e0e0806680db0e7c28881c3026901ae0f382a880cf053c00a40018002025a030c00100d9017e000824080bb0004507405b800224e2027c001145901060008a2a806f00044e54035800226da019c00113e100be0008a2e804f00045134025800228a200ec001133d00660008a1a802f00044ef401180022802006c001127500260008986800f000400589ca800704a41824001876e00040058089076e0004005800300be00241db80010016198400380671301002602d83b70002002c044800280030edc0168007001e00040048027154a23f2004c3b7000e003c01680090002263401e894715d628cc51088db0662007c00180bf1802111c1b98af113ca28e408b809b07fa26f44fb89a515b2019408580c7029e006c0064001802e00441d4802d003a262c00c819b035225f44bf804109621b4418380010c250076008802d004e2a941db8019033606a402d8369028e265436189c080331c7c00840178022009c55283b715d6090a008c0cb005a001c00c80c10166004448b898517f60e3400e81a9002d00761c6802d0012245c0658037017a08bc4bf81d1019e25f2008c01102b500660088003005a00ec0d4803480232bac004800718022aec0cd80bf15e2026c00c83b7088e00740168033035a2a940118025001e0e2c0178011002d00be0048c011576066c05f8af1013627744f786c31339004601e852306620d3c58383b909621a9460c89970c92045c00889ae803b278c4fa86c3134500664f089f30d86268200bc05d12f9002601683b7000e003c00e88fd005e06a4003801d15d600b40048017057e0fc459b4017970e000c07385b702c2016c1a78019002d00be00e802d076e001c00788fd003a2bac0168b87000e00241db800f071616dc02783a903b60afc15e83df06ce00bc2be845f06d2051c1768a9a809f000c01ac05b130a25f406b897e805f148c2db89c1139e013c22f802f0d8e1b344d5869b0cda00d40d3810101aa1ba4071404f93820bac0e7401d96262bac1db8007001e007450e8a21180228342db8523126e27740e6845f005e0d5c4da86cb0cb6022c04c401d98020e340038aeb076e003c2238453003a28cc50a8a39009e29041fe806a803b148c1a7800715760edc065800f03ba2a94229806115d6176c00e8447017e0e2c1c683b90d4a1a8c3598ab70d2202bc1a183df07f20f1c1ed825900f60bbc0cf81b080f724fc50889e1013a0c4c1034061858e165a02ec0cf12fd001e575800680a728644fd89a90073014c186400780720edc003802d0016090a01cc0a9076e001c016800b000601ec054800700720edc016800b0006017c198839106f60d3c5f086a50d4627ac01684b316820c7405640398152001c01683b7001618ac0014007800e28d400380391311014e33482e88073001c0548a1d010a11cc1a7822513e500261db8242800f001c4c780390152001c0048053076e002c0298b1f1446279c50b894b003e0cc425f80b5070e0edc4fc83e10456034403a8447134e0ed406e8083137d014e001815b00be0364525400980720edc004800b000e12fc05a894b007f0f8405840098e0e001e0548039007e0edc0058053001226141988b1f041204e41c8837b00c2260c048897d12fe18fc239834f008212cc0e080070ca61274583897903d2262c5b28119022225dc0c382470f99002601f83b7001600e402980a901be2c7c1c884bf016a0dec1db8937001226d435484470769014e0548039007e031405b805306f60172029c0a9007200fc0628053016f0e1c05b8aff148502de1db800b12aa02da058c1d5063602c411540c581be00fc01c8387015224dc0628aff133903161db800b016f12fc05a81d506360e1c0398339016302c40498abb1766088a01fc039007e02dc0548003076e2614239834f018a0f8454d40c59306039c03980ff045611ec3c840b78152056a01fc0a90072000c02d8091130a11cc1a7833106f62f8435286b3070e0edc05b836101920394559803e816f0dec5f086ab0d821a9448b8391097e02d427c831d0bbe25e4028c0930d52171c0c54039807228fc01c83b701520314001800b00a202a400183b7001602dc0548a23142e16dc0e68523069e117c1ab86cf0d560eb42238a3a80a3263c5118051016f30044f34051929602fc1b98af1022e026c4df89a7016e27e201cc0a9007226341c8837b00a2288201cc0a9018a000c01c89850662145425780a908e60d3c55d84470902262c38c8b06807300e406fc39106f6014201cc0a9018a000c1db800b180227744f781eb007103161db8139030a04e406280d881af0e34067c34f050d031609c80a9076e23ec1b4805b130a0e441bd834f00ba0a1c351897d0d2206a41a2801d006d02f618b8c0c81532be4054866f0696211a057c9e3060e27d2054c02712b1029e31d8ae081472d3c4fc400993ba) (ReplayFast.packedGroup 6 0x288c25c802908f60fac50b830b01fe091c04840058006110c0018005000e003622889ce800f001400384b303d60e7c27780030a82003450f801f08e6113c51e851909f61b7c31e804d16ea2b6c09f847b07ea1cb2002c00d09de000c2a0800f020e114422789c9000a2752007c003089e000c2a0800703d612cc0078383129e25345e1836f05361af40498b7513d200a422e8052801f0e7c02586bf0d82305a006cbcd0005001e0018bcd00061504221844f13f627d44f784ef000b011423d8b748007105c00d8003004a001c06180050032003400e805f00ca0044538400d801a0f8404b400d800e001400c8003004a042c1fe80690035001600d8003004a001c0858147003a0e7c0068041095e025c061841700be2c1400286e30c9a18e4008804c801b000404a40078006003402d8001008e00d40038041014a1aa2003c007006e000c012801b095e00f41bf801517821ac4451805d000e00dc00180250036041c01a83fd01de0074072841d078e0cdc1b28b77001d0056000833101520062007c0690031001e003800f002d00460f58032800f00d40198157000600941fe801b073e000401e804703d612cc0a7804900ba03b401f8007037206ec0e180150022010418d807908a600bc2f0851900ae1b5436c86670d32101c0db870d0e1e012c14a811302022ef43904007896607ac1cf8159000a001a00ac245029e006c25981eb000600941fe839f000200f40dc81bb03860044020831b05ca01e403085af0b9a0a5401781b70bc219ac317866d080e19f420d8b6d00961c5c2b9807c800f03b425981eb027200941cf8001036600540ac866702021b5404280070636053422983f7005e17c42f0839b0e2e183c392403f812e012402e801b033a013c006805b037600fc008404f829e003402d8015020202140494049803625cc00e803908ba012411580968093006c186866b0cda000c012818f08a600ba00dc001009d000e2238001082e00f4023803700b6013c006839f00ee01cc07283a900320cc400f8081030a01b4020838715f6232c049822b002e12dc206847b003611cc00180290a1e00cc0f584b30112053c27d86d50dbe190432486670c4e18f402481b700c62e2c04e803480db011c223818507520064198803700ee01cc000804f073e003402d841706fe12bc0608035081e01ec0368082800703fc0014081878e0cdc1bc83a900320cc403b8447006e0004027839f1196010425780c1006a0d9c039800d00b6105c023818500f60204041c5c11156034c06280cc81030064036c1a9002e01b4019407b825204940d285c080ef01dc00e406980d200ca03bc07707c2010203bc001009e105c01e84bf06fe12bc1ed83a9003211cc2888445005e15142d8833b08ba11ec05a89050d8e02ac056896080df0e7c053804c80d307ac04f80f480970ff45c040458a3211cc5b5883f176a1f54025889480770e0404040318af600c2001c01d00ba005c0c38310800300042288002801f300400540038002111c000800316260062001c00f0082004c000802508a600bc01985b107fa0dfc1cc8331007a12c41b183c70676117406440018002110c0014023839201ea001c09b0002008c001803680470e0429d80808007000c0098417000200d401180fb07520064022801d07b602ec1ec833b019e0232011c003006a0034009820901d600041d783a90032011400e83db07a202ec557833b15e200ec0118071011e06b405c825117f617bc5f1404587320cc400780970082032c060400380d200041d4840f0026105c007820901d60104006801d0032039400f8445005e16c4290800301fe01742ed83090f5a1e2c116812f04c21702001c20901d600340228445005e003c02085210b62039404b80330962000c1e3833308461adc36784c30992117c0dc86af002d000e0078041006612c40068445005e14841d480190662039404b833b08ba02d436586cd0cb619b4211807700de0cec10480eb035207442328a77042a17042f582a1004602f45fd8002808b011453f833704a60bd203bc0170036053c05080770386057a009caeb004d000604c80870026000422789cf0106031a043c0130002113c35e8047139e26544ea839d010e04c44d5824f00ca0f9432386b116ea2b6c57583c7139a03e40cf81f30e0a27441ef82bf016d021e0098001089e02644e78083889227344ea8921138a2dd456d808308ba0f1c4e8821d02a9004e00080870026031e35e8449077d01ee0fd84228027000435e808700262efc20b8047026201ec07c873516ea2b6c1f582bf0e6e016403889ff06821ce2043c0870002112435e8bbf00b2087a04ccbbf0001021e0008bbf010e00042278b7501322efc00983a500b22ddc4ff8a070662031c4f54099808a02dc5658082802700045df8059077500060098aeb004a00dc01380690132003c0208001073a011c0c2814701a901a603483db01760cec077808f032e00ea009c21b0136007401b8aeb004e039400780410002009400980d580660ff408380190662003c0208b4f16961ac431b86bb02362c0c5c58433005e0f1c0f085df0a720cec038850481a3114400540cf832e2b7a009c0470732004a065c4b1006502ae2bd80aa8193050c36380b4818f0dfc258805907fa050c50586b10235031614e80fe818300f41ff810309d9)) (q (ReplayFast.packedGroup 5 0x2b6a000c003089e005c001838100620094017801f0002003c1bf84430d7a00345ba8337004e0ff422e83c701ca107435b86cf016a12c4008400180060ab400186bd004e0e04016801b0012004c0008aeb08a22b6c19c8025078e0f3c22e80e5003a00640058015089e01c400b8519000a11cc007809300ea150401480ff0f49002e00e8019005a006c015800a803b000c35e80270002114401280e507020ce422e8adb078e2bac016800b0012004c1d2844f177e005c00a8023001e1aa4045801d01f200ec00680b702620414382403188a2000a015c02b002100be2248002805b000c5e383eb15b5001e001802104da001a000c0010761009e0008976804b00044bd401f8002262200ec00112f1006e0008984803300044c740178002264200ac0011301004e0008916802300044bf400f80022632006c0011315002e000897c8013000448a4007800608cc016800b00aa0cda001c00900032bac00180270002110c5184001801a001c0008003089228d4257839d08a2113c4e68a37020e144c2f0800f143a1b6c5e3847107be10d2007c4490006001c0008a35089e28dc22889cd0bc2144c083801f079201ba003c007001e0032003c00d08a200040018013146a003400885410706001c4e68443074228c450e8107003e113c5e18a37002a2c345e9847b0061005600181d513e6019c508401388920032008c011001b000c0094007800e00340208003070a009a006c007001a003e0018c1a801b000c224800d0a82003a006c00d00231124001800f9406000c22880be801b000c224893f0535001e00b800308922782002c07f0845000e003800100060b3c511839f08a227241c08005089e110c5128a1f020e0032003c399066200141bf800308a2000435e8adb078e001c4e989a701ca003c51d83fd1606028c358400780062b6c1e38b7508ba1af4002837f08a212bc2218007139e268c072844f147a02bc05a400788e6001428884af00060e041cc833106fe00f41fe8395000e29940f5844f13f5001600280030022110c51c4011800a000451f839f000611444e88107089e290428c804b0d7e1b0402b89f6801b001c34d804a800f1ac4363863115d2067a002c001000a000c003800f140a0164006400f8886000a003c007001e011c0028201002201ac2168003002a24b44f5892f138a276435e810713322dd4167845d08f627fc01c847313fa1f242278131107e014200ac00f0022000c02c89c31382179433386d5059e010c4e44011855a000a007c005000e02cc4e9400781a2001600280011296252400185410706105c35e8451055a269c4e989e701622f340498b7515b6) (ReplayFast.packedGroup 0 0x1c000802104da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16614 : (runProg 6 (evenMask 217) (s16614,get4 s16614 0) p16614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h6 h8 h52 h68 h70 h85 h98 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u108 (R u98 (R u68 Z1859 68) 98) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s16614 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5361,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1197 u85 85),(R (R Z6974 u6 6) u70 70),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u37 Z2291 37),Z3268⟩,⟨⟨Z488,Z5528,Z488,Z488⟩,(R u27 Z1404 27),(R Z2645 u116 116),Z3591⟩,⟨⟨Z724,Z5859,Z724,Z724⟩,(R u91 Z1597 91),Z2841,Z3882⟩,⟨⟨Z936,(R (R Z6889 u6 6) u70 70),Z936,Z936⟩,(R u101 (R u98 Z1932 98) 101),(R u121 Z2980 121),Z5133⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5409,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1232,(R (R Z7006 u6 6) u70 70),Z1232,Z1232⟩,(R Z2353 u48 48),(R u112 Z3309 112)⟩,⟨⟨(R u91 Z554 91),Z5586,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1483,(R u52 Z2662 52),Z3670⟩,⟨⟨Z759,(R (R Z6042 u6 6) u70 70),Z759,Z759⟩,Z1650,(R u52 Z2870 52),Z4714⟩,⟨⟨Z1016,(R (R Z6911 u6 6) u70 70),Z1016,Z1016⟩,(R u101 Z1985 101),(R u121 Z3136 121),Z5178⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z5433 u100 100),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7035 u6 6) u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u112 Z2465 112),Z3413⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z5704,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,Z1513,Z2768,Z3756⟩,⟨⟨(R u112 Z807 112),(R (R Z6082 u6 6) u70 70),(R u112 Z807 112),(R u112 Z807 112)⟩,Z1773,Z2901,Z5074⟩,⟨⟨Z1100,(R (R Z6932 u6 6) u70 70),Z1100,Z1100⟩,(R u121 Z2106 121),Z3184,Z5213⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),(R Z5472 u100 100),(R u8 (R (R Z374 u4 4) u6 6) 8),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨(R u91 Z1379 91),Z7810,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u98 Z2573 98),Z3496⟩,⟨⟨Z681,(R Z5783 u100 100),Z681,Z681⟩,Z1550,Z2799,Z3830⟩,⟨⟨Z909,(R Z6442 u85 85),Z909,Z909⟩,(R u37 Z1885 37),(R u121 Z2939 121),Z5099⟩,⟨⟨Z1148,(R (R Z6953 u6 6) u70 70),Z1148,Z1148⟩,(R u108 Z2197 108),Z3219,Z5313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5379 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1201,(R (R Z6980 u6 6) u70 70),Z1201,Z1201⟩,(R u101 Z2311 101),Z3275⟩,⟨⟨Z501,(R Z5546 u100 100),Z501,Z501⟩,(R u91 Z1424 91),(R u52 Z2650 52),Z3596⟩,⟨⟨Z737,Z5866,Z737,Z737⟩,Z1622,Z2856,Z4298⟩,⟨⟨(R u91 Z967 91),(R (R Z6895 u6 6) u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1939 101),(R u57 (R u27 Z3012 27) 57),Z5144⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5414,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1240,(R (R Z7011 u6 6) u70 70),Z1240,Z1240⟩,(R u112 Z2369 112),Z3321⟩,⟨⟨Z560,(R Z5613 u100 100),Z560,Z560⟩,Z1500,(R u52 Z2666 52),Z3692⟩,⟨⟨Z766,(R (R (R Z6050 u6 6) u70 70) u85 85),Z766,Z766⟩,Z1655,Z2875,Z4962⟩,⟨⟨(R u68 Z1027 68),(R (R Z6916 u6 6) u70 70),(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u101 Z1995 101),(R u121 Z3143 121),Z5185⟩⟩,⟨⟨⟨(R u8 Z305 8),(R Z5444 u100 100),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1330,Z7112,Z1330,Z1330⟩,(R u112 (R u108 Z2472 108) 112),Z3443⟩,⟨⟨Z643,Z5748,Z643,Z643⟩,Z1527,Z2777,Z3811⟩,⟨⟨(R u112 Z819 112),(R (R Z6094 u6 6) u70 70),(R u112 Z819 112),(R u112 Z819 112)⟩,(R (R Z1814 u97 97) u100 100),(R Z2910 u116 116),Z5082⟩,⟨⟨Z1108,(R (R Z6937 u6 6) u70 70),Z1108,Z1108⟩,(R (R Z2138 u34 34) u44 44),Z3195,Z5230⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5480,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1383 91),Z2585,Z3521⟩,⟨⟨Z690,Z5807,Z690,Z690⟩,(R u27 Z1564 27),Z2803,Z3861⟩,⟨⟨Z914,Z6486,Z914,Z914⟩,(R u101 Z1892 101),(R u57 Z2947 57),Z5111⟩,⟨⟨Z1163,(R (R Z6958 u6 6) u70 70),Z1163,Z1163⟩,Z2222,Z3246,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1209 8),(R (R Z6986 u6 6) u70 70),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u101 Z2320 101),Z3291⟩,⟨⟨(R Z511 u66 66),Z5572,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u91 Z1428 91),(R u52 Z2654 52),Z3642⟩,⟨⟨Z748,Z5871,Z748,Z748⟩,Z1636,(R u52 Z2860 52),Z4538⟩,⟨⟨(R u91 Z977 91),(R (R Z6900 u6 6) u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1961 37),(R u121 (R u91 Z3041 91) 121),(R Z5152 u100 100)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z5420,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R Z1250 u72 72),(R (R Z7022 u6 6) u70 70),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R Z2404 u48 48),Z3327⟩,⟨⟨(R u68 Z596 68),Z5676,(R u68 Z596 68),(R u68 Z596 68)⟩,Z1504,(R u37 Z2710 37),Z3742⟩,⟨⟨Z772,(R (R Z6058 u6 6) u70 70),Z772,Z772⟩,(R u37 (R u1 Z1672 1) 37),Z2887,Z5053⟩,⟨⟨Z1044,(R (R Z6920 u6 6) u70 70),Z1044,Z1044⟩,(R u101 Z1999 101),Z3172,Z5190⟩⟩,⟨⟨⟨(R Z348 u72 72),Z5452,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1352,Z7150,Z1352,Z1352⟩,(R u112 (R u108 Z2479 108) 112),Z3449⟩,⟨⟨Z669,Z5752,Z669,Z669⟩,Z1539,Z2791,Z3817⟩,⟨⟨(R u65 Z859 65),(R Z6118 u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R (R Z1840 u4 4) u34 34) u44 44),(R u121 Z2931 121),Z5086⟩,⟨⟨Z1132,(R (R Z6943 u6 6) u70 70),Z1132,Z1132⟩,(R u108 Z2147 108),Z3202,Z5282⟩⟩,⟨⟨⟨Z455,Z5500,Z455,Z455⟩,(R u91 Z1388 91),Z2594,Z3531⟩,⟨⟨Z709,Z5813,Z709,Z709⟩,(R u91 Z1580 91),Z2811,Z3873⟩,⟨⟨Z922,Z6702,Z922,Z922⟩,(R u101 Z1897 101),(R u57 Z2953 57),Z5116⟩,⟨⟨Z1181,(R (R (R Z6963 u6 6) u70 70) u85 85),Z1181,Z1181⟩,(R u112 (R u108 Z2256 108) 112),Z3258,Z5331⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z5403,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u8 Z1217 8),(R (R Z6991 u6 6) u70 70),(R u8 Z1217 8),(R u8 Z1217 8)⟩,Z2348,(R u112 Z3300 112)⟩,⟨⟨(R u91 Z541 91),Z5579,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1469,(R u52 Z2658 52),Z3661⟩,⟨⟨Z754,(R (R Z6034 u6 6) u70 70),Z754,Z754⟩,Z1644,(R u52 Z2864 52),(R Z4569 u100 100)⟩,⟨⟨Z985,(R (R Z6905 u6 6) u70 70),Z985,Z985⟩,(R u37 Z1971 37),(R u57 Z3106 57),(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z5428,(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7028 u6 6) u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u112 Z2416 112),Z3386⟩,⟨⟨(R u68 Z605 68),Z5698,(R u68 Z605 68),(R u68 Z605 68)⟩,Z1508,(R u101 Z2734 101),Z3750⟩,⟨⟨Z777,(R (R Z6070 u6 6) u70 70),Z777,Z777⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),Z2894,Z5068⟩,⟨⟨Z1095,(R (R Z6926 u6 6) u70 70),Z1095,Z1095⟩,(R Z2032 u48 48),Z3180,(R Z5198 u100 100)⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5462,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1357,(R Z7576 u85 85),Z1357,Z1357⟩,(R u121 Z2523 121),Z3489⟩,⟨⟨Z674,(R Z5775 u100 100),Z674,Z674⟩,Z1546,Z2795,Z3822⟩,⟨⟨Z888,Z6162,Z888,Z888⟩,(R u37 Z1879 37),(R u121 Z2935 121),Z5091⟩,⟨⟨(R (R Z1144 u70 70) u85 85),(R (R Z6947 u6 6) u70 70),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,(R u108 (R u98 Z2157 98) 108),Z3207,Z5307⟩⟩,⟨⟨⟨Z471,Z5505,Z471,Z471⟩,(R u91 Z1393 91),Z2639,Z3572⟩,⟨⟨(R Z719 u70 70),Z5834,(R Z719 u70 70),(R Z719 u70 70)⟩,(R u91 Z1590 91),Z2827,Z3877⟩,⟨⟨(R Z932 u66 66),(R (R Z6885 u6 6) u70 70),(R Z932 u66 66),(R Z932 u66 66)⟩,Z1905,(R u121 Z2976 121),Z5123⟩,⟨⟨Z1193,(R (R (R Z6969 u6 6) u70 70) u85 85),Z1193,Z1193⟩,(R u108 (R Z2273 u100 100) 108),Z3263,Z5354⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5376 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1198 u85 85),(R (R Z6976 u6 6) u70 70),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2304 101),Z3269⟩,⟨⟨Z491,Z5537,Z491,Z491⟩,(R u91 Z1421 91),Z2646,Z3593⟩,⟨⟨Z726,Z5863,Z726,Z726⟩,(R u91 Z1598 91),Z2853,Z3886⟩,⟨⟨(R u27 Z941 27),(R (R Z6890 u6 6) u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1934 101),(R u121 Z2981 121),Z5134⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5410,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1234,(R (R Z7007 u6 6) u70 70),Z1234,Z1234⟩,(R Z2355 u48 48),(R u112 Z3310 112)⟩,⟨⟨(R u91 Z555 91),Z5587,(R u91 Z555 91),(R u91 Z555 91)⟩,(R Z1494 u85 85),(R u52 Z2663 52),Z3689⟩,⟨⟨Z761,(R (R Z6044 u6 6) u70 70),Z761,Z761⟩,Z1652,(R u52 Z2871 52),Z4722⟩,⟨⟨(R u68 Z1018 68),(R (R Z6912 u6 6) u70 70),(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u101 Z1986 101),(R u121 Z3137 121),Z5180⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5439,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7044,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u112 (R u108 Z2466 108) 112),Z3433⟩,⟨⟨Z618,Z5705,Z618,Z618⟩,Z1514,Z2774,Z3757⟩,⟨⟨Z809,(R (R Z6084 u6 6) u70 70),Z809,Z809⟩,Z1787,Z2905,Z5076⟩,⟨⟨Z1102,(R (R (R Z6933 u6 6) u70 70) u85 85),Z1102,Z1102⟩,(R u121 Z2109 121),Z3186,Z5218⟩⟩,⟨⟨⟨Z406,Z5473,Z406,Z406⟩,(R u91 Z1380 91),Z2574,Z3512⟩,⟨⟨Z683,(R Z5784 u100 100),Z683,Z683⟩,Z1551,Z2800,Z3854⟩,⟨⟨Z910,Z6458,Z910,Z910⟩,(R u37 Z1888 37),(R u121 Z2941 121),Z5100⟩,⟨⟨Z1151,(R (R Z6954 u6 6) u70 70),Z1151,Z1151⟩,(R u108 Z2198 108),Z3233,Z5315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5380 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1202,(R (R Z6981 u6 6) u70 70),Z1202,Z1202⟩,(R u101 Z2313 101),Z3277⟩,⟨⟨(R Z506 u66 66),(R Z5548 u100 100),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u91 Z1425 91),(R u52 Z2651 52),Z3613⟩,⟨⟨Z739,Z5868,Z739,Z739⟩,Z1627,Z2857,Z4354⟩,⟨⟨(R u91 Z970 91),(R (R Z6896 u6 6) u70 70),(R u91 Z970 91),(R u91 Z970 91)⟩,Z1958,(R u121 (R u91 Z3029 91) 121),Z5146⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5415,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1242,(R (R Z7013 u6 6) u70 70),Z1242,Z1242⟩,Z2380,Z3323⟩,⟨⟨(R Z588 u44 44),(R Z5614 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1501,(R u52 Z2667 52),Z3694⟩,⟨⟨Z768,(R (R (R Z6052 u6 6) u70 70) u85 85),Z768,Z768⟩,Z1656,(R u52 Z2876 52),(R Z5017 u100 100)⟩,⟨⟨(R u68 Z1029 68),(R (R Z6917 u6 6) u70 70),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u101 Z1996 101),(R u121 Z3144 121),Z5187⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5445,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1344,Z7116,Z1344,Z1344⟩,(R u112 (R u108 Z2473 108) 112),Z3445⟩,⟨⟨Z665,Z5749,Z665,Z665⟩,Z1530,Z2778,Z3813⟩,⟨⟨(R u112 Z822 112),(R (R Z6096 u6 6) u70 70),(R u112 Z822 112),(R u112 Z822 112)⟩,(R (R Z1815 u97 97) u100 100),(R Z2911 u116 116),Z5083⟩,⟨⟨Z1110,(R (R Z6938 u6 6) u70 70),Z1110,Z1110⟩,(R (R Z2141 u34 34) u44 44),Z3198,Z5233⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5485,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1384 91),(R u98 Z2586 98),Z3522⟩,⟨⟨Z698,Z5808,Z698,Z698⟩,(R u27 Z1565 27),Z2804,Z3862⟩,⟨⟨Z916,Z6570,Z916,Z916⟩,(R u101 Z1893 101),(R u57 Z2949 57),Z5112⟩,⟨⟨Z1164,(R (R (R Z6959 u6 6) u70 70) u85 85),Z1164,Z1164⟩,(R u112 (R u108 Z2250 108) 112),Z3251,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5387,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1211 8),(R (R Z6987 u6 6) u70 70),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u101 Z2322 101),(R u112 Z3293 112)⟩,⟨⟨(R u27 Z518 27),Z5574,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1429 91),(R u52 Z2655 52),Z3645⟩,⟨⟨Z751,Z5872,Z751,Z751⟩,Z1640,Z2861,Z4542⟩,⟨⟨(R u91 Z979 91),(R (R Z6901 u6 6) u70 70),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1962 37),Z3052,(R Z5153 u100 100)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),(R Z5421 u100 100),(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z7024 u6 6) u70 70),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R Z2406 u48 48),Z3341⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z5677,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,Z1505,(R u37 Z2716 37),Z3743⟩,⟨⟨Z773,(R (R Z6060 u6 6) u70 70),Z773,Z773⟩,(R u98 Z1755 98),Z2888,Z5057⟩,⟨⟨Z1065,(R (R Z6921 u6 6) u70 70),Z1065,Z1065⟩,(R u101 Z2000 101),Z3173,Z5191⟩⟩,⟨⟨⟨(R Z349 u72 72),Z5453,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1354,Z7351,Z1354,Z1354⟩,(R u112 (R u108 Z2480 108) 112),Z3460⟩,⟨⟨Z670,(R Z5757 u100 100),Z670,Z670⟩,Z1541,Z2792,Z3818⟩,⟨⟨(R u65 Z866 65),Z6122,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1873 37),(R u121 Z2932 121),Z5087⟩,⟨⟨Z1134,(R (R Z6944 u6 6) u70 70),Z1134,Z1134⟩,(R u108 (R u98 Z2154 98) 108),Z3204,Z5283⟩⟩,⟨⟨⟨Z459,Z5501,Z459,Z459⟩,(R u91 Z1389 91),(R u52 Z2600 52),Z3539⟩,⟨⟨Z710,Z5814,Z710,Z710⟩,(R u91 Z1584 91),Z2813,Z3874⟩,⟨⟨Z924,Z6704,Z924,Z924⟩,(R u101 Z1901 101),(R u57 Z2956 57),(R Z5117 u100 100)⟩,⟨⟨Z1182,(R (R (R Z6965 u6 6) u70 70) u85 85),Z1182,Z1182⟩,(R u112 (R u108 Z2261 108) 112),Z3259,Z5335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5404,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1221 8),(R (R Z7001 u6 6) u70 70),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R Z2350 u48 48),Z3303⟩,⟨⟨(R u91 Z544 91),Z5580,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1470,(R u52 Z2659 52),Z3663⟩,⟨⟨Z755,(R (R Z6036 u6 6) u70 70),Z755,Z755⟩,Z1646,(R u52 Z2865 52),Z4614⟩,⟨⟨Z989,(R (R Z6906 u6 6) u70 70),Z989,Z989⟩,(R u37 Z1972 37),(R u57 Z3112 57),Z5161⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),Z5430,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u100 100)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7029 u6 6) u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u112 Z2418 112),Z3388⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z5699,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,Z1510,(R u101 Z2738 101),Z3752⟩,⟨⟨(R u8 Z779 8),(R (R Z6072 u6 6) u70 70),(R u8 Z779 8),(R u8 Z779 8)⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),Z2895,Z5069⟩,⟨⟨Z1096,(R (R Z6927 u6 6) u70 70),Z1096,Z1096⟩,(R (R Z2060 u72 72) u100 100),Z3181,Z5204⟩⟩,⟨⟨⟨(R u8 Z362 8),(R Z5465 u100 100),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1358,(R Z7582 u85 85),Z1358,Z1358⟩,(R u121 Z2529 121),Z3491⟩,⟨⟨Z675,(R Z5776 u100 100),Z675,Z675⟩,Z1547,Z2796,Z3823⟩,⟨⟨Z904,Z6354,Z904,Z904⟩,(R u37 Z1880 37),(R u121 Z2936 121),(R Z5092 u100 100)⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z6948 u6 6) u70 70),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u108 (R u98 Z2158 98) 108),Z3208,Z5308⟩⟩,⟨⟨⟨Z475,Z5506,Z475,Z475⟩,(R u27 Z1395 27),(R Z2641 u116 116),Z3574⟩,⟨⟨(R Z721 u70 70),Z5853,(R Z721 u70 70),(R Z721 u70 70)⟩,(R u91 Z1591 91),Z2829,Z3879⟩,⟨⟨(R Z933 u66 66),(R (R Z6886 u6 6) u70 70),(R Z933 u66 66),(R Z933 u66 66)⟩,(R u37 Z1907 37),(R u121 Z2977 121),Z5125⟩,⟨⟨Z1194,(R (R (R Z6970 u6 6) u70 70) u85 85),Z1194,Z1194⟩,Z2276,Z3264,Z5358⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5377 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1199,(R (R Z6977 u6 6) u70 70),Z1199,Z1199⟩,(R u101 Z2307 101),Z3271⟩,⟨⟨Z495,Z5538,Z495,Z495⟩,(R u91 Z1422 91),(R u52 Z2648 52),Z3594⟩,⟨⟨Z728,Z5864,Z728,Z728⟩,Z1603,Z2854,Z4122⟩,⟨⟨(R u27 Z945 27),(R (R Z6892 u6 6) u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 (R u98 Z1936 98) 101),(R u121 Z2982 121),Z5135⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5412,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1236,(R (R Z7008 u6 6) u70 70),Z1236,Z1236⟩,(R u112 Z2358 112),Z3317⟩,⟨⟨(R u91 Z557 91),Z5594,(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1495 u85 85),(R u52 Z2664 52),Z3690⟩,⟨⟨Z763,(R (R Z6046 u6 6) u70 70),Z763,Z763⟩,Z1653,Z2873,Z4727⟩,⟨⟨(R u68 Z1021 68),(R (R Z6914 u6 6) u70 70),(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u101 Z1987 101),(R u121 Z3138 121),Z5183⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5441,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1307,Z7087,Z1307,Z1307⟩,(R u112 (R u108 Z2467 108) 112),Z3436⟩,⟨⟨Z621,(R Z5713 u100 100),Z621,Z621⟩,Z1517,Z2775,Z3763⟩,⟨⟨(R u112 Z813 112),(R (R Z6090 u6 6) u70 70),(R u112 Z813 112),(R u112 Z813 112)⟩,Z1788,(R Z2906 u116 116),(R Z5078 u100 100)⟩,⟨⟨Z1104,(R (R Z6934 u6 6) u70 70),Z1104,Z1104⟩,(R Z2112 u97 97),Z3192,Z5219⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5477,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1381 91),(R u98 Z2577 98),Z3517⟩,⟨⟨Z684,(R Z5785 u100 100),Z684,Z684⟩,Z1552,Z2801,Z3858⟩,⟨⟨Z911,Z6470,Z911,Z911⟩,(R u101 Z1889 101),(R u121 Z2943 121),Z5101⟩,⟨⟨Z1152,(R (R Z6956 u6 6) u70 70),Z1152,Z1152⟩,(R u108 Z2201 108),Z3234,Z5318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5381 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u8 Z1204 8),(R (R Z6983 u6 6) u70 70),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u101 Z2316 101),Z3279⟩,⟨⟨(R Z507 u66 66),Z5555,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u91 Z1426 91),(R u52 Z2652 52),Z3615⟩,⟨⟨Z745,Z5869,Z745,Z745⟩,Z1634,Z2858,Z4419⟩,⟨⟨(R u91 Z971 91),(R (R Z6898 u6 6) u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1959 37),(R u121 (R u91 Z3038 91) 121),(R Z5149 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5416,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1245,(R (R Z7014 u6 6) u70 70),Z1245,Z1245⟩,Z2382,Z3325⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5648,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,Z1502,Z2700,Z3708⟩,⟨⟨Z770,(R (R Z6054 u6 6) u70 70),Z770,Z770⟩,Z1657,(R u52 Z2877 52),Z5047⟩,⟨⟨(R u68 Z1032 68),(R (R Z6918 u6 6) u70 70),(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u101 Z1997 101),Z3155,Z5188⟩⟩,⟨⟨⟨Z326,Z5450,Z326,Z326⟩,⟨Z1347,Z7137,Z1347,Z1347⟩,(R u112 (R u108 Z2474 108) 112),Z3446⟩,⟨⟨Z666,Z5750,Z666,Z666⟩,Z1537,Z2779,Z3814⟩,⟨⟨(R Z824 u72 72),(R (R Z6098 u6 6) u70 70),(R Z824 u72 72),(R Z824 u72 72)⟩,(R Z1817 u97 97),(R u57 Z2915 57),Z5084⟩,⟨⟨Z1113,(R (R Z6940 u6 6) u70 70),Z1113,Z1113⟩,(R u108 Z2144 108),Z3199,(R Z5237 u100 100)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5496,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1385 91),(R u98 Z2587 98),Z3524⟩,⟨⟨Z700,Z5811,Z700,Z700⟩,(R u27 Z1566 27),Z2805,Z3866⟩,⟨⟨Z918,Z6590,Z918,Z918⟩,(R u101 Z1895 101),(R u57 Z2950 57),Z5113⟩,⟨⟨Z1169,(R (R (R Z6960 u6 6) u70 70) u85 85),Z1169,Z1169⟩,(R u108 Z2253 108),Z3252,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5388,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1214,(R (R Z6989 u6 6) u70 70),Z1214,Z1214⟩,Z2325,Z3294⟩,⟨⟨(R u27 Z522 27),Z5577,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1447,(R u52 Z2656 52),Z3649⟩,⟨⟨Z752,(R (R Z6030 u6 6) u70 70),Z752,Z752⟩,Z1641,Z2862,Z4546⟩,⟨⟨(R u91 Z980 91),(R (R Z6902 u6 6) u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1969 37),(R Z3075 u44 44),(R Z5154 u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),Z5426,(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u72 72) u100 100)⟩,⟨(R Z1252 u72 72),(R (R Z7025 u6 6) u70 70),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R Z2407 u48 48),Z3382⟩,⟨⟨(R u68 Z602 68),Z5678,(R u68 Z602 68),(R u68 Z602 68)⟩,Z1506,(R u101 Z2729 101),Z3746⟩,⟨⟨Z774,(R (R Z6066 u6 6) u70 70),Z774,Z774⟩,(R (R u98 (R Z1759 u97 97) 98) u100 100),Z2889,(R Z5063 u100 100)⟩,⟨⟨Z1067,(R (R Z6923 u6 6) u70 70),Z1067,Z1067⟩,Z2009,Z3174,Z5192⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z5454 u100 100),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1355,Z7372,Z1355,Z1355⟩,(R u112 Z2485 112),Z3465⟩,⟨⟨Z671,(R Z5759 u100 100),Z671,Z671⟩,Z1544,Z2793,Z3820⟩,⟨⟨(R Z878 u85 85),Z6136,(R Z878 u85 85),(R Z878 u85 85)⟩,(R u37 Z1875 37),(R u121 Z2933 121),Z5089⟩,⟨⟨Z1136,(R (R Z6945 u6 6) u70 70),Z1136,Z1136⟩,(R u108 Z2155 108),Z3205,Z5303⟩⟩,⟨⟨⟨Z465,Z5503,Z465,Z465⟩,(R u91 Z1391 91),Z2632,Z3540⟩,⟨⟨Z713,Z5815,Z713,Z713⟩,(R u91 Z1585 91),Z2815,Z3875⟩,⟨⟨Z927,Z6706,Z927,Z927⟩,(R u101 Z1902 101),(R u121 Z2973 121),Z5119⟩,⟨⟨Z1183,(R (R (R Z6966 u6 6) u70 70) u85 85),Z1183,Z1183⟩,(R u112 (R u108 Z2262 108) 112),Z3260,Z5338⟩⟩⟩,⟨⟨⟨⟨Z88,Z5405,Z88,Z88⟩,⟨Z1229,(R (R Z7003 u6 6) u70 70),Z1229,Z1229⟩,(R Z2351 u48 48),(R u112 Z3306 112)⟩,⟨⟨(R u91 Z546 91),Z5582,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1476,(R u52 Z2660 52),Z3666⟩,⟨⟨Z757,(R (R Z6038 u6 6) u70 70),Z757,Z757⟩,Z1647,(R u52 Z2866 52),Z4694⟩,⟨⟨(R u52 Z1002 52),(R (R Z6908 u6 6) u70 70),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u37 Z1973 37),(R u57 Z3118 57),Z5162⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5431,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7030 u6 6) u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2434,Z3390⟩,⟨⟨(R u68 Z608 68),Z5702,(R u68 Z608 68),(R u68 Z608 68)⟩,Z1511,(R u101 Z2740 101),Z3754⟩,⟨⟨Z780,(R (R Z6078 u6 6) u70 70),Z780,Z780⟩,(R u98 (R (R Z1763 u66 66) u97 97) 98),Z2899,Z5070⟩,⟨⟨Z1097,(R (R Z6929 u6 6) u70 70),Z1097,Z1097⟩,(R u57 Z2067 57),Z3182,Z5205⟩⟩,⟨⟨⟨(R u8 Z363 8),(R Z5469 u100 100),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1377 27),Z7665,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2541,Z3493⟩,⟨⟨Z677,(R Z5779 u100 100),Z677,Z677⟩,Z1548,Z2797,Z3824⟩,⟨⟨Z906,(R Z6402 u85 85),Z906,Z906⟩,(R u37 Z1882 37),(R u121 Z2937 121),Z5097⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R (R Z6950 u6 6) u70 70),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,(R u98 Z2161 98),Z3210,Z5309⟩⟩,⟨⟨⟨Z478,Z5507,Z478,Z478⟩,(R u27 Z1397 27),(R Z2642 u116 116),Z3575⟩,⟨⟨(R Z722 u70 70),Z5854,(R Z722 u70 70),(R Z722 u70 70)⟩,(R u91 Z1592 91),Z2830,Z3880⟩,⟨⟨(R Z934 u66 66),(R (R Z6887 u6 6) u70 70),(R Z934 u66 66),(R Z934 u66 66)⟩,(R u37 Z1908 37),(R u121 Z2978 121),Z5127⟩,⟨⟨(R Z1195 u85 85),(R (R Z6971 u6 6) u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u37 Z2278 37),Z3265,Z5359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5378 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1200 u85 85),(R (R Z6979 u6 6) u70 70),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z2310 101),Z3273⟩,⟨⟨Z497,(R Z5545 u100 100),Z497,Z497⟩,(R u91 Z1423 91),(R u52 Z2649 52),Z3595⟩,⟨⟨Z733,Z5865,Z733,Z733⟩,Z1606,Z2855,Z4294⟩,⟨⟨(R u91 Z964 91),(R (R Z6893 u6 6) u70 70),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 (R u98 Z1937 98) 101),(R u57 (R u27 Z3003 27) 57),Z5136⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5413,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1238,(R (R Z7010 u6 6) u70 70),Z1238,Z1238⟩,(R u112 Z2367 112),Z3319⟩,⟨⟨(R u91 Z558 91),(R Z5598 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1499 u85 85),(R u52 Z2665 52),Z3691⟩,⟨⟨Z765,(R (R Z6048 u6 6) u70 70),Z765,Z765⟩,Z1654,Z2874,Z4730⟩,⟨⟨Z1026,(R (R Z6915 u6 6) u70 70),Z1026,Z1026⟩,(R u101 Z1988 101),(R u121 Z3142 121),Z5184⟩⟩,⟨⟨⟨Z300,Z5443,Z300,Z300⟩,⟨Z1324,(R Z7099 u85 85),Z1324,Z1324⟩,(R u112 (R u108 Z2468 108) 112),Z3441⟩,⟨⟨Z640,Z5747,Z640,Z640⟩,Z1519,Z2776,Z3810⟩,⟨⟨Z815,(R (R Z6092 u6 6) u70 70),Z815,Z815⟩,(R (R Z1813 u97 97) u100 100),(R Z2907 u116 116),Z5079⟩,⟨⟨Z1106,(R (R Z6935 u6 6) u70 70),Z1106,Z1106⟩,Z2117,Z3193,Z5221⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5478,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1382 91),(R u98 Z2584 98),Z3519⟩,⟨⟨Z687,(R Z5786 u100 100),Z687,Z687⟩,(R u27 Z1559 27),Z2802,Z3860⟩,⟨⟨Z913,Z6482,Z913,Z913⟩,(R u101 Z1891 101),(R u121 Z2945 121),(R Z5105 u100 100)⟩,⟨⟨Z1158,(R (R Z6957 u6 6) u70 70),Z1158,Z1158⟩,(R u108 Z2203 108),Z3239,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1205,(R (R Z6984 u6 6) u70 70),Z1205,Z1205⟩,(R u101 Z2317 101),Z3282⟩,⟨⟨(R Z509 u66 66),Z5556,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u91 Z1427 91),(R u52 Z2653 52),Z3620⟩,⟨⟨Z747,Z5870,Z747,Z747⟩,Z1635,Z2859,Z4467⟩,⟨⟨(R u91 Z973 91),(R (R Z6899 u6 6) u70 70),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1960 37),(R u121 (R u91 Z3040 91) 121),(R Z5151 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5417,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1248 u72 72),(R (R Z7015 u6 6) u70 70),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2401,Z3326⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5649,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,Z1503,(R u37 Z2703 37),Z3710⟩,⟨⟨Z771,(R (R Z6056 u6 6) u70 70),Z771,Z771⟩,Z1658,(R u52 Z2878 52),Z5052⟩,⟨⟨(R Z1037 u116 116),(R (R (R Z6919 u6 6) u70 70) u85 85),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u101 Z1998 101),Z3158,Z5189⟩⟩,⟨⟨⟨(R Z347 u72 72),Z5451,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1350,Z7140,Z1350,Z1350⟩,(R u112 (R u108 Z2478 108) 112),Z3447⟩,⟨⟨Z668,Z5751,Z668,Z668⟩,Z1538,Z2790,Z3816⟩,⟨⟨(R u1 Z836 1),(R (R Z6100 u6 6) u70 70),(R u1 Z836 1),(R u1 Z836 1)⟩,(R u52 Z1824 52),(R u121 Z2930 121),Z5085⟩,⟨⟨(R Z1121 u6 6),(R (R Z6941 u6 6) u70 70),(R Z1121 u6 6),(R Z1121 u6 6)⟩,(R u108 (R u98 Z2145 98) 108),Z3201,Z5281⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5499,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1387 91),(R Z2589 u116 116),Z3525⟩,⟨⟨Z703,Z5812,Z703,Z703⟩,(R u27 Z1571 27),Z2806,Z3868⟩,⟨⟨Z920,Z6618,Z920,Z920⟩,(R u101 Z1896 101),(R u57 Z2952 57),Z5115⟩,⟨⟨Z1180,(R (R (R Z6962 u6 6) u70 70) u85 85),Z1180,Z1180⟩,(R u112 (R u108 Z2255 108) 112),Z3257,Z5326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5389,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1215 8),(R (R Z6990 u6 6) u70 70),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2329,Z3299⟩,⟨⟨(R u27 Z531 27),Z5578,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1455,(R u52 Z2657 52),Z3656⟩,⟨⟨Z753,(R (R Z6032 u6 6) u70 70),Z753,Z753⟩,Z1643,Z2863,Z4551⟩,⟨⟨(R u91 Z982 91),(R (R (R Z6904 u6 6) u70 70) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 Z1970 37),(R Z3100 u116 116),(R Z5155 u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),Z5427,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u100 100)⟩,⟨(R Z1253 u72 72),(R (R Z7026 u6 6) u70 70),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u112 Z2411 112),Z3384⟩,⟨⟨(R u108 Z604 108),Z5695,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1507,(R u101 Z2732 101),Z3747⟩,⟨⟨Z775,(R (R Z6068 u6 6) u70 70),Z775,Z775⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),Z2893,Z5065⟩,⟨⟨Z1068,(R (R Z6924 u6 6) u70 70),Z1068,Z1068⟩,Z2011,Z3178,Z5193⟩⟩,⟨⟨⟨Z352,Z5460,Z352,Z352⟩,⟨Z1356,(R Z7572 u85 85),Z1356,Z1356⟩,(R u121 Z2516 121),Z3488⟩,⟨⟨Z672,(R Z5774 u100 100),Z672,Z672⟩,Z1545,Z2794,Z3821⟩,⟨⟨Z883,Z6158,Z883,Z883⟩,(R u37 Z1876 37),(R u121 Z2934 121),Z5090⟩,⟨⟨Z1139,(R (R (R Z6946 u6 6) u70 70) u85 85),Z1139,Z1139⟩,(R u108 Z2156 108),Z3206,Z5305⟩⟩,⟨⟨⟨Z469,Z5504,Z469,Z469⟩,(R u91 Z1392 91),Z2633,Z3564⟩,⟨⟨(R Z718 u70 70),Z5816,(R Z718 u70 70),(R Z718 u70 70)⟩,(R u91 Z1586 91),Z2824,Z3876⟩,⟨⟨(R Z930 u66 66),(R (R Z6884 u6 6) u70 70),(R Z930 u66 66),(R Z930 u66 66)⟩,(R u101 (R Z1904 u97 97) 101),(R u121 Z2974 121),Z5122⟩,⟨⟨Z1184,(R (R (R Z6968 u6 6) u70 70) u85 85),Z1184,Z1184⟩,(R u112 (R u108 Z2268 108) 112),Z3262,(R Z5353 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5408,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1231,(R (R Z7004 u6 6) u70 70),Z1231,Z1231⟩,(R Z2352 u48 48),(R u112 Z3307 112)⟩,⟨⟨(R u91 Z550 91),Z5584,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1477,(R u52 Z2661 52),Z3668⟩,⟨⟨Z758,(R (R Z6040 u6 6) u70 70),Z758,Z758⟩,Z1649,Z2867,Z4710⟩,⟨⟨(R Z1010 u4 4),(R (R Z6909 u6 6) u70 70),(R Z1010 u4 4),(R Z1010 u4 4)⟩,(R u37 Z1974 37),(R u121 Z3132 121),Z5163⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5432,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7034 u6 6) u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u112 (R u108 Z2462 108) 112),Z3392⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z5703,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,Z1512,Z2753,Z3755⟩,⟨⟨(R u8 Z782 8),(R (R Z6080 u6 6) u70 70),(R u8 Z782 8),(R u8 Z782 8)⟩,Z1765,Z2900,Z5073⟩,⟨⟨Z1099,(R (R Z6930 u6 6) u70 70),Z1099,Z1099⟩,(R u121 Z2100 121),Z3183,(R Z5212 u100 100)⟩⟩,⟨⟨⟨(R u8 Z373 8),(R Z5471 u100 100),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1378 91),Z7771,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u52 Z2554 52),Z3495⟩,⟨⟨Z678,(R Z5780 u100 100),Z678,Z678⟩,Z1549,Z2798,Z3825⟩,⟨⟨Z908,(R Z6438 u85 85),Z908,Z908⟩,(R u37 Z1883 37),(R u121 Z2938 121),Z5098⟩,⟨⟨(R Z1147 u70 70),(R (R Z6951 u6 6) u70 70),(R Z1147 u70 70),(R Z1147 u70 70)⟩,Z2170,Z3211,Z5312⟩⟩,⟨⟨⟨Z484,Z5508,Z484,Z484⟩,(R u27 Z1403 27),(R Z2644 u116 116),Z3589⟩,⟨⟨(R Z723 u70 70),Z5857,(R Z723 u70 70),(R Z723 u70 70)⟩,(R u91 Z1596 91),Z2838,Z3881⟩,⟨⟨(R Z935 u66 66),(R (R (R Z6888 u6 6) u70 70) u85 85),(R Z935 u66 66),(R Z935 u66 66)⟩,(R u37 Z1913 37),(R u121 Z2979 121),(R Z5128 u100 100)⟩,⟨⟨(R Z1196 u85 85),(R (R Z6973 u6 6) u70 70),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u37 Z2285 37),Z3266,Z5360⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16614 ok16614)
