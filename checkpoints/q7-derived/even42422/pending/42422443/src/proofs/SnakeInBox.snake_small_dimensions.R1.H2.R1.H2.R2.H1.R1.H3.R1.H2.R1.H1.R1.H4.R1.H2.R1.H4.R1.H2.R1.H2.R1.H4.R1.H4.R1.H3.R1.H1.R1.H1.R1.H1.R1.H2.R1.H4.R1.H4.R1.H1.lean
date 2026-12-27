import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s31191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 990906275821486160) (lf 57349)) (node (lf 811043) (lf 900827140340645946) (lf 811043) (lf 811043)) (node (lf 4362592303) (lf 1062924286836965384) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425509) (lf 8560280119092047478796) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9740205152082650513412) (lf 3178833) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1044928033423917192) (lf 1144050657881211000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 1044938474622779443) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943843) (lf 1071934785230585870) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 756688309610414104) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482931) (lf 9371846795140289593372) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 6051198663690790535176) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 1044919782925172762) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569883) (lf 878296496611885096) (lf 51131384569883) (lf 51131384569883)) (node (lf 8254906427) (lf 9297996778346138517550) (lf 8254906427) (lf 8254906427)) (node (lf 139103322218653) (lf 990866693402886152) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180221) (lf 12617515068) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597575) (lf 3440927) (lf 15570305128) (lf 1597575)) (node (lf 99517145063587) (lf 1035935129564659776) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 98415820701710) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 7674539167076483022862) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11611119757) (lf 3277149) (lf 11611119757) (lf 11611119757)) (node (lf 4094009381) (lf 7895918118056491204636) (lf 4094009381) (lf 4094009381)) (node (lf 1679499) (lf 990906273405468723) (lf 1679499) (lf 1679499)) (node (lf 1067481769849749676) (lf 846758098370002964) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671562903) (lf 756690508633669660) (lf 10671562903) (lf 10671562903)) (node (lf 6936804533563976614036) (lf 7379508364282998194206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120960574963860) (lf 8117261021547782684680) (lf 120960574963860) (lf 120960574963860)) (node (lf 16443547861) (lf 990876589007536154) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861589) (lf 878297596391964716) (lf 12684861589) (lf 12684861589)) (node (lf 68723839311931) (lf 8265006138411358617658) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862875) (lf 7305577262904345001996) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824383) (lf 114357799878724) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1144024264971190339) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868501719538221060) (lf 1044916484390150164) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047258185) (lf 8781496933888400261134) (lf 7047258185) (lf 7047258185))) (node (node (lf 14026924169) (lf 3408231) (lf 14026924169) (lf 14026924169)) (node (lf 130304812884109) (lf 8264916049926136627228) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 15972884590) (lf 1695823) (lf 1695823)) (node (lf 909421) (lf 114359142055956) (lf 909421) (lf 909421))) (node (node (lf 1261038683667202056) (lf 963877533110681628) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1466535) (lf 8486403086197690269736) (lf 1466535) (lf 1466535)) (node (lf 6241869907) (lf 8560136001704948105224) (lf 6241869907) (lf 6241869907)) (node (lf 13872496543863466164280) (lf 108862657576996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12819095707) (lf 1116987274916986924) (lf 12819095707) (lf 12819095707)) (node (lf 68723570745373) (lf 9371900862525073948744) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329693) (lf 7674584201973245181964) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023611969) (lf 1062977062656868420) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 1117015865977405536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 990876586591281178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 8191291195521168441358) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 3154485289) (lf 7084387479601361141788) (lf 3154485289) (lf 3154485289)) (node (lf 13893165199) (lf 7674476113383164837896) (lf 13893165199) (lf 13893165199)) (node (lf 1007715) (lf 999880489727410196) (lf 1007715) (lf 1007715))) (node (node (lf 10404369013426366930962) (lf 878297595452440606) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639529) (lf 9297996777246626889772) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817045) (lf 8781541966586139164680) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 1071946879858491428) (lf 16980598971) (lf 16980598971))) (node (node (lf 1581215) (lf 1135014320159031342) (lf 1581215) (lf 1581215)) (node (lf 106115557138589) (lf 806221308240166920) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 7674737324360576057356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293443) (lf 13288603718) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286727) (lf 3490067) (lf 1071971069114302544) (lf 286727)) (node (lf 1351717) (lf 1116994971498381370) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 846775145632071692) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 8781695091172493295628) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13490135177) (lf 3342673) (lf 13490135177) (lf 13490135177)) (node (lf 3959808035) (lf 7084252369413516525592) (lf 3959808035) (lf 3959808035)) (node (lf 1044949476249747592) (lf 2023492) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501029) (lf 84672327663636) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822122132367603810436) (lf 878297595049787416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 7674512142180183867400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 8560181047596826542106) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569869) (lf 878304193193394216) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001528627387) (lf 7379535397975390371892) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811344028) (lf 8781695088973470040072) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664395965) (lf 990900775847247940) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335443) (lf 3309861) (lf 8560289170271767347292) (lf 1335443)) (node (lf 125906229436579) (lf 1135014321366990912) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575997) (lf 9530433550) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266394310) (lf 693632416530776078) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 25840603750407) (lf 3318163) (lf 25840603750407) (lf 25840603750407)) (node (lf 7315234829) (lf 6420223628153316507676) (lf 7315234829) (lf 7315234829)) (node (lf 1695883) (lf 999913474472263760) (lf 1695883) (lf 1695883)) (node (lf 1957999) (lf 8781496937186935144468) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 878296495806578716) (lf 10671546503) (lf 10671546503)) (node (lf 9002857884217955877012) (lf 6862963506918730334248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 8781343808202534502408) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 846766894463025188) (lf 991351) (lf 991351))) (node (node (lf 14832607389) (lf 878304193461829676) (lf 14832607389) (lf 14832607389)) (node (lf 33539064438813) (lf 9371846811632964010042) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862815) (lf 8559955859918876213260) (lf 140202833862815) (lf 140202833862815)) (node (lf 1148555360443547838) (lf 15838576708) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1026937272601968724) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1071938082557026324) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 990869989521653774) (lf 8121032745) (lf 8121032745))) (node (node (lf 1712265) (lf 3309929) (lf 1712265) (lf 1712265)) (node (lf 1062952877763625100) (lf 7084333436405832597532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 2023552) (lf 6375989319) (lf 6375989319)) (node (lf 8657952849) (lf 8707800032884510294036) (lf 8657952849) (lf 8657952849))) (node (node (lf 10268876937) (lf 1026927927893983260) (lf 10268876937) (lf 10268876937)) (node (lf 2023615) (lf 8486529186987256873000) (lf 2023615) (lf 2023615)) (node (lf 8255135771) (lf 9127362568) (lf 8255135771) (lf 8255135771)) (node (lf 1121531563521933496) (lf 114360215797796) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12819095695) (lf 1144008872681259052) (lf 12819095695) (lf 12819095695)) (node (lf 95509714816837451367415836) (lf 9371954905720602493000) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1585337444088922192) (lf 846753700323491852) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 8658067553) (lf 129750962896964) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 7046766629) (lf 1144037463741677664) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 98417297096740) (lf 1646665) (lf 1646665)) (node (lf 1117020815994978472) (lf 122055320911886) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 385065) (lf 9150422815860589019164) (lf 385065) (lf 385065)) (node (lf 1712209) (lf 630578723212591112) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 738675005847797786) (lf 2056437) (lf 2056437))) (node (node (lf 120407060603027) (lf 878307491057238046) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416622745) (lf 9371810775139363586092) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 8191291192222633558024) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 1044938474622844988) (lf 16846250171) (lf 16846250171))) (node (node (lf 15100780697) (lf 864790093830291508) (lf 15100780697) (lf 15100780697)) (node (lf 139101174472861) (lf 806229004821676040) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430971973) (lf 114358605185036) (lf 59930430971973) (lf 59930430971973)) (node (lf 3383707) (lf 8560289158177139441734) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 130856648556636) (lf 1106053)) (node (lf 55528894308389) (lf 1144021520219095098) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 12013633548) (lf 12953575611) (lf 12953575611)) (node (lf 1099005867797004452) (lf 7305577264003856629774) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1171595) (lf 3359063) (lf 1171595) (lf 1171595)) (node (lf 1342130966160048162) (lf 8264916047727113371672) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876623) (lf 135805256138820) (lf 876623) (lf 876623)) (node (lf 130307900350637) (lf 693635715065659412) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 7822230220957885309060) (lf 954870333587488792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568007182266614972436) (lf 9150611967044938924060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327672045637) (lf 8559955857719852957704) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 936833393478991898) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832345243) (lf 954870334661230632) (lf 14832345243) (lf 14832345243)) (node (lf 1126004373065261234) (lf 8265006135112823734324) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1826911) (lf 1071931486695702536) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 1071965570347876420) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1071986462277091436) (lf 1089541)) (node (lf 125906229469349) (lf 963880284506996808) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115624304824) (lf 98416223354900) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 8117306060842591354894) (lf 1908841) (lf 1908841))) (node (node (lf 1216014783430647814) (lf 3514795) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4094009357) (lf 7379454319987958022172) (lf 4094009357) (lf 4094009357)) (node (lf 1794187) (lf 1071971067906097203) (lf 1794187) (lf 1794187)) (node (lf 8523735087) (lf 990873288056537108) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 837755301926486044) (lf 1253401) (lf 1253401)) (node (lf 319511) (lf 9297969753449839362088) (lf 319511) (lf 319511)) (node (lf 122609976533143) (lf 7674584199774221926408) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040055) (lf 936838887815807012) (lf 2040055) (lf 2040055))) (node (node (lf 121508719730829) (lf 900827139401121836) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977629) (lf 9150593972437638709312) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194702) (lf 693631312992616460) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8658083965) (lf 1044956066809086020) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 11074183301) (lf 11074183301)) (node (lf 6912598055) (lf 1135023667417153620) (lf 6912598055) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 98416626008090) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659625) (lf 1071934784022282254) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (node (lf 7449468943) (lf 6862999529118679597084) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 120954869743667) (lf 6375989263) (lf 6375989263)) (node (lf 8657936465) (lf 122055723565076) (lf 8657936465) (lf 8657936465))) (node (node (lf 828746454143238280) (lf 1134992877333479452) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 1062924286098440200) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 120957285662756) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 864786795295408174) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187741) (lf 9372062992111659581512) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101321425) (lf 8707709956493916209164) (lf 15101321425) (lf 15101321425)) (node (lf 8658034753) (lf 8191291226307494019142) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 7046766601) (lf 1135032463510175844) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874311) (lf 11006271524) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255283307) (lf 9530507278) (lf 8255283307) (lf 8255283307))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 532525) (lf 7822284264148849655836) (lf 532525) (lf 532525)) (node (lf 14027448521) (lf 639585918440816648) (lf 14027448521) (lf 14027448521)) (node (lf 2056439) (lf 8191093043734633545754) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 1026907585788018718) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 8265096202707324796972) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 122054918258696) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 108864268189756) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1581209) (lf 1008913530995081268) (lf 1581209) (lf 1581209)) (node (lf 139100905906333) (lf 135798813392904) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930162274341) (lf 936825696897597452) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326217) (lf 120960238452816) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 130856782774366) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 1008911878976176192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 76974404296716) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616135) (lf 8559955861018387841038) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 147337511018500) (lf 3539287) (lf 147337511018500) (lf 147337511018500)) (node (lf 368677) (lf 7822284261949826400280) (lf 368677) (lf 368677)) (node (lf 1695949) (lf 936857586157355078) (lf 1695949) (lf 1695949)) (node (lf 130307497500845) (lf 90169885884436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838675991) (lf 1135014318682636312) (lf 5838675991) (lf 5838675991)) (node (lf 103915996881045) (lf 6641602572536254922782) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879316) (lf 693629113969360904) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114357) (lf 129752707727386) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186381) (lf 1116999921246863400) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 8265042163909842763828) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 639588121490604044) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634747966) (lf 999913472794427460) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 1117002668079775816) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 1112503467102568468) (lf 1728707) (lf 1728707)) (node (lf 8121032807) (lf 7305757407988951777294) (lf 8121032807) (lf 8121032807))) (node (node (lf 7600842271574514024582) (lf 3424613) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 59927477723149) (lf 9150341751067296202780) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906513101) (lf 15570722920) (lf 15906513101) (lf 15906513101)) (node (lf 1144045712696787118) (lf 81372450947092) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1261021641035644936) (lf 900805696709787676) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1515687) (lf 9298023796645367906344) (lf 1515687) (lf 1515687)) (node (lf 1108007568553853078) (lf 738665114269679624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 1062939679261229092) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 1008913530458210348) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311901) (lf 9372062987713613070400) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 8559982881516640485388) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808609) (lf 1044957166320730180) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 15503532199) (lf 1026943869671735392) (lf 15503532199) (lf 15503532199)) (node (lf 127007083520135) (lf 10335182874) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899593) (lf 8191246159524894654478) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 131404458745999) (lf 8264952078723155656732) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 135805256335464) (lf 16040730831) (lf 16040730831)) (node (lf 1056873) (lf 9933160468) (lf 1056873) (lf 1056873))) (node (node (lf 50029859676187) (lf 756691608145297438) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639541) (lf 9371756731943835041836) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 108860778528776) (lf 14698569883) (lf 14698569883)) (node (lf 8255266875) (lf 130852890460196) (lf 8255266875) (lf 8255266875))) (node (node (lf 12953313437) (lf 1008901983371526190) (lf 12953313437) (lf 12953313437)) (node (lf 139100906021045) (lf 9150621013826612281444) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181475939) (lf 990868890010025996) (lf 7181475939) (lf 7181475939)) (node (lf 3187075) (lf 122059079008326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666164743) (lf 3342663) (lf 22541666164743) (lf 22541666164743)) (node (lf 128105521160357) (lf 1135033563021803622) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 135800692932644) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007723) (lf 990869991937769486) (lf 1007723) (lf 1007723))) (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (node (lf 434227) (lf 7822320292945868685340) (lf 434227) (lf 434227)) (node (lf 1008921229322191048) (lf 8559928836122088685576) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 8560136011600552755226) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025429) (lf 1135014319085289502) (lf 33537051025429) (lf 33537051025429)) (node (lf 9150449853405299277976) (lf 9371954890327439704108) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928845) (lf 9127854088) (lf 123709890928845) (lf 123709890928845)) (node (lf 114852675792889672658419772) (lf 122058407919676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1008911880251736216) (lf 1135014320561684532) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 9298023808194401632412) (lf 990866690986631176) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 107598382910851810972958756) (lf 129751768203276) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260685) (lf 130855843250256) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 8560289163674697580624) (lf 155653)) (node (lf 11208532131) (lf 1008908580441292858) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 98415418540040) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 990868892426141708) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9740205152083657170950) (lf 3211601) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1044936279962468488) (lf 1144052853146370172) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 1071960072789655603) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 6936669407425293664276) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136348821) (lf 878294296514854936) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532083) (lf 8265096193911231774748) (lf 1532083) (lf 1532083)) (node (lf 14698602707) (lf 6936642379230459625480) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 1062934181703090202) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537050976269) (lf 878297596123529256) (lf 33537050976269) (lf 33537050976269)) (node (lf 8254873627) (lf 9298023799943902789678) (lf 8254873627) (lf 8254873627)) (node (lf 139103053717661) (lf 8560289124092278980616) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 8560280145480326545468) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1204363) (lf 3490079) (lf 130857722298476) (lf 1204363)) (node (lf 125905424130211) (lf 1116998270033264704) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 936847138313863182) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 84671925010446) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758734477) (lf 3342685) (lf 13758734477) (lf 13758734477)) (node (lf 3020201997) (lf 8264852999531353325596) (lf 3020201997) (lf 3020201997)) (node (lf 1695939) (lf 990906279244038224) (lf 1695939) (lf 1695939)) (node (lf 1135037413930401964) (lf 103364025614356) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14429659287) (lf 756690503801831452) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 7379535385880762466334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154714497172) (lf 8191047997842755108872) (lf 134154714497172) (lf 134154714497172)) (node (lf 16443547829) (lf 8560289133987883630618) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832345237) (lf 810742500255236140) (lf 14832345237) (lf 14832345237)) (node (lf 33539064504365) (lf 8412580091001303466042) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 7674512144379207122956) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 14764703812) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 1144024269602144328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 1044933529773604884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258153) (lf 891790796243107854) (lf 7047258153) (lf 7047258153))) (node (node (lf 1712271) (lf 3424615) (lf 1712271) (lf 1712271)) (node (lf 103365704188044) (lf 9150359765465805717532) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436465223) (lf 1048627) (lf 5436465223) (lf 5436465223)) (node (lf 8657952873) (lf 8117504222524730900500) (lf 8657952873) (lf 8657952873))) (node (node (lf 10268893333) (lf 1008892087766876188) (lf 10268893333) (lf 10268893333)) (node (lf 1466519) (lf 9150485872852442087464) (lf 1466519) (lf 1466519)) (node (lf 8255152219) (lf 8781496930589865377800) (lf 8255152219) (lf 8255152219)) (node (lf 13872528070710259417144) (lf 8117459195324550135844) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14966579355) (lf 1116999921515298860) (lf 14966579355) (lf 14966579355)) (node (lf 95507501207548606221221916) (lf 8412724213885960978504) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329681) (lf 90169349013516) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658067577) (lf 1071984262045827140) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1135030260728823904) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 1044919782925033498) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425576) (lf 8560226076996030562318) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362461229) (lf 7379535384781250838556) (lf 4362461229) (lf 4362461229)) (node (lf 16040845519) (lf 76974940848136) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 1044916486001197076) (lf 811091) (lf 811091))) (node (node (lf 10404369013426501148690) (lf 878300893987373086) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639513) (lf 7822284272944942678060) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 891787501600555016) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816747) (lf 891816085010546748) (lf 17114816747) (lf 17114816747))) (node (node (lf 1843359) (lf 1144021519413788718) (lf 1843359) (lf 1843359)) (node (lf 139101174472885) (lf 806225706286743560) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8191345269503022563398) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3227925) (lf 122060555403356) (lf 286739)) (node (lf 55528088969251) (lf 1116999922454822970) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228243487) (lf 98415686483980) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079461) (lf 1044912087954685964) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 13490266249) (lf 3391829) (lf 13490266249) (lf 13490266249)) (node (lf 7181033507) (lf 7379400274593406222360) (lf 7181033507) (lf 7181033507)) (node (lf 127556839325832) (lf 120958292295748) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315693613) (lf 8117261028144852451348) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230220957885309074) (lf 878300893584719896) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538661720085) (lf 9150593952646429409308) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 81372987424776) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 114359544709146) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537361557) (lf 864783496760524840) (lf 10537361557) (lf 10537361557)) (node (lf 138001394393243) (lf 8264979113515059462196) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811278492) (lf 1044909888931430408) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104127525053) (lf 999907975236206660) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1044956068419797084) (lf 1597587)) (node (lf 99517413531813) (lf 1144019867797536832) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806492703664705601592) (lf 98415821193230) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266394278) (lf 7305649321597894688782) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 43433863667727) (lf 3375457) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094009381) (lf 6641584557038233780252) (lf 4094009381) (lf 4094009381)) (node (lf 1794243) (lf 1044949474772582480) (lf 1794243) (lf 1794243)) (node (lf 7449960551) (lf 891794094777991188) (lf 7449960551) (lf 7449960551))) (node (node (lf 14429708439) (lf 783712106397941788) (lf 14429708439) (lf 14429708439)) (node (lf 466983) (lf 6862972514117985091624) (lf 466983) (lf 466983)) (node (lf 12618104422856248672278) (lf 693629117995892744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040503) (lf 7305757420083579682852) (lf 1040503) (lf 1040503))) (node (node (lf 103914386137229) (lf 864785695783780396) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860077) (lf 9298167921729048674362) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 8781316788803793485836) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148553160883421374) (lf 15972810820) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 3154452519) (lf 1026937276360065108) (lf 3154452519) (lf 3154452519)) (node (lf 56630687899719) (lf 81372450807828) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047028777) (lf 999877188910612494) (lf 7047028777) (lf 7047028777))) (node (node (lf 114358739894408) (lf 3285391) (lf 114358739894408) (lf 114358739894408)) (node (lf 1433647) (lf 8264925057125391384604) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1044956071842349148) (lf 7449731143) (lf 7449731143)) (node (lf 1056879) (lf 8781587009179482718228) (lf 1056879) (lf 1056879))) (node (node (lf 12416393365) (lf 1035913685531148316) (lf 12416393365) (lf 12416393365)) (node (lf 1368215) (lf 9150611973642008690728) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 990866690986770440) (lf 14967087323) (lf 14967087323)) (node (lf 136905708437688) (lf 8117504231320823922724) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14966579343) (lf 1144021519279570988) (lf 14966579343) (lf 14966579343)) (node (lf 95509714830349899516968988) (lf 9150611991234194735176) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1585337444088905808) (lf 103363488743436) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 8658067521) (lf 130850474541124) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 31338833158153) (lf 1117018061242564708) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 135800692441124) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 127552879132686) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 532527) (lf 9297996768450533867548) (lf 532527) (lf 532527)) (node (lf 6510223439) (lf 5460875831733246869512) (lf 6510223439) (lf 6510223439)) (node (lf 2007267) (lf 7305649328194964455450) (lf 2007267) (lf 2007267))) (node (node (lf 6862900449933387776138) (lf 900827138461597726) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 7822320301741961707564) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 8560226073697495678984) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 1062952873400762428) (lf 16846119099) (lf 16846119099))) (node (node (lf 1581213) (lf 878307492533633076) (lf 1581213) (lf 1581213)) (node (lf 103915996946589) (lf 738665109102297096) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930430971941) (lf 8117504218126684389388) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178761) (lf 1044943973791891526) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 14764998748) (lf 1138821)) (node (lf 55528894341157) (lf 900827140743299136) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 16577036300) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 7674512145478718750734) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1269899) (lf 3408215) (lf 1269899) (lf 1269899)) (node (lf 1342130966965370924) (lf 9297933715856727310360) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876611) (lf 129754385449028) (lf 876611) (lf 876611)) (node (lf 139104127639725) (lf 738671707312914452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 9298185919634883772444) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995510293) (lf 8707529810309797806088) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 120956614574106) (lf 16980582645) (lf 16980582645))) (node (node (lf 86322065875085) (lf 1008913530189774888) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 8412580087702768582708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 7674485122781442850828) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548160517701820) (lf 108860241657924) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 125905424130181) (lf 1008916280780783688) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 135799618699284) (lf 565315) (lf 565315)) (node (lf 7047274597) (lf 8707601871202370748430) (lf 7047274597) (lf 7047274597))) (node (node (lf 1216014783430770703) (lf 3539297) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7315365933) (lf 7822176177757792567324) (lf 7315365933) (lf 7315365933)) (node (lf 1925259) (lf 14765416540) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 1044916484390289428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13745439023113) (lf 878304192388087836) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123072213014) (lf 7084387486198430908456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951430) (lf 90169080578056) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089207) (lf 11006410788) (lf 2089207) (lf 2089207))) (node (node (lf 8117414155484147122316) (lf 954857688331354156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311925) (lf 9298167925027583557696) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 7674539165976971395084) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841377) (lf 1062970465587003460) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 1144030866671910996) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821732469624815622) (lf 135800021352474) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 78073916063758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812127763) (lf 3473779) (lf 1812127763) (lf 1812127763)) (node (lf 3154436111) (lf 7084360458003596869660) (lf 3154436111) (lf 3154436111)) (node (lf 7449731087) (lf 1044957166320730163) (lf 7449731087) (lf 7449731087)) (node (lf 1056877) (lf 127553281785876) (lf 1056877) (lf 1056877))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 7822230229749414133804) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 1071931485487398920) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 122056797306916) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 878307492130979886) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 9372081006510169096264) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101305041) (lf 891789696731480076) (lf 15101305041) (lf 15101305041)) (node (lf 70926620958785) (lf 8560226107782356140102) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 1144039659006836836) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 11006828580) (lf 44535120453641) (lf 44535120453641)) (node (lf 893035) (lf 8560280120191559106574) (lf 893035) (lf 893035))) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532521) (lf 8412580074508629049372) (lf 532521) (lf 532521)) (node (lf 15101206735) (lf 7674485120582419595272) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 846761396904886298) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 1116979578335592478) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416524441) (lf 9298113870836938735660) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 127552476479496) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492541) (lf 8560181066288524214332) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1843353) (lf 1026919680415924276) (lf 1843353) (lf 1843353)) (node (lf 7084401006900703232156) (lf 936847137911209992) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328208785445) (lf 120955675049996) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178765) (lf 122059750096976) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3195163) (lf 14899216478) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1008913531800387648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 98415686975500) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798886) (lf 8707529813608332689422) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 147337511141389) (lf 3178845) (lf 147337511141389) (lf 147337511141389)) (node (lf 499757) (lf 8265042148516679974936) (lf 499757) (lf 499757)) (node (lf 1679555) (lf 1044943977214443590) (lf 1679555) (lf 1679555)) (node (lf 139104127393965) (lf 8191093040436098662420) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838659603) (lf 1144021517937393688) (lf 5838659603) (lf 5838659603)) (node (lf 134702859460773) (lf 7084324430306089467934) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330785941) (lf 7305604282303086018568) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549861) (lf 130852219371546) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572230797) (lf 1135014319756378152) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026805) (lf 9298059832039456702516) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 5682263784414951669772) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634616894) (lf 1044949469739221060) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 1117002671837872200) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 9932529684) (lf 1859779) (lf 1859779)) (node (lf 7047274569) (lf 103363622961166) (lf 7047274569) (lf 7047274569))) (node (node (lf 1171597) (lf 3457381) (lf 1171597) (lf 1171597)) (node (lf 103915460010125) (lf 6641602571436743295004) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611405) (lf 15839158380) (lf 15906611405) (lf 15906611405)) (node (lf 9372022478413690945710) (lf 108861583835156) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261038683667218452) (lf 900827138327379996) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515671) (lf 7822320299542938452008) (lf 1515671) (lf 1515671)) (node (lf 9076798001593970114710) (lf 846751501300236296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515496) (lf 1071946878650187812) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10551960982613777399830) (lf 1026915282369413164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 33538661785629) (lf 9372081002112122585152) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371950412022486253726) (lf 693631317019148300) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808577) (lf 1062971565098647620) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 11745419427) (lf 1026943873429831776) (lf 11745419427) (lf 11745419427)) (node (lf 127008023109831) (lf 12013748250) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 8560181040999756775438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 104465350049934) (lf 8412526031313100505116) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448463) (lf 5460866824533992112136) (lf 14027448463) (lf 14027448463)) (node (lf 860241) (lf 8560280123490093989908) (lf 860241) (lf 860241))) (node (node (lf 32437673615379) (lf 774706006654812190) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362543129) (lf 7084387488397454164012) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 8117459179931387346952) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 11006902308) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100797085) (lf 1026916381881040942) (lf 15100797085) (lf 15100797085)) (node (lf 103916399599773) (lf 9372081032898448162936) (lf 103916399599773) (lf 103916399599773)) (node (lf 6778806307) (lf 1044912086343778316) (lf 6778806307) (lf 6778806307)) (node (lf 3195139) (lf 127556637229126) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 1135043454868357240) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 135802303053884) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 999877191192526862) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 94567328669740) (lf 117108525670547) (lf 117108525670547)) (node (lf 483379) (lf 8265042150715703230492) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 8707502788712033533960) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 936833390257668122) (lf 1859795) (lf 1859795))) (node (node (lf 51129237069845) (lf 1144001176099864606) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 9372062976718496792620) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 8191345235418162102280) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658288700) (lf 127555966140476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1335331) (lf 1144021519816441908) (lf 1335331) (lf 1335331)) (node (lf 9298010295745849426076) (lf 990890333439754248) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 107598678058756990325784612) (lf 130851279847436) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293453) (lf 13959692368) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 1044949471350030416) (lf 286725)) (node (lf 15235063971) (lf 1008913531397734458) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 135798813884424) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 8560289126291302236172) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 9740205152083657170948) (lf 3244369) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1044936279962452104) (lf 1144052856904466556) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127557309112518) (lf 114361222430788) (lf 127557309112518) (lf 127557309112518)) (node (lf 1126030764565946594) (lf 693635711039127572) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 117110136283269) (lf 774702708119928856) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466531) (lf 9298113862040845713436) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 666607516205088776) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 1071941381092048922) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237020685) (lf 810740296400142376) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 9371846805035894243374) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344076) (lf 8707863076682223829000) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664527069) (lf 936857579513495620) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335435) (lf 3195173) (lf 15838740588) (lf 1335435)) (node (lf 99517413499043) (lf 1116999922857476160) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 9529876494) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 8559982882616152113166) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 3162463) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7315234853) (lf 9371657643955939688476) (lf 7315234853) (lf 7315234853)) (node (lf 1794255) (lf 999913472794427443) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 8117414150532183326740) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 878294296783290396) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 8265006123018195828766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 8559982879317617229832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 999883788262293530) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861581) (lf 878300894926897196) (lf 12684861581) (lf 12684861581)) (node (lf 33539064504349) (lf 9298023806540972556346) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025162911) (lf 81373255860236) (lf 123710025162911) (lf 123710025162911)) (node (lf 1148555360443678942) (lf 14898937924) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 963886881576763476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 1044916485397217300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 936826793187901454) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155209) (lf 3457383) (lf 1155209) (lf 1155209)) (node (lf 129753983254668) (lf 9297933718055750565916) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376005711) (lf 1466496) (lf 6376005711) (lf 6376005711)) (node (lf 7449944145) (lf 8191291198819703324692) (lf 7449944145) (lf 7449944145))) (node (node (lf 84122774184073) (lf 1008913529384468508) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564839) (lf 9298059825442386935848) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 891787497708224520) (lf 6241869851) (lf 6241869851)) (node (lf 136905641238713) (lf 8191246171619522560036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671546511) (lf 1135001673426501676) (lf 10671546511) (lf 10671546511)) (node (lf 95509714830349899919687724) (lf 9150593976835685220424) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010313297) (lf 8707601870102859120652) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 127551939608644) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 2751782921) (lf 1135030264486920288) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 1071941381091909658) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 936826796409225230) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 385069) (lf 8264979100320919928860) (lf 385069) (lf 385069)) (node (lf 14966972559) (lf 8117197971152999383048) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 1062930884510711828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 837756401438113822) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 114358336749576) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816731) (lf 12617023548) (lf 17114816731) (lf 17114816731))) (node (node (lf 15101075615) (lf 837768496066019380) (lf 15101075615) (lf 15101075615)) (node (lf 106115557073053) (lf 666607519627640840) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 8560181039900245147660) (lf 59930162520133) (lf 59930162520133)) (node (lf 3514795) (lf 8560280150977884684358) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3277077) (lf 127558113624156) (lf 548899)) (node (lf 29140078370853) (lf 1135009370007896122) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 135799081828364) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611234) (lf 1071933685718958092) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 7379454317793297612932) (lf 3490133) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7181131811) (lf 8264843990133075312664) (lf 7181131811) (lf 7181131811)) (node (lf 127557309112456) (lf 122057803939908) (lf 127557309112456) (lf 127557309112456)) (node (lf 68726792429613) (lf 8559982885914686996500) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230218758660702340) (lf 878304192119652376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 9298167905236374257692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995625029) (lf 8117233999950018412552) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 8117504225823265783834) (lf 7852564565) (lf 7852564565))) (node (node (lf 10537361549) (lf 878307491728326696) (lf 10537361549) (lf 10537361549)) (node (lf 138001528610971) (lf 9297996781644673400884) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298154428528259072156) (lf 8781713103371979554824) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1139548161054703836) (lf 1044943972181000260) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597603) (lf 3195179) (lf 1044957167931424862) (lf 1597603)) (node (lf 95119098552453) (lf 1144021520621748288) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575613) (lf 135799216537614) (lf 12953575613) (lf 12953575613)) (node (lf 9076843046387410583718) (lf 7674584203072756809742) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1215997190170861574) (lf 3440993) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3020201997) (lf 6862945485923151052828) (lf 3020201997) (lf 3020201997)) (node (lf 1925315) (lf 1112516665268830288) (lf 1925315) (lf 1925315)) (node (lf 8523735143) (lf 936830091722784788) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429642887) (lf 878297595318222876) (lf 14429642887) (lf 14429642887)) (node (lf 466967) (lf 6862999535715749363752) (lf 466967) (lf 466967)) (node (lf 122609976631495) (lf 738665110243147784) (lf 122609976631495) (lf 122609976631495)) (node (lf 974951) (lf 8707709969688055742500) (lf 974951) (lf 974951))) (node (node (lf 121506572181645) (lf 878307491996762156) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860061) (lf 8265042170506912530496) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612319) (lf 666609719254876172) (lf 140202699612319) (lf 140202699612319)) (node (lf 9408965512754617893054) (lf 1048644) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 2751782919) (lf 1117009268907638868) (lf 2751782919) (lf 2751782919)) (node (lf 98531217821735768226848834) (lf 738675004706947098) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751456828358694338600) (lf 1044913185855406094) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 385039) (lf 9150368772665060474908) (lf 385039) (lf 385039)) (node (lf 5302181903) (lf 1112516666074136668) (lf 5302181903) (lf 5302181903)) (node (lf 909393) (lf 936830094944108564) (lf 909393) (lf 909393))) (node (node (lf 101715094446217) (lf 1116978478823964700) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023591) (lf 9150620980841263448104) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 999873890375729160) (lf 14832853203) (lf 14832853203)) (node (lf 1121531563521933496) (lf 8191291207615796346916) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966841503) (lf 878300895061114926) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187765) (lf 9371972920119112007752) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212113) (lf 8117414146134136815628) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889394241) (lf 114362497499206) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 1117018065000661092) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 1112497970618089508) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 129751902421006) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362444841) (lf 9371783744745506291740) (lf 4362444841) (lf 4362444841)) (node (lf 6510223433) (lf 5682236760618164142088) (lf 6510223433) (lf 6510223433)) (node (lf 2007251) (lf 7674584209669826576410) (lf 2007251) (lf 2007251))) (node (node (lf 8043492070650799079562) (lf 954870333990141982) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526441) (lf 8265042159511796252716) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 936823497874341896) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9372081034554964132026) (lf 1071960072789721148) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1843357) (lf 900827139937992756) (lf 1843357) (lf 1843357)) (node (lf 139100905971885) (lf 846775145363636232) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 8191291194421656813580) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 1062958372301406278) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 127558247841886) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 954870336271843392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 1044933529236733964) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611172) (lf 81373390077966) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 1342130966965354530) (lf 7084360455804573614104) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 876635) (lf 130853897093188) (lf 876635) (lf 876635)) (node (lf 139104127590605) (lf 7305649324896429572116) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080579607) (lf 1026904287253135384) (lf 2080579607) (lf 2080579607)) (node (lf 101716973625493) (lf 9298275991627431346204) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 8781316786604770230280) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 122056126218266) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186389) (lf 1026913083346157608) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126003273486450842) (lf 9298023803242437673012) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 78074720927756) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139544861982818492) (lf 13959299140) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 1026930679290298440) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 936830091722645524) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 738668412804562958) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11745353871) (lf 3375461) (lf 11745353871) (lf 11745353871)) (node (lf 7315234829) (lf 8264898035527627112476) (lf 7315234829) (lf 7315234829)) (node (lf 8634058124478226382986) (lf 14898937907) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1144045712696983758) (lf 1062930883168206868) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 31337759285257) (lf 864776899690758172) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515699) (lf 7379535391378320605224) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951382) (lf 8117306057544056471560) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 990882084149559332) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 954870334929666092) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 9371954901322555981888) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194654) (lf 84671790792716) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841345) (lf 1071977664975962180) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1006706695) (lf 3277117) (lf 1006706695) (lf 1006706695)) (node (lf 11745435815) (lf 1135024766928781398) (lf 11745435815) (lf 11745435815)) (node (lf 127008023060679) (lf 936833390257528858) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 108861181181966) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 82814444134824463330082835) (lf 3506547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468943) (lf 7379508363183486566428) (lf 7449468943) (lf 7449468943)) (node (lf 14027448519) (lf 1044957167327445086) (lf 14027448519) (lf 14027448519)) (node (lf 893009) (lf 129752305074196) (lf 893009) (lf 893009))) (node (node (lf 17044376608787) (lf 1144000076588236828) (lf 17044376608787) (lf 17044376608787)) (node (lf 3825639465) (lf 8264952087519248678956) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 74775381180424) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 127554355527716) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140077751713934) (lf 954870335063883822) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665325) (lf 9298276029010826690656) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709958095056) (lf 936825693676273676) (lf 123709958095056) (lf 123709958095056)) (node (lf 8657838145) (lf 936857582734803014) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 1144039662764933220) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 990882084149420068) (lf 57729259986953) (lf 57729259986953)) (node (lf 909419) (lf 8707854072781503954958) (lf 909419) (lf 909419))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369129474180087848) (lf 9150449837458353291292) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 15101206733) (lf 78074452492296) (lf 15101206733) (lf 15101206733)) (node (lf 2056419) (lf 103364428267546) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 1116999920575774750) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 9150593961442522431532) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 129751499767816) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889361469) (lf 114361826410556) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15101075609) (lf 1026927929504596020) (lf 15101075609) (lf 15101075609)) (node (lf 9298023808194401697964) (lf 9127223304) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678076773038304280644) (lf 122055186694156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 127557308317776) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 129757942218856) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 1026926277485690944) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 76974404853772) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 8781316789903305113614) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1206988891270258692) (lf 3195229) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 368653) (lf 9371846792941266337816) (lf 368653) (lf 368653)) (node (lf 1794253) (lf 13959299123) (lf 1794253) (lf 1794253)) (node (lf 1135037413930598604) (lf 8707601874500905631764) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5838725143) (lf 711654512359882780) (lf 5838725143) (lf 5838725143)) (node (lf 134702859460757) (lf 8264916051025648255006) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 7674539163777948139528) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 10335813658) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730843) (lf 1144021519011135528) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 9371846808334429126708) (lf 35738222026797) (lf 35738222026797)) (node (lf 105784551419033653416149022) (lf 6936642381429482881036) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457101795695841518534718) (lf 1062963868517138500) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 1135017070347386952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 12013699092) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274537) (lf 8117414147233648443406) (lf 7047274537) (lf 7047274537))) (node (node (lf 14026924173) (lf 3539301) (lf 14026924173) (lf 14026924173)) (node (lf 130304812884133) (lf 6862963500321660567580) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738445) (lf 16577822828) (lf 14832738445) (lf 14832738445)) (node (lf 8657952877) (lf 8560181044298291658772) (lf 8657952877) (lf 8657952877))) (node (node (lf 10330428896601853558792) (lf 954848892238331932) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2023609) (lf 8265042157312772997160) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 103363220307976) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 90168543969316) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10671579287) (lf 1026927928967725100) (lf 10671579287) (lf 10671579287)) (node (lf 68723570810925) (lf 8265096218100487585864) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 6936714439023520940044) (lf 1843297) (lf 1843297)) (node (lf 8658083937) (lf 1071978764487606340) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 11745419399) (lf 1035951072684589152) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 10335739930) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474212521) (lf 891790800135438350) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 130853629116558) (lf 9150395794262824747036) (lf 130853629116558) (lf 130853629116558)) (node (lf 14966972615) (lf 630578719186059272) (lf 14966972615) (lf 14966972615)) (node (lf 1056849) (lf 990873290472652820) (lf 1056849) (lf 1056849))) (node (node (lf 10404368998033204142098) (lf 878296495940796446) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120705081) (lf 8264979109117012951084) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 8191246156226359771144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 990882086565675044) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302681) (lf 1026927929101942830) (lf 1302681) (lf 1302681)) (node (lf 139100906021037) (lf 135800021213210) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181492323) (lf 1062926485121695756) (lf 7181492323) (lf 7181492323)) (node (lf 3227907) (lf 129755660517446) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061028098481635332) (lf 3195211) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828755251310133384) (lf 1135043458626453624) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 12617441340) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726115) (lf 1044913187466313742) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136283283) (lf 702645114081869848) (lf 117110136283283) (lf 117110136283283)) (node (lf 417827) (lf 9150485866255372320796) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 639585922467348488) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 10335322138) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 1144021518340046878) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124059) (lf 6862999539014284247086) (lf 4094124059) (lf 4094124059)) (node (lf 123709890928797) (lf 8560280116893024223240) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852565098911132447113276) (lf 129754989428796) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 864793392365174842) (lf 303139) (lf 303139)) (node (lf 9298023808193998979228) (lf 990866692798906376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 107598678076773038304034852) (lf 9396289548) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326221) (lf 8560280156475442823248) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155655) (lf 3326223) (lf 1062963869859545168) (lf 155655)) (node (lf 15235080355) (lf 1026922978950807610) (lf 15235080355) (lf 15235080355)) (node (lf 4228341791) (lf 806225706555179020) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 999876091680899084) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11342651529) (lf 3260753) (lf 11342651529) (lf 11342651529)) (node (lf 3959808045) (lf 6641530511643681980440) (lf 3959808045) (lf 3959808045)) (node (lf 114362699792520) (lf 1466436) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941613) (lf 7674539170375017906196) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 878296495538143256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 8265105201110486532124) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 7305577260705321746440) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 108861986488346) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569877) (lf 878300894658461736) (lf 51131384569877) (lf 51131384569877)) (node (lf 105016045559963) (lf 7084387492795500675124) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265136760400524181660) (lf 999873892657643528) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527037) (lf 13288128580) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3227941) (lf 15972958318) (lf 1597579)) (node (lf 125905692565667) (lf 1135012668542779456) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362592317) (lf 12013649934) (lf 4362592317) (lf 4362592317)) (node (lf 131407143297191) (lf 8781343811501069385742) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3211615) (lf 1171471) (lf 1171471)) (node (lf 4094009357) (lf 6346436651858344083484) (lf 4094009357) (lf 4094009357)) (node (lf 1925327) (lf 999913478498795600) (lf 1925327) (lf 1925327)) (node (lf 1135037413527748780) (lf 8560136008302017871892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429642899) (lf 774704907143184412) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 9371846796239801221150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184283796) (lf 8707556831907562078216) (lf 134155184283796) (lf 134155184283796)) (node (lf 9298276040562678857908) (lf 1044919784536080410) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14832345229) (lf 837764098019508268) (lf 14832345229) (lf 14832345229)) (node (lf 68723570860085) (lf 9298059835337991585850) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862863) (lf 8117234002149041668108) (lf 140202833862863) (lf 140202833862863)) (node (lf 1148555360443678910) (lf 15570108484) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 1008922877850550356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940565910645915652) (lf 1112516661242298388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032777) (lf 9530015758) (lf 8121032777) (lf 8121032777))) (node (node (lf 1712269) (lf 3539303) (lf 1712269) (lf 1712269)) (node (lf 129754989961356) (lf 6862972507520915324956) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465167) (lf 1048695) (lf 5436465167) (lf 5436465167)) (node (lf 909417) (lf 8560226080294565445652) (lf 909417) (lf 909417))) (node (node (lf 10268893321) (lf 1026906486276390940) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 9371846801737359360040) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 936823494653018120) (lf 6376087579) (lf 6376087579)) (node (lf 136905708437736) (lf 891802894763343908) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14966579351) (lf 1135014320024813612) (lf 14966579351) (lf 14966579351)) (node (lf 95509714830349899919622172) (lf 9298167929425630068808) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1585337444088922204) (lf 738667313292935180) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889590849) (lf 1071986461069115460) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 2751766537) (lf 1144037459983581280) (lf 2751766537) (lf 2751766537)) (node (lf 8486466157489704943750) (lf 84670985691162) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129196200) (lf 120955809267726) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 29138736029715) (lf 3539321) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362461225) (lf 8412553052910864777244) (lf 4362461225) (lf 4362461225)) (node (lf 16040714383) (lf 8559919828922833928200) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 1071938083765469204) (lf 2023669) (lf 2023669))) (node (node (lf 102814874558611) (lf 864777999202385950) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622761) (lf 9298023798844391161900) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 8117504215927661133832) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 990895278289092668) (lf 17114816699) (lf 17114816699))) (node (node (lf 1286297) (lf 878304193998700596) (lf 1286297) (lf 1286297)) (node (lf 139101174472877) (lf 693629112828510216) (lf 139101174472877) (lf 139101174472877)) (node (lf 55531981545509) (lf 891789700623810572) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 990900778263347270) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9518817198302440767492) (lf 3375385) (lf 129757136912476) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 1135014320964337722) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 936847138179645452) (lf 8523341855) (lf 8523341855)) (node (lf 1062977070778040484) (lf 666610814739972110) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1155211) (lf 3539285) (lf 1155211) (lf 1155211)) (node (lf 1342104577880981538) (lf 9297861658262689251352) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 745551) (lf 127555362160708) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 8781343814799604269076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957683957892) (lf 878307490654584856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 9371954881531346681884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 8191020976244990836744) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 8560226083593100328986) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684861595) (lf 900827139132686376) (lf 12684861595) (lf 12684861595)) (node (lf 855787295844221082) (lf 7822284277342989189172) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976408625308) (lf 1062924287440945160) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548161054703804) (lf 1062958370958917700) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 1062977063999078504) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 954873085252239432) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559225) (lf 846758097833058324) (lf 12953559225) (lf 12953559225)) (node (lf 9076870067985174806694) (lf 90169483231246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1216014782356905990) (lf 3490145) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7315234853) (lf 7084306414808068325404) (lf 7315234853) (lf 7315234853)) (node (lf 1925339) (lf 1062963873282097232) (lf 1925339) (lf 1925339)) (node (lf 7449927727) (lf 9932668948) (lf 7449927727) (lf 7449927727))) (node (node (lf 7895918115861830975622) (lf 878300893853155356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516119) (lf 7084360464600666636328) (lf 516119) (lf 516119)) (node (lf 118211661586583) (lf 7305649318299359805448) (lf 118211661586583) (lf 118211661586583)) (node (lf 974935) (lf 891802890871013412) (lf 974935) (lf 974935))) (node (node (lf 121508719730837) (lf 900814492802809900) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221977645) (lf 9371846814931498893376) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 6936669403027247153164) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 999920069864292420) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 11074117765) (lf 11074117765)) (node (lf 6912548903) (lf 1135023663659057236) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 846761396367941658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 1062927584633323534) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (node (lf 909359) (lf 9297942725255005323292) (lf 909359) (lf 909359)) (node (lf 7449862223) (lf 1071977664975962163) (lf 7449862223) (lf 7449862223)) (node (lf 893033) (lf 120956211920916) (lf 893033) (lf 893033))) (node (node (lf 12416393353) (lf 1116999920441557020) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 6862999537914772619308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 1044909887320522760) (lf 16846135515) (lf 16846135515)) (node (lf 136905708339384) (lf 936838891037130788) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 105014032031887) (lf 878304193596047406) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 9150620998433449492552) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321437) (lf 8560136003903971360780) (lf 15101321437) (lf 15101321437)) (node (lf 8658034785) (lf 8117504250012521594950) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 3825541129) (lf 1135032459752079460) (lf 3825541129) (lf 3825541129)) (node (lf 40136939708425) (lf 936847139790258212) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742819) (lf 130851414065166) (lf 7315742819) (lf 7315742819))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 368681) (lf 7379562406379015110684) (lf 368681) (lf 368681)) (node (lf 1513262256791076936) (lf 6936615357632695353352) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007219) (lf 90170288537626) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539944263818) (lf 1008913529518686238) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526425) (lf 9371846803936382615596) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 120955406614536) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2072701) (lf 103362683502652) (lf 2072701) (lf 2072701))) (node (node (lf 15101075613) (lf 954870335466537012) (lf 15101075613) (lf 15101075613)) (node (lf 139100905971869) (lf 98415418048520) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745918533) (lf 8560226075896518934540) (lf 64328745918533) (lf 64328745918533)) (node (lf 3227913) (lf 1071965571556163654) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 129757271130206) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 963877535526600768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 1112516660705427468) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 8191020979543525720078) (lf 1892455) (lf 1892455))) (node (node (lf 147336437276676) (lf 3473751) (lf 147336437276676) (lf 147336437276676)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 1486246157188972610) (lf 12013535300) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127590573) (lf 7674584206371291693076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910023) (lf 1116999920173121560) (lf 1677910023) (lf 1677910023)) (node (lf 134702591025317) (lf 6862945487022662680606) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 666607520231620616) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114389) (lf 127553684439066) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230805) (lf 1026927928699289640) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998078618) (lf 7822320306140008218676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 8559928838321111941132) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 990906273405468740) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 1035937878545055816) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 936847138716516372) (lf 1630403) (lf 1630403)) (node (lf 57731273498665) (lf 846754799835119630) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13892837519) (lf 3391845) (lf 13892837519) (lf 13892837519)) (node (lf 33538124849165) (lf 8412471988117571960860) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832771277) (lf 14899142750) (lf 14832771277) (lf 14832771277)) (node (lf 1076488969238724782) (lf 1071938082557165588) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10330428896601853558792) (lf 878307490923020316) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564857) (lf 9297996775047603634216) (lf 1564857) (lf 1564857)) (node (lf 1108003719927611542) (lf 8707601867903835865096) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023639) (lf 999889283538518052) (lf 2023639) (lf 2023639))) (node (node (lf 34636696870927) (lf 1008900883859898412) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311917) (lf 9298276011418640646208) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 8117261023746805940236) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8658083961) (lf 120954869743684) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1543577607) (lf 3309885) (lf 1543577607) (lf 1543577607)) (node (lf 11342766215) (lf 1144031966183538774) (lf 11342766215) (lf 11342766215)) (node (lf 118210990497927) (lf 936847139119169562) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 8117459183229922230286) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 7822230220953321111580) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966989007) (lf 1112519965414375528) (lf 14966989007) (lf 14966989007)) (node (lf 8657903697) (lf 130851816718356) (lf 8657903697) (lf 8657903697))) (node (node (lf 32437673631771) (lf 1144021518205829148) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 9297969755648862617644) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 7674737322161552801800) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 129753378816036) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302685) (lf 963865987097739310) (lf 1302685) (lf 1302685)) (node (lf 103916399665309) (lf 9372063005305799114848) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 9395798028) (lf 6913040483) (lf 6913040483)) (node (lf 3162371) (lf 120959567364166) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 1117019164512288870) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 98417297588260) (lf 57729796874309) (lf 57729796874309)) (node (lf 876643) (lf 8781641049076476379150) (lf 876643) (lf 876643))) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 9298023790048298139676) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 8117206978352254140424) (lf 15101206729) (lf 15101206729)) (node (lf 2056403) (lf 8117414153830718210074) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 1134993976845107230) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 9298167914032467279916) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 130851011411976) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 120958896275516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1843393) (lf 1116999922052169780) (lf 1843393) (lf 1843393)) (node (lf 9298023808194401697948) (lf 12013600776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 107598678076773038304280612) (lf 127552744914956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 129756331606096) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 130857453863016) (lf 1335431)) (node (lf 95119098552483) (lf 1026927930309902400) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 135799082319884) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777123) (lf 666610818766503950) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10537246853) (lf 3244381) (lf 10537246853) (lf 10537246853)) (node (lf 892973) (lf 6641539521041959993372) (lf 892973) (lf 892973)) (node (lf 1925325) (lf 13960110160) (lf 1925325) (lf 1925325)) (node (lf 1135037413930598572) (lf 738671711339446292) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10268893331) (lf 878288799225069596) (lf 10268893331) (lf 10268893331)) (node (lf 134702322458773) (lf 9297933719155262193694) (lf 134702322458773) (lf 134702322458773)) (node (lf 134155184283858) (lf 84671522357256) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549813) (lf 8560280126788628873242) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312397) (lf 783720902490964012) (lf 10537312397) (lf 10537312397)) (node (lf 35738222026781) (lf 9298167918430513791028) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195735) (lf 666609715228344332) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204578824415) (lf 1071971067906097220) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 1144024265844047944) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910847266882) (lf 990873288056397844) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121032805) (lf 8560136005003482988558) (lf 8121032805) (lf 8121032805))) (node (node (lf 1171593) (lf 3359079) (lf 1171593) (lf 1171593)) (node (lf 130303739076749) (lf 7084324429206577840156) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 15972810803) (lf 15906480269) (lf 15906480269)) (node (lf 7449976913) (lf 891794098670321684) (lf 7449976913) (lf 7449976913))) (node (node (lf 1261038683667218440) (lf 954870333855924252) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564851) (lf 8412616109902717845544) (lf 1564851) (lf 1564851)) (node (lf 6376104027) (lf 8117414143935113560072) (lf 6376104027) (lf 6376104027)) (node (lf 13872528070710259515448) (lf 7674737337554715590692) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10671579279) (lf 1035922481624170540) (lf 10671579279) (lf 10671579279)) (node (lf 68723570810909) (lf 9150539933640156676168) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051153) (lf 738667309266403340) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658083905) (lf 122054381387844) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 15503581351) (lf 1117015862219309152) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093634) (lf 16577151002) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835670185) (lf 114358739402766) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 130854635823246) (lf 9297969746852769595420) (lf 130854635823246) (lf 130854635823246)) (node (lf 16040714439) (lf 7305541231908302716936) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 8560289130689348747284) (lf 958563) (lf 958563))) (node (node (lf 10404369013426501156891) (lf 783713205909569566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825541145) (lf 9150422824656682041388) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 8560181037701221892104) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 8781713118765142343716) (lf 16980599003) (lf 16980599003))) (node (node (lf 15100797081) (lf 1116999921649516590) (lf 15100797081) (lf 15100797081)) (node (lf 106115557138605) (lf 135802302988339) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023779) (lf 76974404435980) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 130855172161606) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279962468516) (lf 1144050654123114616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 990895278289027123) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846266603) (lf 1062927585975828494) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339658901) (lf 878287699444989976) (lf 99516339658901) (lf 99516339658901)) (node (lf 417811) (lf 9298059818845317169180) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 5682263782215928414216) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 990876586591420442) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 774711504212951080) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341787) (lf 9297969756748374245422) (lf 4228341787) (lf 4228341787)) (node (lf 139103322218701) (lf 8707854069482969071624) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067180253) (lf 130854501072956) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 319523) (lf 878307492936286266) (lf 319523) (lf 319523)) (node (lf 4362592315) (lf 1062924286098300936) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132963) (lf 8191345237617185357836) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162383) (lf 8781641085360360095824) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p31191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c2c35171805612d28b7c131021145b63d185b6a2d7247c0f08936a2d31d841c8516788761bfa8b2c5c10add0876184821ca2c70db4218515b8922456a42ac8cb10a91ff642c87fca2c30524084515f826201fa8aec17d01352276475889c8a6f1cdc29b515b86fa0a4a8acc54b0b6d455e049915581b223228a9c0330131454624e8499229f1cdc39985b0a29b025c3f987f511d223ac40c87ed02ba001c04047458e8a1bfa8a5c03301012076465881ca2930b6c35d51458936128489ac307060a00ba894c267042943e62e28fac906b22a441a50cd839616ca232c03f2251072621b904b069e118c23282530952137401785050a6907160e281c9069d16e612790328b6b16e425285b4a177129c25785b2a173049c29a4a838e66107486647a98e661ea253dc375050528ae18080ff06d20c921c7c303071d289e85d8a7b144e1ebc5154a7b8f761f1c5414a23a1f2288c3e58a7a94c701fc3ffc7ff11d21faa52fd145226a298c85c8a5ea28f197434e514583c6259c4bb87c712e5450e2e7858a90ff21fc24b514190d2220a89fc03f227b026489dc4ef0ffa2164444438f88360e3a3a5c7310e9544e61be817d1261445604891148a4f1cc4293513781321fdc04087ef91b21fba87bd0f712991d3e398874ea1f70b6c12f86b491eb43ec47a50778e6241da853c37720ed25ee01380250026006c2548123214d0e1617d838492cb0ffc2028965107e25ea47bc8f711e944d65318a22a267151c0dc815ca2632004434c8eb10d144be0ae912da0b21fca894d129012d149e32f8526a25713f429b51298882449e3fe885910e1449643b88d91005229645288e91101218e431886511e520e64708838a24703bc187484d91ee2132890c25505b60cdc13f511f883e0b6a88bd117139144760bf8e84a237024c88cc3d90e99445e4d587bb1381096612c862ca22b104c88651138bfe1bfa864c73106ea4322888c7310cb61d22887c731219129fe53f87bd14bd443612a82daa217108435b50bfa17e1f443e78a18a213105c2184a678f9e299a448c7290e0a413c3a090fb1121441e0c48ea6a20b061c6db5103804a004c873832707be090287bc9430f8a254241fc41d21ed1f9e3f3883e861f0be418747a58e661d6c3d2510191de222a87fc7d1126943f618083e306ca1c7c19250fb91ee236a87cc7c30fa2289a87bc09306061d9c1cb50f584860b0a879c0f10aca055c74550f190be237e47088dea1df1c6c3c84a678f6e299a876c7e511c90ca61808328a1b7024c18190daa1d71d6c3c750e985861a5c12150e786020d9419250e587c60fb44d587d3136d438e41b88dc94c7438c53187c71431438e3e287d3144d43864db87c513893a9637a878c9d073a0c0bf8ea4a1bf1c7c3c850dd8fce218a409c8e11025436e208838ea1b3225c462c8cd1189435e3988715219e0ce43a450d58e621c641b58748919f23bc40847e98fd2233c37250d3a16e203a868c8371021433e2ef862c906f23bc41b50cd8ece1ea2420c7e910820cca45fc8f7117d432e09d906d866641b440750c98e261d22863c6f9069d43163ad86fea1871c8c19350c1a1821f543e48a26a18328643e58a62a17f288c3ea8a5e902b04bc1a747e58fca2052824c303209142f618187330ece1bfa4d1c9a3041e08344f949a3937608444d1432386020c8a193c301064d42ee53d8a7f0f6a288a824c767209142e63e68a7aa16f23dc44842df8eb61e9a16ec2dd068a0b7a85ac12302a109861018260901b232c40650b389fa148a464c55102d91e560e081bd02e20c0c1c886f1069d0c8618083208f271e5437487928e9b0c0c3b083948dd70c0c1c746158e621d32307c60f0dd618521b9c37305051f8e3f188c890d7236443550b186da0a0c857c345086142b61b8874e88c710dc23150ab8e62149e1ba874e8a4314843768526a1531ba437b851e850b0c1c092904a823f0dcc183811f20950a0614083390509429e090811f0b6612c401750a586ee1d3a3a6c3770e99428e38a8746a14304ac2d784230a6a1bdc3d4509f88ea41f2415c8e91055427621985e90072110a84dc7f92133232c450509789fe1bfa84ac03704da0202417c7e3105d424e33d84b4a123110c3efc7df10d5423e4378829915220a2846c5530dfd422e28581091db1422633d86a0a10f02c482a8290905b23ac416508585a202c2841c0b120ab415441650818aae12d2829c03d20a602623ecd07f099a1fac3ec87ff059a419a83fc04504ce11bc83ec05b010141ee3f987d9105641e633a82cf052141de389874aa0eb0dd413e50738a561b94449907191de23423efc7df0fee0262439c8e910e541be41288eb0fd941b647b8840a0d711bc7f05069905623a43f9506780c202c2832c80101614136211875b2099418e058906189220a4282fc0b120bb1fcc82dc8e90ffd051e0a3834ea0b323a440c5057903641564758800a0a7085c3fb882791b2209a197c32d065e10aa828c861115f22c4457504f89f614aa826c7330b521ea2825c73504b20d3a824c41d072d411e20e876707254116386868b2071410e27380b8a083088c119802ea07f1ccc359825f0c5d40f63198643169940ee12c865708aa18b281cc6330bae17da81bc35305f2084c1d7830ca06b048c29a50338bae186a116c21f045a00ba39dc7290e75) (ReplayFast.packedGroup 6 0xc8a926c6a3096a1dbc29e8570a497070c0b6524981a205dc899524788a20b2c30b86b6a48b0a8c8dfc67503fa46fa10ec50b087a08740855243853a19d48a987fd10fd490614e9152a47f466c37f867f096948ce04884e70cf6181c919523d89a244ba91dc263010148ae23d922aa35f19ec8d7521189a2484291cc36b0e9548de06d8508a46b00a41205215855a099c90a919ea24b1144892906682230c24085c111002a042a919c601244548c61568267245f454c8c9914aa45b0024829522b806609b48ee91a9229548a60df80b8a44f156437f5225a3260262460c8c110f617da911c4bb0d3a48863c290478efe466c82386fea43f06fc8e0521d80a209040148108a26f099c89b521b8832219290cd2151edd485e156907f242b464c8a95213830a144c23251db9002200c3fa88690fde476c8a95211837202ba907c7f3241b416c8f7520b88da4812904c7f5013923663fd87f3105e416c46c5207801202c2902c5ed0885480e2898440a40347bc8ffc8010fea026a8fec5030b5614d28fdc76f0d3947e63f9809ca3ef417404e51f583ae02e23d6c41d0ece1eb2889c605222547ce8f68442a3e3177c31548478bee22dc42351ef859a419a830d061225d471626991c4a3db178c35051eb84e211ec04091e9a35211028f3c4e50b6d47962a28160828f053c0a351e38a6204ba8f0c7fd012d477e4398866a3bb17b423d8442a3b700fc237919f23b3083c22151d78e3a1e428eac82f0521474e068817b02b904a60928129005d474682d80ae900b207440280aea39f07f414851cd8c42117a8e5c8670a8a2112840c4e321014726034802ea0cb0b34832882d0ce60b3424b800d0521471e8d48442a1070b34841905ea38b01548424601840a18028e1c8a9118147060c591b2a37f0b5414851bd90be10aa8ddc7f3013546e6101802e82bf15140af51b7830a00ec04e51038316440a8dac513088d46ae02891aaa2eb15148ba46198c3211428d9c0d902d946c60198096a35f137c31086b691a7151c469518b80aa02ba8b6c2b522a545a60a1814b069d455626f84608c03180430f85e0a25f0154058511189c201bc05c510381b20422848c099000202c282fc673209f0b3414950338ece10741c848ef85a2419a476c1b92266001c05748eb8052041a474c62108c5238602a905e91b302c4004829091af0c0c8c5479581261e5246ac03f2121234e01d912e8bd310cc2f448d186ca440a466c4e322d916e639685b891771cb4819461d8e5a187230dc72d0c3511062198440888b10cc22244478866111a21fc433087d110e21984428a571cbc29548b98e5e413a39fc7290e7d1d0e39487428e7b1ca439e47418e521d023cdc72b0f351e76395879c8f331cac3cc444d886a1132229c43508a5114621a8450861b0be4186431185f20c42227c435089d22c60c5915490cb0c0c8b4481790ca205a404c8e11011216647088b890632164418481f90b2207a403c859100d125e4758496801f23ac007482591d6209206ac8b101a92236458888c916f233445d48a991de234243ec8ef11d921ee47788b690af22a442b47dd91b21f7243bc8d910ed211647488448faf23a43eb46e591ae1b92424c8d50dc9211e46986e4892f21f424b484590f6125a199c8490665210e42383329013211419947db90860cca06ac80901a9003e3ed800e8fc31f8400747dd8fba003a3ebc7d7001d419e2669066a14f1cc485342598e6a096285cc50521710b7e39982dea1af0dd4888464f8c9e435a867c735219d232604988c8a1431ccc85050a58e624292851c731214542b639890ac82df024c0b7416b812605aa0b8c09302e105ce0498172a13b11ec84e4467886e119a22fc43708bd410e04890428173024405c439786060e5a1cac30307291eb639987ac8f4f1ccc3d3416d812605b2284c4390a11029604780a48e931cc43a447478e621d1a3d5c7330f55038e18380e2864b0c04192462d8e6a18b2317c7350c5d18a639a8628a06f1c3c81b462b8e6a18aa230c43708c1178621d85e0a0771cdc81d50358e6e40d2299c7370a6514ee39b853a8a6b1cdc29a45398e6e14e24b2c40312c946b62858586a25f05dc068912f013946ae1a7814b062a041a8d4c8690fd9469e26f84b4a337153c8cd5155812245528d2c499094a161a866c4e50a96173c866406780ca019a8d1c6170cc9019e033834ea343138c2a585cf0b651fc642c87f0a33f016c8a5507186661b948388842848f09e41a7423f848e005c11f519d86ca0dbc083519b8a9a1bfa425c33310ca212a8ccc4291ff5206e475881a966f0ba459b5197890e19928cac04b04f6091a8c9c7ed0feb23ac3fa5191845e0a02823c43909693dbe01991829ecf3d9c3b88f6e91970c0c82348a19142232c436518f8a96161a8aac1bf22a946363b287a8a29b00cc8a6518ba2d2162a1c9c30308360e4a8c4c3030725233e37f88cf087612d2461c8e11185461e0b0800b0529461627e86fea30709c484f48d191a21b928c0c04d03260364087517f86fa34728bec37d1e2145ee184810e904722c441145e9807e17a48485179913a220a042c50b0b19020e0428001010545de07a880b91b2202a8bac0d102c1206640c88e910cd2256470889487230c0c1c851438a96450a895c7372255233e34186810dfd222e467888aa2e7)) (q (ReplayFast.packedGroup 6 0x11bc03f538580b221029bac029002e04328d3c46924e9146627d8518a2770e440b84a95910e13ba544d375151203b454a4b8fa276025a54ac0eb171d2a2654a8a88953310dc8d34a95952a03c454c51cd80de13842304af389be4732578caef15e210f45795383824614da8b8d17102e14e0623c84eea6ff0044943537da1c60c429bdc051021a4de60148242a6ef1334227537595122b4c0778af0a6e7131c27753718372462a9b7c183012d4db67be85f11ec94dae382873ea6d315ec38e878c9b8b16a421187aa96a312f40d880a4969b37145a68abb07362afa5a6cdc5073e0e945a84b41969a2d0c31c8b40a6cf015496e8080964706e41be8b22903b034401d881d02c14d9631086b705b601bc29a84669b8b2af45a783b116b50abe6e282ae96cf3f747d4846b1fed2d869b28b6716ae0e6c5b05365a6ca2d6c1d38b50a6cb0e841d98b4ea6c74d847e684791f0d4d8623784731f294d7e7d48fdd08de35d29aed14109dd4d6e23c803900fd4d6601f8098a67b131c0584a6380aa298c0584ba7974e4cf46a34dc5856a3712476d05920b6134447652098bfe466a001d261267e20040019208a4eb00fc93a5357824e00ba796c62508cd207640e87f90139374639a87330d75371615882ad1e590abe1578dd105563712372c7e70dc922ae47b88aaa67b11ec23a8f84974f11dc238847d1a892c4e1df83a5174d2b9e5898adb074e2b9a6dec04308812cfe99e8b3e855f0ad415782b31b794abe38392ae979f1f9c4794b4d8c9218f45e7463b8c76191c3258b4ca6ab00fc3ef8440a6a712bc25293518e6a1ccc35a534f88e211b47ca534d806e4d2e02a8080a69301c4231534780a2041a8f5c03923d5235621988d480eb12ac258834300ea44d29a2d13120cd4d0e2398d72a683416c833533fa4c244ce82b9132a57b0144085810906024af299ec6470c9619045a54bcb80ce023259fcb3f0c8619245e54b3f968618fc59f533b8fe6026299cc4d909f147468e887f2a66f06d42d95335830a4c64999d09b0ad94cc64349202a65f14fc2628496a65b1fdc3fa886b11061104277850b0b7a16222c7c06108a116262c4849d0b1d22963b088a4a65742642b9532983222322227c061089d4c9e2ab81c30b654c968ba80f5074e15c28e9c54523a54c8e4508570a64322842b6531f80aa44bc170914aa63b0a74147531b8ce60a5298cc03b030a025a98bc05b089d4c560bf86a7807e025a34fc69f093e1a9a989c46b08de3592988c34b0c594c3e09f85c9102e22ca986c02f226a096c1a7530b822a04fa3aec75d0ebe12d2206c40d0f314c26008801f04894c1e1678292a60b120c03488e8a60711ac27753018eb61e3297fc7070e814bf6382813b21da1cfa201c40308554bee37386f30a454be61f78a2aa5ef045497ac0ef027522960b283928b3722942cd50f18f8e0d7439f90f108554bce33d86a2a5e31d6c3d452ef897213e28b2c53f22c94afe0dc8547257e02ba8edd1db225d4bb62a591c389c612d2461d1c30c35225646188950c361b8c29544a7894e42ec2d884230f4d4ad60ff8251052149fe33d927f09694aa602d853f256946ce95491b2a5d712bc35052e9832215442c352e7895e161a972c04d035a0292971c557032646ca970d2d109dd4b7e2a88170a5bb47443f552db8316070c8d952d98e62198a925c55724954b5e3ee87f6a5ab41748e252d383fa003a444c80711114b463f88888a59b130c966411182ea0442967c26d0546414a965c86502e5085e0fe8216a4ab130c019925500b61fb443a92caa59b016c04b87f30fee21cc3f792cb88a218f48cf52c98a8a125a8f3c1cb23cd4b1e01d80989067416c41952c5803a0232961c29f099a420a960c67b0d714afe403887e816f129405b91b2a57b035c1a752bb888621bc43888290fe2085c0048080a38f11bc01c91c6a11f423c10b52b98fe202028efd1df0885471e83f85f1238d4ade03084cd015d45be01c844122de01fa95ac5430a8200e4237844f00fe046495a516f8a1645ba95ac4410886113c22885110bae41ca959c2cd051d4ac63398290a4f305c493c816ca10b134c84252af86b21cf2956c58b0b0e1c743ae86fe883b1d9c20e87a6a55722bc42451a9a352480a954c41b02e1480e0219202a54f04ac29c52a5899e2112951c36906494a8620c8390a53f10f450f529d85ae0b641a7529b8a0a14da94cc197252f03640b85295896a05c43b48390a527152c2c252918fda1fd48d8528f81b64a362968508a51708a4017528988a2114c264852a80d701ac036834e8c33132c30c488d911a2122449c4fb0a5614648808892a50f007c12152858ce60aa414a9069013549be21b926ea50705141a7528180e60d3a93fc43b244549f6057905d012d49ee33d90818126420293cc41b10c9427e136909e8bd30aa42f4527780aa01fa93ad259012d23a626f88e8a4e70b340fe9062a0e30dfc1c1907081cf07f414c821501ce1f72332c6210cc949c625f82bf009e0292937c67b234d49b689391b4a4d7025c40687f8a4d30ab404c52678e3248e2931c17103c6498a932c8c902e2498e2c581c110c9495e92b9066a4c313440dc80b2a4bf041c3928108a4bb00fc15685ed24b7026492cd1270885495e40092558fea0262929c67f0cfa1bfa928c4bb0d41493e08381090e4a) (ReplayFast.packedGroup 6 0x469c717803d03fa0a740a88309013a4f7c3fd87f30fee20a482c8215043603cc70a824d0a16040c47e807b26aa391a03dc2630026006c048846900f6023467a424d8bc6054425984a10026008c048810907d6391c35285f11cd903ce405809103fa30a40498e23184a0c2406880f501e6142c386835f27b20dfc1c18e470866143c2f387dd1152045c12687daa34f02440498e23234e38ec18c8e1502ee0c2406893d7053a02743fb880b01ea142c9f58e670a26391a9f5d3df096212840d4858ca7bf0fbc1f68926a7b302440498e23096212848ba8e67250a249c1f6858ca50b0fac1eb89a6a34f0a7404880931c460c240be837d234e39b4942800527b24fa28d3c0910126388c14e8309234e1dbc9f4803f1c8d469e04880931c4605f48d384b309424fac35251a7a7be0544009801b0122178c118808d234e391a9f5c4b309424fb29efc4b309424f7c9f5876f0d464fb611b869ca1c343844e053eba7be024467a8033053a024c711830927d238ec18c82bd1c2a27140bb83ef124d4fa60be837d10ab02741e488550ff14f7e0488e6d0da639c29ecc7731ce14f5e01d803d1c2a0c6471750ffa1fe25329eac11501a64cfe24780aea4d7023c11582c2a44b1c9408190e6927b0f3486d4151927a023c04881510292032a85ac2a3054e3bbc18c8ef4a0df00f4151913c9ea70a8c1538f53063238ec0dc8f789ea738bc0dc8f5293b33ddc18c89d785463d424bdc4b10942174c2c3493d82a2052407f8101026212c4250808f012207c40f9858712f6275c6ca8e67053a24f24ebc13102a2052425880ff020212840f9858712f60c2404782cd13ae338c6f9805513b20c646e181fd0532099c01b821520de01f24ecc093011e372c1be8181126224ac20c86ea93af04c40a88149096203fc08084a103e6161c4bd81f109520a7449e8d6f00660154912807f08d213e249ec36902fe250c49a93d7127a1c7c1f6832304560bcc490497b8126023c00d80911c4636d468f803300aa0b349d287f30fee416c3f79067210a01f403f8f071e3609c423488e91e2d05461b4809301224cfc9358e2303ba03240f990b502a225ec1a3834b1e2a0b3416d89d712be16544ec526ba7aa04c4184809124d64cfc1b493df068e4f629efd33f06d24f7c9ec53e782ee05fc76753df83ce4f5499f809106960b6c9f2812102ee05fc76782cd27be257c0dc8ed0a4d749ac70a53e5859a24aa9efc5cd12f54f5604780931b6a369499f8369096212849ea817502f637cc2e9858b21fa41dc85f8dfca7b303240a853d5811e024c6da80911b2a4cfc0f393d50ba2077c6fa81b912394f560f3808f012636d40488d95267e0da425884a90192077485a891d0b664f7a99fc3690126023c9ec8da51b6a4cfc1928dcb0dd20df40bc839503ce24c299fc08f01264f646da8da50962128499f817502f637cc9ea81f30b154f5604793d91b4a024c6da933f02f637cc1b4878b1bf237f483b829f07da27040f990e4a67f023c04993d91b6a36940688de9061204c49ea8091059a4cfc6fa81e727ca07c406583ed126a021c9eb82ed12414f96250808f228607cc6f989430b8a37f29efc1b91be94f66184813127aa024c9ec8e891e1600ec26393df012e1fcc3fb905b101603cc9f1c007276d4f863c586a2a7bf0da40498175030a060c7898ef503e6024c25884a10b161c7c3c583ed1e323c743a582a927b743944e053d9861204c49ea926b1d82131c9ec93db0ff61fcc417905b053a0b349eed3b7016600240ab828ea7b74e9401f8eaea7b34f6414e809aa7b30c2409893d524d61fcc82d87fb105e3b0426391ef053a0b349db8ebb225e002468590791dae4c1476986d91db14f5e0f38926a7ab024c04780911c2a3654711926b807603440bb926b01e54f4e14e9200a25725344a38703126a254449883ff21e1293e0bd8db4927b24f42b28567149d24f649e856312a1115e096845722554f461b89108a79f06c498353cd83fa41e2934c03d24d11e263c486fea787152c26b93c281a7034c08a815ca70b015c9c253cb8b16161c25a87890f06146c8b353c38b9a16da9b8c4d126e14c1e02782bb0149235e46b8170a5bb10a49e151c18cea4c1a8bcd1790add3dae96e807e9bbb37741538f6a919303648e0855911924f2692f851f0211427e01b909ea78f01a423153c58bbe18a29e1c775078d4f061be818102c14efe06e81bd02d94ef618c823ca77701bc47453b984e6080c11e53b7859a02c29dac60b0c061bfa9d9c1e301714bae24e92eaa763123426a848aa75f0bec203884aa75b0f9c3c953ab89ce01bc3128462a2e3024c2ad838b22e1113e266844ea75311fc27c85a315e54e9e25c878b0ba606a4352858b0c16180c8cd53a5853a02629d1c67b09764bb48c684b4a74323e43cd539f8c0e12fc9cec2bf2111491e030905b10e6491c058539b807211e42205337807e1102227c87320b6018422780af0a524cda9ccc05b08a14e5e15a8098a35b05d48d640858ede02129cac44125eb22842b551e18c0e1a7a451c56f23c2228a196c35725e9050608e88b8827305041968138a7270d6439f528180e24a029c8c8ed0fe54e3e8e29022a71b0df45ad538b86160aac55d538988f2015426387f30fee416c3f780b1015e02049ad81150816092c1af90caa5c34b8403f538780b6))) (q (q (ReplayFast.packedGroup 6 0x1dc04680cf052e49ac1cc93df07aa0f7c1f58951126224d447e891d07fe0d6c08a813f0fca21843e5842a819f033c0f68480819f0d9c03b8151040207ac14e890505a626ac4ad89b7019e0d6c985880f102e1f9447b88e710c210ac1cc81b7134e0e844e2871f064a0c8c081827b136622a49b589c0836f024c41f839513921d440db438386ce1c8c1188326840305440fc8927127a44544988287125504e608b81d703c6080449089430706152403b848102a223f41ad829724d60e649ef83d512a224c43aa87cd0856217c42d8813109a04e41c2803b0159152608b81d71242078c234808f095202442a4822b058a4bbc065454983ae120614e8926870725941ff840503ae255441f893085a7249c0f581d712ca26aa148d267217d0a260f684f88437178c93a41b78b2e1e6a08bc26300f6054404780130036024417782f305d206dc16e811701960234234821b01361fcc82d8289098e02c4004800100bd0a262348fcd260a3e547fa864324e9086e25984a9099a491c8dd411785e60804177807b2402045a100c1d703c224d208bc09300f60bbc17480c90006086c04882f3036e0b7435484b1094212a408b82011a3e3c1c78a82710ba216dc9d48f168007000c2688d1f006647dc897421b807a07f410d42018612023c1cc820113560b0c163823723f61fec8ae4201927a07ac1be8930836f27440f5892a822f006c0648117203235c47ec8271202a056e23f88e8822f03242e88263022e056c13886d91af1056e86a8f7b20424f7c85f83e121ed045e25084a909f211a423f8f711e823f847c393df06320c6c93a90c10bc62342056c05f03fe01ec02f809d0fe6416c82c8009001602b40db82d306b6045c17e815b198e202442f829082b701ec02f809d0fe6416c82c8009001602b40db815b05a60dec212820103fa0df46398c7d046e0c4c18d93df07d61d2c895420180be0bf403d809d0fe6416c82c8009001602b408b81b702b60b4c1ad8425036a23b404780911012210442188f9101e231409f807704020a241c191c520ce1e7430e80cb09020fac4aa894b1256108412f82da89030df403d84b1094212a49ea8f7f1ee217442db90bf27524352169c09d0fe6416c82c80090016058424793b682b7017c04e87f300f623b482c800b03fe0d6c08b82fd02b6269c0b0883f223615244e489c50e561ed440493a082b7249c1ad807b013a1fcc82d805f11da07b44db80cf02b60a461be842a82b7002443088af0b920a2499e40cf8f9a1f4c4e289c10e3e48e2056d33f02b9017e04e87f70fe6416c3fd882f00f6054410d8291120a23ec493848127be0f8494289c513560bec1ff875506b6033c08b80ad00aa017c0ad8313063626ac1ad813f101e2104394874b1381056e08b835b18e641b2056d28511f601ec3ee815b059a02b2067c2fb073201ec0498c5d070a3bbc42783191d1201743ee80cf10120b4c831405d80ba017c4044117a0b2416c08b44818522249c0a88905013a1fcc82c905b00f607ac0f681d7135626dc4ad896506b6045424087cd18e223b43ed813f261e205c3f284c7116621842e3842b0a8a4f8c9e04c718ede0d6c3f9905b0ff620bc250809318b23bd424183a1238a4c6c78d92f31e3112060a88905022a0d6c47d87f320b61fdc03d83090126271488d89a705f6120424187db859a1fcc82d87fb105e4182241cc5d1a3e04fc064880f1e162104263805f276d120617d811527d2056c63e87dd00aa4faa148c15100f6027414883df24d61202148c7db043602743f9905920b61fec417807b02a2024c24188fd126a0d6c9eb83d5057a24c47778c7318e20dfc1668291092212549db912f01a64faa836d06d027d4f5e935815100f60274240c48127ad120e04e807b02a20fac935848327ad4fae09f805f20d947ee42b84b3094247ec1e5448387d649ac03d815109031fcc82d87fb105e004c00d82cd24020a3c148837d09223dc48978d3d011a120c24093d99eea1b6c7bd53d78fe6416c3fd882f0126004c00d82cd24020a447838491225e347c046848309023c5c36d8f0aa5671fec417837d25651f6e04787db058d4f56476837d1ef1469e1b5832491530dac3a44117822e4f523edc08f07be0fac162822b12420bcc49a421b813a1fec4148309011e082410d85e30fb64f7c45482c50966128434e48a9861202743fd882904361f6c49393df138a0f844d5928507fe0e648d389c1061202743fd882904361f6c49393df138a22a491c536d90ba10aa8d3c70921e122a61f089ab250a0ffc38483990e3243c44e047db813a1fec41483090436178c10a820900f6054425984a1012622a4482835f137e1f6c8d393d70dd21c7c1ca86a5134e0df49b653d78bc60824250809306460cdc37589a706fa4db48448f7ea34f01ec04e87fb105e49123edc7fb105e1fcc8df87da937f0dac38c83228fb7024c78d85e304c6270438186450e823c5c46d88bf0b721f6c4df48a98412023c16147db8966024c25486690c4211a4783824d899a491a079c57b021101ee18480930122388c14e91a71c5e07f401e807b1c7605f41be809d0ff620a44178857042a0a3c17383c280f702448d38e2f007a07f414e80931c46054418480130036008c03d817502ee3854084850b1c8e4d5404c84690ff620a410a8263011a099c67a407b8122) (ReplayFast.packedGroup 6 0x1e641f589f306a61c2c1864799884a0fdc179822b13291d5e385830e86671d5c1ff809106661e644ed86a905b91cae5398a590962024c25481eb03c2251c4b885b702ae165c78a46b186ba1c041d087550856218c3bc45498e0e0c32249c71f0645120e1b890768903000c4f9440d8766281c0a88a6e878b1c1c9c9437f8e261d1a199c6b10f7e1d5c20642d390720c3a054c0a906190a4e20c86b8852300940098155a4ce42ac121415181260f743a64139854a370a054c83726d9017e02f89fc80f706e44af405f93ca0ecc50640038126023c0488309000636546da807b015205d402f837d059a03cc42983c3085237f2079c82b20b20a4c14784950016058202fc07b0152023c0018dcb07d60f844d5928507fe05d49ef89c500be499c4e040a9815201ec493808f000602446ca80931b6a03cc4a881391b960f7c49a83d512620ffc02f9267129904e6049839906fa24c4375841927c903ce054807b011e024c0018db522364f7c498837d1b9502a603d808f0126000c6da80911b2a0c24054876f01e610941f18dcb06fa0f14429905b10560b348ad93dc81e703cc1488003011e37f2079c0a902720554054808f0126000c6da81510026008c0bc81811b4a03cc6f94155a23601ec0478093000636d46e583ed134e055c4ad904d1bfa499c88b41398152023c04980031b6a0544009802307c643f46e58109030215ec6f940a9811e000c6fe807b011e024c0018db524ce288c49e80a907be372c1be8a090f862832054c9c50f86270203dc003011e01ec14f8df880f7499c001808f1bfa02a403d8da5052e024c6da84b309421a8c87e83ef0f1643fc0bd8df28153023c001829b1b9501ee047800305320a6c6e183191b9501760be81831d11000e16980a9000605d4933813902fa01ec14e805c822f0a8c1548f5680f712c4250858b03c607dc4bb896712e6259402fc70121e10176001817505a604e40bb817d022e0ccc339911b0e3e499c2af80a900f6054402f83ed07c623ec4ad89051382269c4d581e30e520d8c17d837f0fa210ac0aa885f09a2017495f405f8026008c7c0878f1d461d6c084857b00bd045e001813902fa05dc93382d302ea054400980230f163e0475181090af60a4408b805e8667499c0a8801300463df48128ed507da1e0c08489c126d2439209cc09302723c740f181e105210b4e05480030126499c16981391e263c740f181e1030a062452f8e891dea0fb485a93da85a7499c054800302fa05fc9f38f7720260c644eb833314be0fb44ad89c103c64392145c4fd0a3d055688d83ed136e24144d589a70b8e0d6c1ff9051085502a603d82d30372000c0bf817d02ee06d40ba8151012202a40aa828b13b24f9a145c4a9096212842e7914303f216dc0acc36507c644220aacf531da102a6933807b05a606e4001817d02ee06d40ba815101524f9c7518ed905163b42055c5cf03f102a603d800305a602ac0dc815902aa055c0bf817d036a05d42408f7706323d4401e81fd01321fec3f9882f051e0a5424980a8866707dc199448182a2499c7b28fad1f4a0a2e2e78480815705640aa8157086600fc04c87fb0fe620bc82d80a927ba124414940a9815202ac3eb828b10890b4e0da81398272499c0498f1d000605d403d8151053a0b3416981f90906288c1f6899f222e1084978448381260a74001817502a2023c009801b0046024477a8183031210a47448f13135604242e9926b0a163bf4065808d08d24d52169c093053a499c78e836503ee0ccc218841700bd04e693380931e3a000c0ba815102720a74169848183f20cce1ef83e321c10b4e2e886dd1e1504e6049800302ea054425884a91dea062478985cf03f216dc08bc3652211033e4908649129902b63ab879a80bf299c53f4003822e04e400180cf124207b40f58291022e000c09c80cf124207ac4c581d712ca0544480835b12b2045414b807b00be04fc3f2886108560b4c05680052566026a169c09318b247fc241405f822e04e400180cf1242075c0f5898b12ca25640a88901052e017a067c4b30942023c115926b058a0fb41f589390116451c140400382720b4c067800306ce1c8c1188323034224e4045865d05010b4e08b897f124207ac178898a819f0e0c001c0cf0272045c03d81510126023c04882b5135e2414493809b011607b40f581d70fee032c14889b71356256c3f784e905d60d6c08a8003261e00cc9a540cf8902054425984a103d6075c067829d120a0b4c4ad89ab0d42017c6ba42018066015494880808273080409c8480836f1c948594139866608040db809303d6068409c8d1f1a1600ec2a44139866606840d483ef03d6080409c811700f6024c01980550e563c4c74493190fe61fdc82d87ef238a01f478d879d1e320aa4169895b00be26aa3cec4a125e51cae0198549853a1522199c201090208040db813903da07ac199454982a2241405689aa86670a744d5895b02a2241403d84b1012612a44b2854900be347c0dc837d1ae2269c41f85b680bf0d6c08a807b012600cc02a809d00be02b43f982fd03fe317482d8333104606ec26893b68a93024c69e872b1de908060db8117040249ac49081ed0a911cae01980ac8a9311a4250808f0952024427c80ca840306dc08b807b07d624841b3822b04fa09549f241b7827211a40a880130036)) (q (ReplayFast.packedGroup 6 0x2fc5fa43c98792178c01f8be7888621c43fe93a493770bfc17d82fd007e10cc14e93a512ca1fec3f98675105e1f5c624828f00a60b2c82149599376265462682ad24d21fec4148959017e2f9a4ddcc75055a49a43fd882912b202fc5fc496585f60bf401f89ba90ab127425786a487934bac34f876f186a30fc1e4899512ca2154617921f189d215617d82f9007e0ac40c48854987f0bec17e803f09761a8433589bb853a26ea1e4c2fb05f200fc63f82b101321fec42b83c9030605f461f921f18c130d634f92eb0f16312c650899512ca315490f8c3498974bac668899512ca312c36e8c669897487c36e8c4a99a31a7c3c586dd19a142d63b0871f22321e444ad8324a16712342315091803200b411e508f862608fa841c6e90dea1842836c467091531266678965189141a639b812b069d418e39a92d8a0c312ec3c581a92285417e2219051a28223c27a9c319047d048e09381229087011442148c983162322796c4d5275131f626691da98e7134495f4c71853e420a3ccc2990f31317626390908d631f1c358481d82ee207262cc03325992d061b192fc952f0d5c97b4a9580c24b0a4acc03712b11cae1ac872a94ff15149e04291a1460a42539c04326dd11c623893428c7718ec5a04075868201d2537c47524a929ae022920a94cf00dc8ee407180e2478a52fc4332425035617f80d494b30a7c82f4a49808646d2169c63305a515261ac85488b1f012c9dc4409899a163a056c4090159287626f8f2c941b0d6497f463782f645d22dcc6370b71282627281d3084202e2503c4bd25c927ce25e93ce93cb0f8491246818e3e4be2300c6810c01276e39b90b893b31c5486b49d785f60bf433a829493a312ec9f049c98fae1fac04049c5886e12d24e0c551153126ee04c9069052926ce8a08442935f15440c8858a810b0f2404280f492cf00fc4b390692749269e14e93548b3b14fc2ce47dd8fba200a091c1230a5e4f224d1d25f0a3d26560bf9315225a26524cfc0490292440a4cac2ff05f647924c5c2ff05fa00fc96b86a692ff442c35a49778b9e161a4b2c03f05fe0be498c851312c925ce02893bc92e300fc936931892cf0bec17e82cd263925960c291770fed257e99b91ad0d4d1196219846492b7065c8ab495985fa0be4894495585fa0be401e821492a3016c9ad494d898611cc9cc494b8aa206742c64947831e0e1c0e0816a927b070c2ab818f02d924763038240922b449c8db437786ee1d2a482c2c3211124069df834e91fb137425a485ba70a216c21548fb90ce21c482d87f1263d23e68c9808291ef15d425a48f1898a16fc27748e983fa17b496748df8872459a468c47b04e21dec84e48c581e22a5a459c2bf0d49123e24784ee91531c5c3a34863849a1faa430c4350a7e1324422485f8aae4b6a42ec53f0ae1213e2b684c521322a52426c86710e2416c3f880b105d20202421d08f088520e6133829900aa00dc3cc80809057480c09d481389a202ba3cec04d01491e663f5905b0fda20b4939477ba57221c230cc4750c311d461ee921a8e7b137427186288af315e4290472b8a92438c95744a9897e0292240c0d902d5103621b80732371101630684bb0a490f463aa877a86671c3c18741418b2a0502169c2510d5e22ea157c36326d50a261b086490e850a1e25984a9012243ec16e415182560752054c0a90966128435080a9004a004c0a88003048905460018151143a02a4009802313e60a1c4ed911503e207ac4ca8915020e251c4d180eb1d310a1e04780a913760abc0a88a1d05120f4c143428982a2287405489bb13e6023c1578399051229ac049833307a210441cb875105a50cce05489bb050f0a1c503428982a2287405489bb011e0094009848306e2499c3a582450dd20abc14482e513b50a26049841303d60e5c1fd415181520bc44dd40a9881a120450e828914d60d740a88a6f0f8e0ccc0548a0707fe46f42068481143a0a24535815114de1f1c0478333058e0b1405488390f390cce1448a6b090228740a88a6f0f8e1c041ae840d0d0e1014539883f140e1d5419944058e021d4c199c77911e2237c39f4151890228741448a6b06ba023c0488151140e204c20282c307da27cc3e8870705d6276c12a912105b618c4210873d14e6236c47b8332880b10341448a6b090228741ae8209102608ac4f98549106e21740a88a0707fe1f44215428989022874048828920ee0ce419b837505b610144ca428994de1cac9338481143a12cc250808f004a004c25480910d3a1f2c16280a904860a443cc852704f60a24065472ba4ce12cc250808f004a004c16382c304860dd483b869c890312cc250808f09021cac535848306e21d2c38b882b0d3a0b1a415ca4914de27cc25884a10126004c01183cf07ca281c4a3810f0b1a15a40788e8b03c2055c4b8472b890227cc206872b07ce0f3c1f28a6f140e1d54169c1f7128e29bc383835909621284049808f14b2162c3e285671c063c843bd817705a623c2395c481011e009400982c321b6090c0fb8a0722c6105c3954481927a0d941ef8a070862105c0fb872a881b0e642068a1d03d6436c4a38a07074a1202206c399081a27cc935881385e62652206c39b0819101617389da815320fc539815114de023c16382c507320f3c1ea8209143a27cc20283530e1602a23cec20914de) (ReplayFast.packedGroup 6 0x4b5e0d0831907e545ce28d80db0211125625d9172852b125414a516587d604324afc4b722ca17343f9886712bd47de11f8beb23ed4b3e1538ea6a59b110c2f1869ea587130c98152bf81c2148a95cd30d04ba0d3a10dc4bb0d3e275c10d858aa56721a48e9c0ed088127169d889c50915459626b85cd23a543ee8e29018a19719e4839424b86be015489780af0496432a6bdc7130f2125664ac8d7b0b8636023cac79502d9005e014801726ea079c0874bdd809232740878307069d25de2a581a312ed254601f818917ba1dd48b246ab898625344a886ab21f54ac60b6817103820e44432867f0d39468e2f191a2a55f00fc04c87f710d6110c3fa88830fe621cc82d935525264dca8dac67523694aa68a9803f2711432e08a840b21954a963e58bac843705d410d518f8b9a463a94cc0d90316041a94bc5530b754a4e9398140a1b316f427748bb8f1612ec35246f38de6147a0a0c40926ee4adc8338251117643640a05291882e1ae2455c307115546d601f91b4a5170e5c1fa528586020c1411e5273a0ce1abc204526d81c21bfa935c8a906f1098683b874b0e2e1632036c06d04c1496e23b846b08f2357a64dcc9b1faa11bc6b64c9b88d611e46b14c6398c611dc2358c9aa4ab11ec6b65247831205f4786523f9ade11bc7eb5239a6264d8c6ac506ba0d635e2893d1b7224e292291ad235247211b46ac52399ae648d623d846f1fb5489e3108af326921ad44bf85350dee1ea2912c4d11089486e8108d79260a3f82909c7232545472e8e59202a4174a042988466a40f174c25b858aa403060c7c15107a20e3b6a8ffcf7503063b1a8fdcf8103063b8a7b5c0551ed547e629f856aa3ef0f640b851e38052005c08751dd8fda200498f51db8306062476e466588fe19928e9c54b089d46f62f1925a989b31348ddcff508da3f328dccff10a263b028dac4d3235b0b5446cc8d9013145ee5fa8172a2ef397c2358e54a2eb02643fd87f3105e416c90392b0a2cf05fc10040f386fa05f407991f8a2bb1fd4434895e833b15440ce858a98ab0c6462a5159896e173494950e1a1c214d28abd1471fee451c3698ffa91f3099c47c9268a28f1b5436e9024a2830df4079512d84aa29ea627c5cf22b121260c88c4e81ab0354424458983461622895c46f233d42e685c807e91a73b1c80188d31e1d0f0e26483c291570c04086479b8e36184a2e3c79b1156171a445c1a90b11146609d888b0a3144a606d851ea243173c2a588cc8c131bfc3048744a2370df48e0511789ca072c05c51158d66198a870c4fd0211255690188a10a8a144c0bd856c91330c54085482b8bda0a644aa48179132205c4154745869e091c3a2866292a3016c01c8081262e11444a8811921c1442e0df9328a207104c21850fb886621cc9548844a1ef00a49a350738a22143483940cd819a45ea878d32b10d943969689380a1c7189c23350e1917243642dc488d89f6223428c50db8f3e1db286bc2430052043a860c029048942e607487d6a137064c94b48c18bae230430d4c81829a32026abc37d13fd334606e802e999f0c041828242996308ac1b383eb064132863669022993b01240a280d70211320e13b8273069d06560ca817099030c549a34c7f828a035c0974c758ce60a948e74c67805208f20e9c1d318cb0b6488849bb89c226ea631cc9908da32aa123c275048d188e06e817284c3188c1304c6181b2064c0844c5581b206549a34c4f8aa205ba626c46b1fb5312e625846d08f6355a625cfd308de35aa240c1930901270625e89c098930be423c8c3f88ee35ca61dc5512531018e0488063009644d2617c23b25152fae00a923497bf0c04182824497bb426c04e49d7893a12bc35149bb8e6a1cdc0378466932b06fc0b749678a264c849014965813a449c2204819a40620648e949598b7e17146c34915922a480a4aac1fd1085252e39a8466916312ec91f480b89761a7425785848793132c98b43c38a8e211217ccff508f6359217bcd6908f6400a0b0c53f0cea4a92092c30106060fea090c307060605c205bc12502424d1a042c967184a030c17c8c9d07920a5c01f80990fe641643fd882f016e12ec17f82fb012a25944eb82c3092a1b6c1e1808505ee05f40b042f785ee2f74632923318c50f0e17b8bdf190648cc6404085807e02643fb880b0ff6215c0c88551010a22c461d42f9816e06a43c583c9057a0a5c17f82fb05fa00fc21980990ff61fcc41790590fae014c4b2828f13ae124424a866b05960be41e182ff05f632c462a9043036a058a1e1c03f01324cb423c8beb007e02643fd882905d2255217cc3c9052e00fc04c87f710d61e2c25d894b0a16111c2f1869c816f256401f82fd07920a5c04c87fb10ae20bc17d82f9187e265405b8c2f189e0f0c175828e816f00fc21982fd05fe02643f987d700a61fec41782fb037e0a3c4dd82cb031602da61fc03f08660bf417f83c9052e02643f987d700a641643fd882f05f6259483c828f092a333c1659043036a06fc0b18c6092b30f2414b82bd12b200fc21982fd05fe02643f987d700a61fec41782fb037e063c14789bb059602de05b80b8810b0bfc17d82f9030602121e4c9670792309261ac7210a450f2606183c8985f30bc4ca8189189d30be63f817d18c10f261e48c9c97eb156c9134beb817e2faa1e4c3c908f2)))) (q (q (q (ReplayFast.packedGroup 6 0x25c3fb87ef0fe6416c01993e6a88f061462c53e982924fa2970c68309692e3e2398b8e92bf0afc12048178a96257a295c5c31f010d7e261803908de016c96192e111062204442886910e61fbc22093170102143408c835f102e14aaa22c97f25e1496601c925922a5449603084cd2249510e3a390a30e261a72a20c4c710ce21ac82d8873110a4adca1fd3770b2a13baa1ec22b0775094e129802ea87715ec29054398a1605d4232416188660582849c09109ce424a973c49f25cd17c61b882608bd717c42f58fb0a86f10dc24554359e520df477452a7973e0e6c5d945a58b4a4a9a37ac6fb0dea1572a19c3710e912d2e31e8b4a969310dca1946398c9218e431f8b48a867135425a54318caa096291ad2351f4d50be4ed802f08ba04b429c542d9f020df4793479d83561e72a15c345066e09f2419d3b710662004412882d042a0e6c147542983724d9a468c03911a1509623292750fea18cca125427a56e2224961542591064b0aa11c1c7039a320aa10c0c5090d415e924905726e1507e0c28b8ea83b12bc12650438b9a2a2e26b84f8918b2a2c07688c495172a2c0778ad48c671fcc439905b0c664a4a5c6c2d92085140628084ff02e11e7625f82c10f390f069a587ed10d2299a1ddc36709250eae1808367069d0ea61d483a3077a0eec57543a987522b441e08b8c87530eac1d48adea8370ef41d58b86a833136c27c5417819650562e984f889e713cc2ea5413873a0edc1d78b8c939310d402d847313914f363f68080a6170bbc8cf507d806e099c83e525b84ce09c47aa4c3fa61630fa036c27500d90f0e21a83c29897496c62549c181262702358c3ff0d61316623e8c58a51f0a649e642058c0608128d9c0bd22ad22ae06c91b28de71c443794049809222aa890c553251d31fe0e6912080cb019463f529b8e2e0a2a093c127253532be9d08caea6cb137c9b253cb835e4f2a94ac093252949fe25d927e843b011410e507185f641c20e4d28103914e9e15e93a6a55b12bc9565065853e4192a08c7630969503e9528bc6a81b1104221940b8a2223020a0d05b10e60502a04c1b52651501e2ca8f78a24b1ae435a82cb0c2e4492a02c85f1de518ce3f987f710e621ac20486330885500e23592aea80300dc1338080916317fc45848a1888622842b74205840a189433e534d84ce4d328ecc0390fde21ac8ec934aa5c3130c23992e0a7ff0afc35053fd92fe0b6a9fdc62124de4fe635a897f23194fde2378862a7eb11bc126527788fe4ce28d6c2a9235947a68f492769f833a947e086d91f913a9636986cf1f892f5e38d8ea50c251b9e3738bd719054fce6eb82a91f512f6e3e88bdaa7e31edc3df87b1176d2f6e3e58bdaa7df404c7d685131db14fae1a186fd0a694fa602488c890670b3441993b6a7cf092c93b48478aa2065c2c341958ab606522ecc5d9108d42e601a90b8a2eb0ad4166917491fb155c049843711f92d461608b50a7cb416c84253e383864ca20e8c1d10b6d4f860bf91b0a7bf23cc3bc53dd806602720ccc199260d44ee1b887150e951bce1ab80ef0621019e29080d91902024c3738bd72152012c03386f3020205141a78c830406090c017872111bd1bce29080d92152497c62a851f09fe44ea373c6e70de52f5e37e86ef0a3d2ed65da93dd17621efc5eb53dd8f7a1f545dc4bb58fa21f3c3db8bb49b5f014418c82449b3b37346ce817b1b5d4f6e9ed90130b7e3fea9edc5c10b863fc29ebd01b1fe61714805467d8cfa17829eac66112fe0dd494053cf8dba3e02943c7f52749169e0259287011916862d385a109693346025824106ce320c0338cd0a78305fc04b53bd856202728c3c505024e038a409c055102520c638b874a903f207c4189186a72701bc270846282bb206c0ae536f84ce4e4a04fc341066a4dbc04f860705054ee60d29270a7631bbc37e8301060e147c0875079800a41e29d4c6ef0dfa012428f88aa936711e44d99380813f0c14180809ea7431b74662409f857e49c404f8244a72701543cc934aa7131e2c44553858e96198a0e5c1cb22214dd6182830100a2090a415c26910554dbe1828301009e0afc11e532d857a4cb28dac29d23694db628a88c0a61f064498753698cf612ec97648ab829222aa99fc303060e4cfa84ac47d21294d0e27480caa67f063c0b5532d86060c043c581a907f5317644188810fea416c62e532b807e49d404c817526594c862f18267042d20ce41982f4a63f01549db4c09853a0a6c6045195857a181c8ca531d8d2e184a5a6c29b169931d682a8c74808f023c0238af6a39312ec9374b8f80762e3a57bc305060e10dc8e44ae195ee0e9c570531b858212a2987c551024122c630288b0a61711e49854c3f987e35221c5c26d0105065606c838b03294c3639186fea61711f47d35303901e42dc29551dfa3be4c5a904c60524114bfe019831900a2016c8cf807f04c604c4475c8eb12e54bf623584731a914be6019807f23264b1a8cbc607232d1e2625d8788a0e7178c405461980b6186208dc11b20e5035608d80d4a5ef0e9c7c052e582ee3c2a4dec9a5042226f28ddc2a705463ca2626d1bb08ee313277bc1771ded3a0e741817d03123a2a966c03f10d24b3296dc17302da063c1c850c78aca3b3a3c4c78b03391e0e3c187888de31bc486352d987662b12893d127186d) (ReplayFast.packedGroup 6 0x1f4c1ae88e721ba100e20181dd164d0b1605082c4a937525c38387d306ba0f1446e88e7106e43741878403085603ac59383ff16022ea4a49949985e22dbaa4bc3af07660e6c5b78bd317521d441758b84a92b0fb4a1e549387b60592395c63f04261caaa3ec649041a1caa8b5c2e717521d445c250d18a96162a745c1eb03c216626dbc0230026041a54bce8b18b636da2e3c5c718b651f2035c06b0171242e2b290f302ae242c0768e8a870b055c1c2475791fe45ac4978953127e0d5c54b80ef21a21d5aa48c0f101da242a4a4c925125e08444a4548f81da3b3a3bbc3710e950e1608a83848dc3031416145fd86ca0f7c21842af8f8618fc34482af1682238c46e88b710fa17dc2fe86e10a261dda12fc6b504be1ae2a45c03d056e02628bac67b0d69233e28d851d119d17ae7d985eb1e690ad615a82cd22ea421e33980050002421a2fcc5f90dbe17f210bc045042d4e9e1d38abaa67319ec25d84e726a2237c8cd9092a5cb22c48495137857a1a7a62fc31923c651b262dcc5b18bd3bbe0da942698b705dc62d80c91a3d316e0bb8c5b18be030c7114c5fa9064b9262dd48302ee3c2c0bb81831dea05d40bb803b28fe3bbc25b85d300aa317c62d8efd274e3c649cb82b50fe6416c8428f1b267211a4a474eef82ee3bbca3f81770076522c89b548fa6aa03b497c513780aa0ab489b548b88d2029c03b80952916523625b9416a91713649228f1aa74f1e2c9d384af240d522639b873508bd521e26a847f25dd52169cb905da0ba4212a41c1770dba3c72a40c6d51e3151fe0bb81851e2551f6767817f1d1151ee25c86a0a8f303c418754778d1e1a5425a5165a2ca0422458c54d0962129445841ab83564c1aa3ac559276951ce256849b058251c6a3486a2a8df49e43a64597a8d20af42cb546d857a36baa35c71d0a3d51a63c0878711bd507623c92bb80724aea8f9c479109a47ca992c71f064947b61338037289946f606885450a26480c433886d20b2203484c9324871711f41c548a1868a0cdc141489f85360a7414f82991c76365473693b91c5d214635186a10ede178c4504823897a0292203c03f0f16274434e82972379085e2f68216870b101c1c281bb10462142394c72904ca210446d82710e8515ae33d84b92885123e436886b21322214247856a8adb144c219856d1136227c422886b0cd647b4524463d8072016c040863d1299213e2df853f109d221e84c888711e1113e2718867283a113a957c46b053a4aba90ac4732429519e24693aaa8cb2204a31d05b276d213602a84c7007211e442646ab88f223c443986aaa8c3140c2d5855ca8bf0db4a2ec25504f905769b881b90a8e03440ae8800889f11ac433886b089e22142de92c2a8b3036ca2c545b8a5a119aa2cc051035e0c6428d810ea8af135c2a984b4a8ab140c9da533d88f6297a8ecc47900aa4764401933ca67700fc99d545389724222468c05511a15146039862708c5513e36688c112994cee126933aa7ef4fdc9a5544d80aa4d2c3ff908490c7016c4318080a0f30a7483c93a4a89712348e650ed8f021bfa207c5630f66103a28cc1190baa157c28c48f781d604ec87683c48aff15fc47b544986ba1c1454b90d122454fae20b918ca1af0c6402890d6a7cb1c2c1d9830c8de71c5c1bb432d8de6434419651a78e32469a0b2c165071d4d5e38c836b064d04b60969356907722dc41d413d823204f29edc6ef0dfa327e2bd851e899719d4265887e99334e8464f4047981e011c64c53d78a7e16fc4514bbba7e22f6c5dd5043896e410a943c2a9181542ce03784e1216549169229055a0aa4712470c8e122a5464e019919301311a163428b48a327464c89551ad80c24f92880d05526793b7694387ec9bbb20b48e7485b8736216a6ecd3eb08cd31d61668c7523dd2c261668c228fbf2c242cc8fbe8c971f7c55c864b15f91f7e32486471561111e01f87df088d2c2e21c849b0b161492583cdd9160e2c2a6ecc7cf0f922c526d8c76d11bd2e9e20b87a88dc71d9484646af9b6237640bd8d9e8bf7012c6ee44dd8d5e312c5d3427f91c6237445b91010bf61b8c28b413989ba122208bc117027237e2129c25304fd37761398ddc949f144c7444939927205fc0bd8dac9273380c0bb8edc8967128425986a48b8f36945278df28b2f126c25686a4881f1d4c2cb840f0b8d02b6499893f12ae25144a78705015923d649c893b005d02b63dc873b11ea02b2882c4bf0d3934fe7ba818703023a1a672cd2119ca05f469f50e38f8a404a81ec499093a16da7b3cf811ef2170c7ba40f3854e03ca78fd3db27ad3bde03984df21c52c1e3e18b069d0736e46e781811c01377610182409b3b126c255858695d32ba46ce8e83030a3bda6cecae91b39369e0be81891e3d19b6269866d2359366e7538dcf030a3e0a5eccc3f18923e6a5a5c6070cd12c3e5878f671ef92c3e3ba87731f652c2658387c90f622c3a583cb150f9e2c32357cc4b0d5e3e342398f9a8c5710343154aed82921232574cae915da366c0c08da695db05e48824ae983063a0a552c5c51eed2a8e5728ae90f722bb231cc639207a2d2c5ec4aa18ad2159c52346af9896353a2ccc6af15422c1c2cc8b0e9543165c2ca8b088d5f2a8c550859315490ace6ee82b3056a372212bc6af1181094e12b8252a7cf00e4268820114be)) (q (ReplayFast.packedGroup 6 0x60c76c47038e061b5c7ba81831d591c0e7c081831d711b8e3bf878b0466100c21585390c761cd4301871b0bc6013c02586950c0e116c38084272336004c3478019096a1cf417c83230dc6375436b8dde8e0313e426a84d927891b8e1198403085614e431d873508b6136c3bf878b0096013c00c80310026005430186070d1e1a5438d85e3084e466c25a85870e7a142c222886710e61b8c54c91f106960d141c8927903aa36d46fa8d951646372a371c6171bd2338c4a68de28a73116c201804b0c06181c34786950e3614e439a86e30e061cfc00c8013096a13e4380919a8e0714e439a845b0806012c02780190026180c34786950e36178c38184b509f2109c8cd47038dc6136c025804f09aa032a371c53909b604e4025804f0c06181c347862d278a097c26c80ca8a7310ac22d84db08061dfc3c581390096013c00c80130c0e1a3c34a86970bc61b8c29c84b509f21ad42a684270e064ed229ccfa700a2012c0278df724ea47ec2bf8539094a457426091dd113d1b8e201804b0022181c37184630e7f13545ec4701a74232aa371c04b0c0e48d22bfc70116f21edc5ba45759a2211bc75e453999ce0ac46a044e1859a394222dc6070d1e1a54a2186070c0608cc201801900261a3c2bf84e10dc6174c2bd85750efe18ec17cc7350096013c00a86030c0e178c22d8509276a4e8464282f9084d116e22d93110a711b8e39e90a30c7513862e785d30af6160426d84030f1608ec028804b009e181c34b84e10e9a1b8c5a68bd903c607d439f8d971c0a2c8c6dc473f8e7e34446228ec71d66386462092cf25511cfe62d88c515f11b8e7bc8ef91c7e373c6a090571d4d138600a85810aea1e2c93c44db88060064009868f0d2a1384a0c84db0afd138630390a308061dfc3c5813900a2012c119804f002a178c39f84e709ca138426e93c5084e18ec371857b06461e946fb8ed32216316a3d2cafd15f62c043dc90208e7f181c85184030efe012c119804f0032004c301868f0d2a1c6c2f184b50a9a1e94213933923361cd439f47a58c0e137461f8c49291232149da473f8c761c0a213d3a1084d1ca61588f808dc7181c02584dd094a1304028804f006200542f18703276a1424294873f0e523e047e286e31dc51cfe6f28ce723be376a394c4dd09821ca47dc8f8d1f363da46a78eb30b86060c5c74729888621ac44284c124ea05d48ff90d923491c0e6568cd90d92335a201c5e30e361a5c34a868f0c0e004c027804b0806004430189c5094a0f548cd873520d91c063de87cf16f51b8e0c192748857181c34786952885100e234878b06060cd419f8403085630242188bed18062fa4214938c880715444e241398c0e178c2018139067e11a43ad804b0032004c3d482df26d21a042158bee8d030144025804f08562f845f1856792e22fea09cc4030eb61ccc11d804b0032004c30186070d1e1a5434b871b276a04e43d285670a7a4fac8cd8a830f220fcc0ba8469009e00c434786950d2e178c32092751be637d46fe85c110a119063038fad0db23e9a2b3c4b51532136424441398e661b8ca2b81390969100e201875b0e66180c303868f0d2a1c6c3d4833f0c824ed2201c75b0096013c00c80130022180c303868f0d2a1c6c2f185a10d02138c3d192ef096a159c2d593a1181e32142308bf31896100a340c68f0d2a0064009875b0e66012c027801105be0cfc50493b528ae032a320c7a50096013c2c186410eb600442b384230ccf2e3406546418032004c26c84b5231a0d14316897e8b07004c00884df08c2140c9374567a5e2006400987330f4e1b8c8e1442b80ee027c2158c150db2306a215c403191e1b6464b442797e6303c6428403853a4962200cccb1886305452f8c8e87ab1cdc3af945487a3021c33343b9821a45944df40a98152190431f8a38876b134429f9064870710cc43f435d831a37c2197c75b0e261e3a191c58323ad0c864f087c713bd07462ab84e503a10bee27f851e85131c143a042578e1e094e1288256827f0c3441d9038820b02d416d4079975e525c5ce8079027e2dbc082839904a62f4c1dc83a116022ea407f8a2b19621ba45a382e725422e12129c681292a2c045a3839f22d5041609f8b6f292e2e745e88baf17921f4c08283ed1f01041609f8b6f17a2525c5ce810511ba21f45d78bc90fa62f4c3808f8107aa0fac5d48b010ace0f4209fc07917a2525c5ce810511ce43745d78bc90fa60d7420183b7076a2f4c3408b0080f32ebc1298b4700f20bb45b740798512094c5a38bc9175e2a745e89497173a041447287e50fa6109c1748b8500f20454593813f17520e841908bd2827f1d44a498bd307722c0203cc29706ba290409f813b006a1ca403c82fd05f60bfc3f0882f051d0c861ae842705d22e143a88ba905f60e7c58083210e5204fa190c11503ae2c9a144c253168e2f245d78bd1292e2e7408288e721ba1f4c1ae842b07fe0bb45d48b6f07aa3e02129cbaf292e2e74129822b2931094ea4b8b9d06ce2f245d78a9d17a2041447390dd11ca1f943e9835d04a60e64190832309261c945e98bc10ac61624871425388560cbc200813f170a01dca2e4105975e2f243e9835d148628fc9b58bc10e7e1d0c3818631179a0a245a3838306ce08c407e810504a5525e5e88bc9175e1f4c1e28bd1175e2f24a4d8a9d292e) (ReplayFast.packedGroup 6 0x23f429b423380aa47aa09cc271040102be09c8469015e014402780310c0e1dbc23a82f7182a380460b8da91bb6382c28984c11c0a123c11942f788ea04e423480af00a2013c01880150c0e178c279840105ee05d422d8fb11db63334221947f10ce10ac0b681c320b606d40df9029102639ca22dc04f00a2181c057813908d2100400c80310026005434786950ede178c0c2817f188e441c746893d0856116c27886c489e711d409c8469015e014402580190062004c303868f0d2a1a5c3b785e31afa353c6888d8b08860614289886d098242646c1924d09ae08ca278c4f1096911d636c8474898314fc2e0939488eb013c23a8dfc891f0064009868f0d2a214223ac13908d200c42f18be71f591116268931e88571d7ca3a44039d9a170476243d5a8fe447475842f78272178c23492750c8108ce09c804b0c0e123209cc2330032004c00886030c0e1a3c34a8403091e04e417b83350682443c31d873d219e12d42cf846085ef08cc24781390c0e1a3c34a864b0e0104e624780510096111409c862905ee11ec2368be307aa341a17bc48f00a2012c6828c3108ea0f547554139888a123c025804f05ee04e42158cdd181611d41ea8dd28857123c025804f08f611b45f083d519bd04e617b8445091e02bc09c804b0c0e1a3c2f1842b08f611b42b383d50aea358c3618d6088570bdc222848f0272012c303868f098215d421584751aaa1b0c6a944c1880616f4057803100261a3c34a876f07aa2d24645853d0e7d10ae2ba8f930d863e4217bc4450dc6123c20185bd015e0144025804f0062181c3b785e305ee13cc260847b0856359a279cce108f63752222c6e3080616f4057804f0062181c3b785e3088a186431e84f31baa37ac6f685130a7e4e5231ec04f0d02302a30cc48f02720144025804f0062181c34785e31b46367c66d8c0708860f544338da10aea21cc30c8daa8c53100c05785d4888b1b8c20185bd015e0144018876f088a13042798c8d18621e9464544f38466123c09c86030c0e1a3c34a83d50aea18a438044c19f2e3ab43d28f98888b1b8c24780af0272012c11980310c0e1a3c34a85e308861a04433887309e61c0430b87e1088a18f42ba84c11ace4e647e747e18dc6123c05786030c0e18a41ea90010d863ffa380d4430c7515d626c863c89e7178c93a817f031225c4018844310ce21cc0ba868f0c0e02bc3408403027215d422284f30c7b097c86786b48aeb123c028804b0aea18f43618d168c7b1b8c24786c30e0115d6119848f0c7a100c02880151d5215d47474701891e01447668ee707aa186475f46e3880602bc27485d48aeb1e049da855903c605b2247c4030b7a02bc028804b009e00c430386950d2e1dbc2f187010dc615d42478fb11afa40a423c8443098a4d72247c45b1a9e34446c184c5091d1b8e38080af00a2012c02780150c0e178c37147018806014402780190026181c34786950ede178c38087e11076305460b8def10a3515c26b875d276920ee2de85d11d8e3e6c0c2851321e229223f0c0af0c0e4032380c403015e014402780310c0e1dbc2f1870120190f5600980110d1e1a545a484d507a91c062de85750e023ee475987a58a7e1cfe0c288a28e0325c476945759c0236a46ed8e050a7e15b628992f51491123e29f81850ad9100e05780510096013c01886070d2a178c201848f0ae91b167fe8ec71f36400c215c1850a2614fc21545758d8a15d47008da91bb637bc524941909f2219c6cb84d509b2416c6f288ef1c1115d6380941909f2130426a84d90aea3ec47398fe508de1cfa2bac5751d663f0c7268f8d263246b43f9457592e215d470c873f888623ec92c47039bde1c067fe8ec712e23e6a247c403015e0144025804f0062005430385e3091e1b8e6fb86c50dc63e9c23c897124ea05fc883893d1d191b8e7d88e011db611e493a8175249651fa247c76f0d8a116c7d8902908f21314221886b110a13bc2e1902a88b7116c6d48ddb1c0a144c52484790b7e123a22dc6e31f72116c75946e388f225c422190511dbd1b166be8ce71a9e25c4688463d8e6a1cc431d444580261a3c34a8a9926a611122c1c47d0c79116e0c293d6888b004c34786950b062a643af93b488574c8c52442f785ee3e62201c6070d1e1a54a218051015e148402582330c0e1a5431d86170e6a1c042158c3f08061114757845b1f45192e39a80190026180c303868f0d2a1cf425a875d0a73154c9da445ba742012c02780190062004c00886030c0e1a3c34a876f1a92375c0c2944727ae3e1c7d2873d096a0f561ea8460888b012c3038c3f015e0144027801900621a3c34a85e3088621c443587fd110a111422d8ece89b715549da445b9b4a342c9f086c5149e23c476b90811da11116289804b0c0e30fc2f18031088621c43fe886710e64e84057804f0d1e1a546f98d6f0d8a25348d88a7320223f5c0ba947f1eee160c26f9171276910ae29082f91f2a3fc4760851308072cec3248bbe815f012c11986070d2a100c22d842b0a7218ec38080af084f30fc17ccc491f2902be3018233080610ac29c863b0c0e004c34780190d2a1cd438d85e3009e012c22d8701084e466c25a873d0982136c3bf878b00a200c400a82f90a160c8c32586e30e061114433905b0e7e3dd40be81831c2634247438055281202ba39fc6d71f02))) (q (q (ReplayFast.packedGroup 6 0xb4c6cc9157183e12246f38df1017e33a436d8e0b0c0e082402d80390d0e130c60c8c1d095a126c21d8027094602043f687eb0fde1b34416886910e6221435092232736110c9cc9317052e380c38685d7118223c419890cb256912267d68121086e0ae417282d31b3202fc674803922ae379c60f8c1b095a126c6e3907f0fda21a4371844285cb326c0628df108d6379a169c2b9086e0b4c31882e5018a1224325859505021904134898e8c970ae436d86cf200d190636d8f4e8b2b0afc93889b1031a06940f58f8114260e741db83af140228f488c89ec85cb0b4c09082b90db637c2169c1211bfa3eb417282d3095a12ac24d8019004e128c01580c50b2a1904030864b27421a0401c884d088611042f1868f1ec231e4844824d24fe02843f58f5d22de144c74f468f807212b424d82bf23e51a066c88d39273e362a325c0c505ca192c36a8d8e8c9719042ca8fad05ca0b4c25684a30072192c9a587eb0daa0934818464b8072213422084430e1a018426382650daa23044a68879100e4eda320c59505ca0b4c21b8feb1e8e3fbc9cf86d51fd916560908fad008a16549b7864a8b2b0b947d686d5008a031416984ad094619046c785952061190617293a10c823eb402280c505a64dbc6c846419f5a011406284ad0956126c21d8019004e128c015824d224a4d443f5886728e641fc22184411f02178c28591052112488c3ad80a121be4ac4087864085cb0b4c0908fad057212b425184371faa37c48029009018a35b401c82e51e9e165613393f685cb3eb415c81211be203146b68039086e3f549cf900723de200440188690fde110c9a585e304c60ae40908df1086e3f54255802d003200ac12080a105762a547c0837b02e245f2169c0a71f5a0ae435482e500ee00e48f680cb289a098c36682d31e9e165436090068b2b00b400c860712bd0b9609082b90d9a35b40628df082431654362868f1f5a12ac24d843b003210e401586810e0205d4172850b0e760424a41818327de04846648f810f061632172c46b007e11049aa886705ca4d0239dcfad0d1e1b14340870102ea165400c802b21151c06235803f284a1a9a2cac6c5012a1a3c05382b901963eb421c843702924e0c0f981e703ba02247fd802b095605b425185b3005a0064010846b146228cc4b588f50b2a520c77046c3920e24a407589a48d1f3eb401f82b9003200ac21b86c30d1e3d1c72e9269055a02fc3fd87f71936358c41487ef26aa099c47c94010a1604c40048215061203bc0868ebe8d1f1b0c7d682b9095a126c21b8e71017e455c64d86870e023d3c63c8c771a721a3c14b94710e511c0621b82b91f5a39c405f8c9b22ae1b0c04a84ad0936485c1568c0518062354371c5e30d421a74a3482c28d871a0473886c30d8b10dc7f046c38572455c21b82b91f5a02fc64d8d790d0e082414e868f8db64d6446a935523261fcc386826510e6513a340c2b91ff5192e21b8de7018a358a319c1fd0b97099c4e44593886e1212169d0050d8e402215ccfad0c96031c340849b005a006425184371fc237f416982b924ce13e429386590486485c7ad42d38c96032424d84a3286e13e215cc2b9018e37f421b8fe10d0200e40618e7105de0ba492b42b98c62192c15c80c71bfa10dc7f086810072032483582d30b96298451d89990b26197432b88ad14da29dc06188591ce218cc8c992692089172e382873a85a7192c15c80c71bfa10dc7f08681019241ac46d88e311ca22fc45b88af0b2628cc4c9865d0cae296c52e80c31ce20b4c8c98c7d2089164e15c80c71bfa331c6618681086e032483584e90b9617242b293e7018639c215cc681007210dc064906b0c960ae427484ad094628bc523848b0c623f843478a4d0b26030c738944d27ee409a2c9c4371fc200e421c83610e86236c47288bf115e172c2e48591099211042998867148a21cc43085950b264e644b68a530bba093c211861b0d521eaa347c02d0032149c9338659132227bc1218a4b04223d6a340c0c91af1192e21b80c90ba63eb483582b9003200ac0f681f309ee04249f78a2e85730ae40638dfc8c83345c6958d810c4705e432042b98a16032421c84371f5a3f846bc805b0572148428f862302ea06843254623886e0324835803f088221c43f880190056457c92f42b9998a332425684ab0936009c25185d3057206a49e58628857310dc0648fad20d6142c01f844110e21ff46628cc9095a12ac24d843b004e128c7c086810c52481c311851d208e027415c90248d0310dc0648fad20d650e2325cf81086e00fc835844110e21ff49de4641808646f231ec019087200ac0a493c88c5312ac21c85210a461c749034623873212ac0158437030605f40c480c30c463c740b681b50c523edc7f38061099a18ee01f82b123a20262314c02b095605f478e81710242126c90385d30ec2161c38e8cc911bd188e255849b005639e470f8e290ba622ac46b4619926e27fc1d68a2889cb1394048855525c10f06136847b0781180e0a28070846b089411a802e826f045409b417b9b66368c0bd8dea8b3f2b841cd83b315d5163e55d92d9157d15d604985512391159e33d84d90d7113ce2c281030b1513c60859129020d13060288319057a0684475448f807211d623c905e88b70c1c07093b488570ce4192858e880306f431142f78a6a) (ReplayFast.packedGroup 6 0x1cc40f784ad093610ec00c8439004e128c015907724ce429c19a8375120651a49108987017a147c4c48991021a0e6c0778ea0815b07bc12080b911ca23143438121095a126c21d843705be02b481f86a10cc61d44a4a87d1087229b453b8a0b13ee1f542eb835307361c3c53085f5117a1f9c19980e505ca293438e857b0a490b960779479122e07a44a740ad824202b439e42df815a048439e824111ca02e421c873308421d6c889834111fa09d606182da83df090405688e5024212b424d8439131a09d40f789ad0e7a1ccc3ad86a10c0e444c14c8c6884fb112c7c34275815a2634120812104ea0eec39e4275815a09044c6949513d61a5c50f870f017223143438121087610dc81f842114420b7c97885d70d5217d445a88bf0c360cac19882750776289213ac59108721f3c50d85a3142e224450a82578e3a327a120c0ad11ca048413a80ad024226343e5899a817302b405c898d05d6260a05ec731095a126c21d802709461d849108d7a817302b44728121017a02e44e9824104ae0c82120c1210f7e278c39984ad094651a419f82df0d6e1f4432a89de817302f405688e5024212b4251824101721cf439894690d720b3c64a40b98042128c399827d28d202e41668c2084fb12b4251873304fa51a435b83410ca223f213ec42305bd090605688e502420084251824104ae138405c827d05ca29f43e987bb14ca371454242e58242239c3e387b51b8a2a0213ec121145228943d787c5145a371450d40bd815a239409080bd04eb1cec12bc4ad0936196c34e4165859a392205ec12111ca02b40b28257017a09f443240bd82ca048447280ad04ae126c00c8275017a075c05240bd82420b9409083d113a61b741668f75017a38da1e8c1210fa20bac4ef83bb86ea41da13ac3bb09560084251802b02e602e413a82e51c6e3bcc16689cf12c2055c050892c85cb10a42cb427584ea09e417289ff075e279a13cc2991e5109d64d089a905ca0b3471b4257858621640f789ad0fa2270a0b2c0ad11ca23143438121095a126c21d84370412181c13a83d120660594a3d85670d3a50f4317865d04ad059630382790a9209d413d84ab0042128c01580cb017205943ca838e8a9312b424d802d00320afc05288b3048a229485a43d191ca09e430380ad118a048424d802d00320f442a482bf014a091438f819f064915261e8827904ea09ec30382090d0e12b424d84a30d4250f431480c30dc227ac50f82570bf2195432b88bd144a4bbc3f381ed0b2a1522370c4ad0c0e126c350943d04f612ac00c84a300561b840b9865d0d6e195432b92ef282e07b40f9810715d21d0e3e8894e8dc312b413a84a30ca21adc32ec4290d963db212bc9eb13a6287c12b8a208ca310ec25184370c5e195c960904d25dd18a601084a311fa032c05c81c523ea31ec214859487a3181c256849b0d3909f6062942a848312b424d84a30d6e194434e40ad91ca23bc0568121095a126c34e865b11ad02b6477836d11ca0484056843107d20f8c1f381ef0f1612b424d80190d42181c32e8651048251a41a08c69276230c413e829907a21b0a120c73318d60a643a141ef895a126c32d86a0815b0db44628121095a126c21d80270042128c1a38349067e0d142098417082a10449109469017223eca1e86e1048209ec241802b095605cc00c8439086e032c29b81ef03e207ac0838ae90c52166405641ef8242006401581f503de041c57489570f6e253a370c33f069251a4090836d068a105c47d86e104f923ee256849b0d42181c32d874304fa031442c48ef91de267447d81210f6e120c4cc48fda7423212477c8ef11f600643998417086251a41f3928518d20a644c048ef82420dc44cc87cf11dd23ee090899b0f9223be0fb899291d71f1450d48e78f8e1f3453048e5918a3e9a39ac43b086e1cd4316946911c70ce48574259887610dc51082591319236e2d1853291af07dc3d548c58db20482457c7d1024122b639988a38eb6237a44fc35327c921f60778e9290f307ac1fd4861834a4c6a42cd1bb1b920aac6df44e1859e1382190c32113a5214638a86109077276411e46ef866a1bbc3a448078242437c4df87e18eb61cf23d5c7ab14c21f0c53247ab8f921f3c53e47a593e21f044fd474393961edc4e1473d8e7a1efc3e88a808e7f1efc3e58a848e7b28b43db8a248e771cec51487c314491cee3e887cb14f91c063e88a608c970a7432546e3899a0ad2362c4ad093651c2347c79f27691a064a284f71275192e90793588c83416c43992728c3300cc5314597814216564ff89370c320e94a1e89ea891312ac0158937077e51bc514439da53e2852172c2e5135a0e8c4f542e5873a0e6c4d242d38e6a0d241a6873322910ae617789ac848312b424d860727fd048625684ab0936009c251843705723eb409082e505a6090405d80c51cca30ac72e8c2d19fa130c36d8e7d0d9a1b547408e7f273e51cc71a8f8120fe099c15587ed0fd61fbc95d886910e622142f1939b27324b0c93f90890c2e39e4050897f0d6e1594886892484830ae47d6843702420b941698d9922ae12b46f886db1c161224303849b0d3a306c60f8597003200b42ca82630486009c251843b2446437c3b0875b0e3e09047c0802b0d9a0bcc70686b9016a0b648bd85fd1aae36ea2cac12118360ae47d6843705ca)) (q (ReplayFast.packedGroup 6 0x1abe32f8242865700b400c832b0896090c32a8a20858f04843e582c68d173ce43b88f348cbb10dc7c787711f1118a621c843711b50b1e15982c70c5202b43c983f107de0e64090865d27e6270c4d287d30f7626e44e5904d2602257438e89b5289207a4483465d815a06943c94629858e0acc17281208b7302b416242e585ca07b453242c7856616e4314813f058e0ee61f589be858f04fc4fc865d06ea1d2c13ec01900561c5c528827d12320ee4163427d86ea10e421b874f2706149c32a8a55147a09f453c465d93f202b42fe8a711336084479946578e2e147a2fec43b0bf904fe09f865193b2193e179899a827f00b400c802b14e2499c4fc824306ea20c4528813f12320434163413f8e1e0d4c1048121214a19542148a790da604fa314c5b905e2271a2fec7150c2516e609087bf056602b43c983ef07e200b400c871307be09143c6875b139627ec53a85958d1616521efc43b0c1a184c32d9090877f1f5409042b3877e253c1599267125d0ace1df894f056609e449b80ad02420064015830907be23fc08385b912a61c4c98085f58f7e255a2dcc309077e253c1598279126e02b4090843b08721dbc3da8b0f12ae0fdc7d490bd0ee21c5c75880ef127d0f7e1df894f04f224dc09090a70f96254a1dfc2b304f224dc05681210f8e1f4c3dd8953128a255c3c99301209a0e6438e871f123e24fc497944911fe07cc4a242b384f224dc090874304f224dc09082b30faa2512159c279126e0acc85388ff0af624fc01580190212499c49782c781de3aba159c1210956126c00c84390056254c2c687c7129e1bcc9338717017109e60fb81eb04f20efc00c802b03e2041c1b283df2212499c13c80ad02420b1c159857e87bf02b40908331018e17f42fa85b8877f09e405684ab093610e41df87930b0e1c7429143bf805612ac0f0816d02421eac1b88279015a12b425183bf018e4f4488186b90b7109e621280ad024212ac24d802b073209e41ef83e5079e0f9c0b8862903c207c40fb87ab0b16193c3ab8651141e29944bc890b14a1194655086d31f65193e255871716150efe255849b0b1603044a987c9128909e60f583bf003200ac13c83d383e2041a13cc3bf066202b409084ab093610ec21c802b04f20f4c0b88241125203040fb85870bf21bcc39886c30c5f30c43c14279815a048412089c70f9209e21dfc0ad07c609040909267077d18b60fb858a8c53048400c802b020e043c0fa86f30f5517e64dc87cf138517d625684a30baf104c94845b98b721b4435e8f9e8b733e743648fc68b2b084c79c43bf938e1f0c4e143858e3a043a198c49b00320cc214fc115065909d62d48a8284830a7c7d440c187aa1aba05cc1070a4502b609088c501820efc05c8385082607c446280c1015a048412088e304e909066478c9104c6006401094690d8a09043d582bd09ee496c0468d4e870b23140608121070a0efe36e8f9a870b231405680b901820e1464784ad093610ec251843701921adc6a787350c5a496c35182bd11c50e1606088c502421b2c7e1436f86de0e1453487af14c90e163dc87c515090dbe53e8a810f662982188c96f128a28141c28912818302e4256849b01821a743028777018202e40f7c8d7024103060f780c106210cc60f580a4862302e4056812105de270c3e7827983ee26e2060c4ad093607bc35080ad04c6165405c801900420dc432c82ef05d2268488181f1011a03020f7c0b9090602e41f388e3015a098c34b9063118a1a1c09084ad093610ec01384a3086e198c0f7862f2582104c88185fd066a0d441b79221077e09e453a87b714d909e621c82110e1e17e445e887b0fce237418880e504f20cc42cbc71d0a490efe4fb87b713f50cc652687b714a509e60778741122d07be05682630d2e418c05c83e7095a126c21d8027094610dc20b875b207e17f421880bd066a0dbc91091d705d20064015810d13ba273448489d5042221f205cc1ef015a098c090827906620efc05c873d0e661cec17486cb28d21a5c4e99115192902e6398827906620af40f780ad05d2274c2cb946901820cfc1a080b911f9165e0f783bf04f20cc415e80ad04c60484256849b0032008421b869d0c0a0c8432c832b06ee3cbc04682671a890efe13c88c502423244647946904821cea198c1ef057202b213cc1ef015a098c19889ad077e165414d82788b2b00b400c891c877f07bc19889ad118a0a6c7b44331877e0b0c1988597095a126c9f643318b2e07bc05688c50d0e048421d84370d2e287c17486cb0b2a274c10485f9116a22fc2dc8a21207e0cc22cbc3bf015a098c016801921d202b41318121095a126c2cb80bd28861cea2cbc2c3077f07bc0568121095a126c21d8437057e0ba44e980a1126e16544f585970d3a28a439d87150c220c841df832b1ec5165e255802b0d2e1d4493c8a1f13fe0844a1a4595824212b421d802709460c044df873b0e7a1a5c4038733244515267ba837d1df50f460ab8ef28663499c39e420d937a083410789f4865728a40908439086e1cec32787c90f62288450d8a2d0896236c50b43219426196439d42e58f9a1f4c53e42df91ce29f43e98a64848312b424d843b0d461a7415e885083df0bcc05640c1818251a45f8826718d503065f7826718d102f601680190c0e090a05cc0c105b502b612080ad0e26) (q (ReplayFast.packedGroup 6 0x3a8213fc27902421cf413c8121087610e485e8a8304fe0a2416f8a2511d628a2144c13f02ea02b4255849b003200ac163871d021e161c3c983dd014a24f4060427f827e05d413a904883bf048413c81df0e7509d6255802b02e209d40b641df8c6204fc0ba80ad024212ac01582c5061a0c0438f82c702e222b40ef827f0f760cac508828901820b942bd891b14a603b4757428986021c7c45681750936006405283ed07a2078c4be427f86021c7c456813f02ea09e405681210936006451687b91436145c052949507da26343c9832906c2157c2bd8209046e285450f82890e0a09fa28bc27902420c0438f88ad145a1ee450d802b027e05d425580ad058e05c421c843701820b942bd85d30b9e243c50a853306c61c140768519142d077e05682c7027e05d413c8121093600640ef879307da145c05293f30f7626b20efc3010e3e22b401581750032077c51687b9143615ec08481f31435077e180871f115a00ac0ba84ab02e200643dd832b142215ec084851707a2077c4be451786021c7c456849b00320fb405293f313950c3609f817504f2048400c802b061a043c38e85170af61f4450d87b9190e32244518a2c8a2f04fc0ba80190056043c244c71d0872147a186c13f04f202b421c88af13d60d64383830d0f260e6450688dd106e51e42cb8a14861b04840568279027e16540ba8517145a1ee450d857b142a03c41868ea1074a12244ff45958da6324a28bc75b0e6605d4255849b087610e4015878311be1c7450a858701e24134750816d074a232c4ff43eb886e3aac06080bb152a383a1e8c39f07a10f6e4b180f112d90c9e52980f113f50c3621d8439186618ba162c13f02ea09e4090843b003210e40158a2505920b142bd8a4d054a27dc08783b101e230cc618830c854b048409f8279144a0b242bd8a4d02ea02b4255843b087200ac18082c702e2282c1cf82a505ca245c0768c33061b1e0c75042e58e3e0c040ba849b087610e41b492a3064e1e0c9838c53186605dc60642a582ea006401582a502110b1e38f876107b21e3a152c2c902ea12ac015817114160e7c1528ef302ae077c4ba42a58936006415242c5887251ac0568793024204fc13c8a25059205d4255849b003200ac39e9301209a1c7c0b6810f056603041ee80a4854b0fb405282a4856729340ba8019005627dc08780f102ea12ac015817114163a140ab81e312e905560788eb0827f09e409082b3058e055409f873b0b020b14164c7d514c10b1609087d102a904fe1628155058e0acc0568121027e1604197820f8faa1efc534413f841e055409f8120858b055409083db041e04fe3e5813e84fb00b400c883b0489083e16382b3041e09f44df81af26ad09f61078155058e0acc056812104fa1f1c17281210b020fbc164427d841e055416382b3015a0484162827d0b020b2638f90eb06550b160d883eb054b4fcc4e1427d824202b47d48a7d0ee60acc79482c5054a270a107c2b3015a0c3413e85171f520b2453e868d041d0b2613e830d0bc6145c15982c70242055416f857d0e4e09e4056843b08721f1c3dd89f9150a42f4507839b059216e41fa42c99e52084c16489c68a2f09f40aa82c7056604842c0844b8faa1c02164c1a705910cae1958a690f762982195c7d30f822a0213ec27d06560acc163858102aa04841dd87d513250f6e39882c7087610e43c18377866a41da195c27d0e260acc1638581061a178c0aa80ad02420cac37c8c690f1e0fc4106432b8e261cc421d84390f06237c19787610f4a0844794839b140a1f04508427d861a055419589f90c9e1c3c0aa8353058e157c1598121087610e41ed857d14a21cfc3148a5509f6145c44787e7206e271c13e8377217a2464507839b22450f6e09083b98faa2992195c15506431f2c090430d82aa0b1c1598279015a0484186873b0bfa1f2c538430d88761604186879b14b61f4c536430d8bfa1f5452d420f858a270a0aac279015a048421d8155041e184c2fe871b0e75083e13c8a1f02aa0b1c1598279015a048421b830d14521cec3448f8f1e720c844c68211041e27ac1dc89ac864309e4090844b21550c3621d84390b02286c3de87cf145a2894399832f0f0606c41f88c93250e26b20aac2b3005a0064186832102aa0fbc1f8824486430cac0aac279061a287c51480ad024210dc39d87c90f621a2450d8a2d1f1e18a450b815524ce0c820aac02d00320552195c2c7056609e405681210b02286c3de87cf145a0cbc512430d858e0acc13c80ad02420c3419585810e361e3c50d875b06ab1ef4516432b84f202b40908a291f521dcc7b2430d84120b1c2af82b304f20e6419583f107d60f6c1178a2913d627fc4c6870b0eaa0d5418687e711e61df43698120865709e4056824113590b1e1598279015a04840168019058e0cac514879307de0fc42ca823d048a1c6c4ec87e10f19165613c832b145202b43c983f1135a0fbc4f58bd70b2a287a195c279015a048419586550c1e287c2f587711f51195609080ad06561a2c32e8b0f04f21b0c2fe8a1f08962634108820f0d79112e32a865f1442284c3e487b10896286c5168629142d1b0e090876f04f21cea35ec9ad07d627aa195c1210ede09e439d8121015a19743b782790f921ec450d8a2d0c52285c9338279015a3f04190c121005a006419583211426) (ReplayFast.packedGroup 6 0x10f44f7844b07a20482225d3db07d50f9e21d843908950f463e789f086b307bc256849b0946146451283eb082e0cd41e8812082ab07bc0ab835907d60e7409087cf03ee05521acc359067e0cd40f78157095a126c25181210a4e0f4621883e703ee1a8427c86d3195d07be25388af0a2e055c25381ef04c21ccc3ad83d113d60d6409085278c8e0cfc3ad82c50f5241342d1859112d2285c08e889127b6285228bc1ef04c207dc28b8120894f07bc1308121094e28940fb8516894f1c6c21d82f305e2266425389c28a2f1b7436981570936128c21b84f918c632bc34b86070bf20a6463743bf83ee077a1dcc7ab0241098638d88ac82af055c5098261077e28ca0abc2611466126c01680190042128c01583b90a4e105c09084f90a2e0c0c19a8a0108621b740f081eb267e315c4b5815711e9149e521826114661ef40904517915a048438987cf14750ee61088a3c84c309842938a3a84c3098452182110a2e28f2130c53306ea098483b8a3c84c3128c256853304c21e5c35a8a370d5a126c3b783b9146a1a7434490228a4f04843e885268a67149c179898e8a4f07dc5094519949a28ec21e8a6c8a2f1c4c265c3771159129e117931c88970c0420ac71f0dfd10163ad8d7a858b112c50d87cf1449083e10782c487ef0064015919c87db1ef43db8a6084af10e412b43eb8e3a22b21f2c46f1ad10f7e3db87cf14d10f7621c87250a3d0f6e38383c487a310ec21c830126190ee632d83b8879f0cec1a58282825712ac21c84a3086e14cc29b812b0b6d0f161ac937d0789077e0ef821114510ee6256849b08760ee438a822f0d4618321dcc43b10a10e7e25784a6854b0d0c152420f8b7a083a1b7c71507bd0dae06b860286c300e49c343558536446a198c35722450cae21a84ca864f0edca0d43218f7e2f6a188c03f08850c3626c92ee85cb12dc8c742df809a3182036c2d700d90b2626f945084231dbc10842c786023342073c82701cd0ace26f9226854b0cec90542898866262a13fc49f255909f6390840484c310ec21b943084270224243420d841a265c4c38213130105560aa8a468423077c090821104c21f2450d426183da08440ef81ef01722854255849b126e16342b481f3126e285400c802b121e0424a47421183ee07bc10884ab0872128c21b827d068e0cfc20b8415082209842168a69142225f42db87190a7627ec52b83a7280d09f60f7827f0662048414484ad09361a8c13e811685131f244dc427f83de0dc421883e5079e0484108827f073207840f8874b0dd22e9c2c887c9140a1d54188427f8f9229a213ed26704f907be09081ef0e7509e62088365079a10c2108c1df02421e5c108836f04f21ebc0fb8a2484f30484108879706de077c0fb8a2884c312b42558349082236c2108c0ad024200b400c826104f202e413f9267051242b489d8a71087a084451e42898f620482108c5270ca6090c108427f8f622942108c797094612b435a81210f6229c44fc899b14f208443568f5884f31ec43de8a6484c3077c09087b11451077e21281210e760c843288321015a0484538827f0172294421e8a3d0a4e193a05cc019087200ac37987171062077c1b580b884b3290c53a843d14a5077e21c857d0cad055621e8a5a827f10dc27b848481e352444f780eb122102b6090815504c21cfc09f817503be098414482a504b209e40568121145227ac7d487711d6203ac078890f0de62852130c15504f2048413082b3041f083c1aa42b382aa09e4162812084c30acc0ef871305120964398813f02ea09e4255849b087610e4853857b03c6098419a88df0f061d847578175005612ac0b68a8907b60f444f380eb12190ace0ef8713051209640aa813f02ea09e40568121095a126c21c84a30f261e348b885250182031c15981f3058e0c9c3df8a88858f3ad436a8eac856704fc0ba81df0e260a2413c8259087214940aa81210566077416283bf142a2a242b28eb0858b083c50d42b38872077c38982890a4a02b43c68761095a126c09f817509461e4c8b88259056628144f88a4712de03c40ab8e84856710e40ef871305121494056878d0ec212b424d813f02ea128c3c9917104b209e41df89ff13d628548798968851309640ef813f02ea0064015828882ab09640ef813f02ea006401581550513043c379810682ab09e4159828913d628a40ef813f02ea02b4090843b08720a9458783f7217a1c5c50a856902a90ace0ef813f02ea02b4255849b0e261d6c456878d066a0982144c1210f9604fc0ba801904b200ac0ef82890de6043c24d84ab0b1a09e405689f914a20ec40788eb51d423ac41fb856506f6299413a83ea8513096409f8175015a00640158107064224644fc828901d63ad2152c4ab093610e42c687170a450a2609f817504b20064015810704f2126c48c89f901d60ec475083f706f62a0c49e914307d509fe3e583b884b3499c0efc27902421cec0ef813f04fe0964505839f058a00ac0ba84ab02e204841648289209a25d40ab8c51115a0a9438f82b284b322bc0efc27902421cec13c8a25058a077c05681210b2a22b438d871f143e0c34322863504b10b1609082790e790ace21c946b05650a9609f81750876006421c802b054a15ec3c189f7021e29340788c32851304fc0ba80ad003200ac3c982a50af627dc0878a4d01e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c8d184508957138c1f684a2894f187c33e44a389c64d4484683e489371b7475c449388861104386850d0bb10da616f918106d2124a24bc477240908d63c5869c8033006411a448980321392241c01928ed04a600c81288897006495c412d803204b221fc019212510f600c942e8877006493d443980321682163c019058d10de00c936887ff006461740638032018a1fbc01927450fc600c913487db00643ae43eb80324bb21f4c01925290f9e00c904087cb006425a422d803208b2017c019005d045e2d6811687bf15342a793b510a90f763c5821a87b321c43fe82a326b1086e261821b052e4d5489f932b0a1616f4839421ba59a220c96185bd04350f4e15e91e0877f4bac93c42a1854246fa13ac0190976424c458827487774c8c21f43b9a26648420b1c2cd00170df42a381b924c2200440d882d0016058a1d8c80123dd0e56906888086ef47bc44488f086df23b444043638eea17148bc937286b311ac022884308860ba49a2400b80160a3a0afc80502bd0d4e3b58394866314fc2df856e865f141c9da42fd803219ec25f909309ce023c9b482131162187c88282c5a88a45d2135c6750a8a0df440f832a83bf00dc02d84351102077c440826b10e61cb44a6420b806e220c440888510d21fbc22184410102082c85c415d82f20572135c03700b6130c239843511062204442905b10e61fbc83392b7129a4c5c040825108160474135880910962084463861b0bba125c997854503750aee01a800e857316fca0f427585864baa130c18323610966132944e84af4b444784213803219ec273809109764b94911421185aa44048df420f87fe216a106c6ed0ab907be05d8de883bf0bf417f87d6833b06e4268817f24f9055e281850524de18aa0aac721230904fe96f83d9033904de0cb855101b249e44ad84bd03c6162a095c37d1de1048600c841d26d22a0a08bc019231a50443d440b988e641f2056cfab0d823ea2016c0c71bad00860198862803302b4010801903bd00ae0f683fc803300840fb802d0956126c00c802b017207ac2c583d30a4103c61b188f6817312ac24d89e50b160f72052c2550d6d00b601084ab0936006401581f703e207ac2c281090422294448c895314ca03b4863402781de0f6a010c02101720ee427b84ab0872128c21b8121058a07bc3ad8ba7004e03c44564027804e008405c83b909ee0484162871d03d63672013c02101720ee427b812103de1ccc3ad83e7058a009c24d802d00321e4c9d6878d07d217e4052871b048a045a05cc4830e26132c0159267214e006421d80b90e6210e4389874b066a1e0c244810d024204dc01380210956083c27b82590bfa0dbc15d83f102e2171c1df40bd818e37ca05cc713004e008424d84a30f261d1c05c8659282902e63899267214e009c3c98121065e008405c8581025502e600c84390056041c2918d9d09ee0962013c021004e13dc1dc8713024202e405e88ad02aa0dc41ba82590d2e04fa0aac021004e13dc83b83b8827f0ae44ce87bf131902f6010802709ee0ddc1dc4027817a1d6c013837706b1009e09080bd0eb61ccc01084ad0956126c21d8027094600ac0aa8469058a105c5d3813f244251a406381eb03c210c41fb816d15d21a043e7894e827f12ac21c84a3086e03c61a181e10a6e16ca05ec12103de04ac0904021817a03c4010820f024104de181876106b100860f580208257120c1074021804210dca1080f10042006421c802b0256367438e8157026e148c9338106826f03c405e81ef024104ae0108437042603c405e80210956128c0158437090e18f4244812b017e16c478f8a47128a244c09b80ed02da3b0475d8eef1c2904de31e85c681e303c49338136827b3dd489f8dca826f008405e80f103da00ac0ab801904ae042487e83b081e307b40108157003200ac21b81f70776041c0788761287624fc497893711fe1c4413a8353066203bc41e87e504c201dc09b813d123e16944a040f1804200ac00c8107287607dc05e820d024203c4251873d0da61b2c09f8ec91d96194c8ba43bb803200ac1dd81f3020e50ec1ef80f1274230da1efc02b0032041c49f892f11fe4e840778c36877707dc05e835907631cf409043598e621c4c46f40bd817a455a13ac3b1073624ca05ec021086e02f40458486817b02f464c83ea84c310dc2434157886e084a05ec021086e084c399875b07ce0064015810d017a055c1308697274230dc14c89b5134a03bc483415782ae083636e812082af1ccc3ad83e7017a00ac00c810d095a10ec01384a302ae488c3c58335067e30dc0908f7508620c2c21489ea82af1ccc3ad83e7041a00ac00c810d0956055c4a480f1186e3b0c46f94691a7e1c4c090816d04ea0784162415787e207b40f5840506b102f601587330eb60f9c00c810d02ae02f4256849b0876009c25183bb28d2488409086dd1e963dd474b8513030e10a449f81eb14290eee9d08c6e82af164c010c157086e48e41dc801900420f7c1dd808c87bf429c1dc43d187a211ac23c8d5c87a30f947e8439d8e16227c5e7877884b3055c1ce87bf04b10efe2fa893685730bcc15c43b982aa048439e81f703df0fb41ef8a8082ab07bc0aa83b883df0efc0aac3d1089604840aa81ef0fa214621e8c155084a0d66162812082ab1ccc3ad83e703de055c1ac815513ea) (ReplayFast.packedGroup 6 0x28c36d86cd1c324e7c70e41a589ca13a48ab80a324e205d40d280bb018a0d8c67f81ad19da51042c5847086c70d8c90185130c46219c4278cef1ef219042278d4286c715146758d0306c6345a272c5b91e2613942dc85d90ac6177405d8e308bbb034401c86328bb31b6c2b185d90dba3d722ecc0d100b610d410592c3109a00e402d84352736110c969880110ea4a4a2dcc4e500ee164e27484cb22ad0ee603083b88b17219c6768641089e34a2272c0c509c9158e0518ece89cb13940ffc0bb19e9010e02186cd00c210d48f78801100621a400788771b7a110c0fe81ff08121b6c9b644e589ca149e36e8d8089cb028c08d4359a3de07f43ee41ad99fe480c69040a3814605062358473018a352209fc95b01b215440d684bd009a07740f181070b1604fc93c40a38daa028c2728fa8801747bc400882d059a3c0c1be800b06aa413c7dd8fc70cd60faa051c0a309ca1b540a091b31cda06ae36d8039109a47bc9cd844310061c343f7887704b24d2a051c0c50282139405181ad097a0d640d585270aa20364931895a8a4f13948d985270daa33ea293c0a309ca12f40a083590356281c14b86cd0daa0b346c693a11efa349c0058d850b9e149a1acc6d51a6d050627280a32366281c14b86db0daa0d6483f826725761fb43f587ef0d9a21a4442939b2586050473643598146031436a84e52366281c14b855f01ca2ffc600835919f5151e36d8d4e8a771b6c6b944e5814606b493880c50176139429d8f331072391a29dc6dd1aa9139627280a3035a49c405d86dd1eb620e473844e58d9a028c0268b51026e0314272852b8dba34aa272c0c509ca1b746c844e5809a028c05d80c516a2023c21b84e519de3de40dc852b284d1396051808f086e031405d8a07052e1b746c3816319f9132e05180bb05fd11c67bc86231a450bfe17f8e4719ea11c43f6886924063852238d07f1c5d0bfe25f82ff08e21b342dc854688e3018421a8d051a5a01048f7851703fa200482d8675001e22046a980d111e2346421d8d4c85ff046c41c8e99109a480a08dd1ef023620049988d00823707f40228061086a47bc28b88011006416c33b867910d2003c43b88812406110417f937711e22f9408d439590ce480a066c12b2585028e05180cd018a11c2066c6db072a033405180bb1c990e5636d8395019a028c7d843958db6132c051839526e6171436a902e89971b6c051819f018a49c47aa84cb098617141ca84ee899720e46c540cd818a03320efc8992579033636d80cd01461b5480e412b8072213426540cd819a028c36d80bb1cd50336051804d033e49c425482970256033436d81de842320ac69a41df80c23d546be81658f3241fa095c6db1eaa084441c8d88819b19ec0cf9271019a138c12687eb11024b0c2e286db1eaa41fc6c540cd8db619ec354804d033e12a414b9271072a4b0c478812b1b05028e06292fd019a059405184e503be483444092c304a717146bc41df809a18c40cf84a9052e164c9cf867b0daa1aa40ef8253258623c4095c79d1ef200e4426939b0886142c2b185650bc6050488287eb10a60da49a5907f05e604ac1e344e5809a067c05184a9052e164c9cf8165019a03942728bfd17f234d41acd1ef0a2e07f40228801100619dc33c835910d221dc2f98441111a4dda272c0a30b264e7c0b280cd0d52139496180390c6221349cd844302821fac83f8f5089cb130c274844909c9094e01c879d0b2619ec25f8061033e023c2718533089e09349cd84430fd6142c2f1935b220a04c486f810a8147059406686d50b2614ec6ba86a90c62077c47890170c621aa40ef92c30b7a00e403093a1033e013422784f72736110c28585e302821fac9ad916f269604c406d8263014641fc7ab40a38216023c300921d063e1bfc051853283bf00e4441888103be21a482d88732736110c83384090a22094a0b2c0cd0b26067c02681650b424e7c3ce84a9052e16e46968d3b23de0b340fe880120b620b4440828f11e20df46a6885f1a3116e61ca88f126e617142dc88391e6d16e633d84e3049a3cf43f580b88b5b20e479c45a18daa3ea20b2c0cd0a7635bc0b287eb0b264e7c05c8f5082cb029c82d816520cd14ee36a900e819b0334256c0bb0a7503362d680bb095a033496185c51ce1033636a8593033e013473a8cf70b424e7c25480390fda38c414b882510d2099c0fe939b1392085428580cc895b02ec2d684c309d2112424384ad19e916b605d8e468b4b14cc3c845a19cea33dc9cf80b91c61126624e84990f4607342dd459788d611cc6a5453389c614ca2cac55507c9164e2cb8593018a16546ba45978b261afc0628d768b271b542c9426b830209aa2c9c59319411656026819f017649c425482970b2635dc6998cf5042301841084593833e49c405d86cd0afb3d6423988391cdd151e02d8f3b1ca21e6405c453b88d611cc6784537857a3d4a249c679092514ce2aa868307c909d63668fb4846b139c25d867b087e4d4413a92090469145e28b91ee8a4f138c2a5914f097a023c1f58683035a233c97342fd8cf60bf427393508a3320b41aa451785320b346ee88008a030dec280444d8e5a1cbc22643e981b222ac1f444f789c64d4c8a744e5890e12b2265d39b088602e40a087ea896b005496244ad910a1fbc02d80392476220c440886910e6)) (q (ReplayFast.packedGroup 6 0xa2614486dd1f590a2600292fd09d2049c066846524ea142c2f182890342317c8ab4289819a049c002820907aa0a242938a6f02810f5600282890a4e0dde09386a70fee1fbc235930a86c71b6c6be4289824e1a9c3fa8883258611ac0028a5f0b8a345c261846b024e1a9c3f98873089a1fd444187f710d61fbc93a846500b60a24355427b83123d92002c6d50d9a0012109d107030a480205cc1a128da0c640a490f6800b02e47d480b906ee0d8c9d0821300c2029c066860704f6049c26183d509c20a749e993b710021fd44168099258e001475b828f0a6e0dec7b68c3b02fa3c121eac0cd0c0e12ec13d867b0c02418c34e877f0f0a466c37f83d508d22d2c93390a70b4d0f5606686070976422414b8359024e0f540ba84ad26e61b742de8f810b0e060c28d849a895b049c1668c5c842703347d5827b0c0e1804831821307a71b7472940b989d2455c1bb83630c624e84093812b095a02e410dc6dd204d02e6235812704361e143bf80cd0c024ce405c437789d211241e98b67097a0f4c7d98127017e393c1bb8fbb27a6102e0c2817f1d6a217c78143d386c612f426583d308d203342728fa3024e102c7b243d386c612f42658fa3024e0ddc1e993d3031206140bf8f79280a3a821ead3d3024d0f4e066860704f6049c15e919507a614dc97583ef23ee0f549e944e584f62d2c9339194899702fc72344bd89d2455c1b780cd06c6049c042846b0c6208242618435017e00fc14e8e67185244fc9ac93550ac21fdc3fe887f10d6124a256d403094f1b74394436386c611c636d844f8dba3f12205c18927a50f760c293d286c70d8c1b7c1270db64aba1b1c6db017e0d7e36e8e7c86b31e2c89b42ff804a000c11e42bb857a22ea146c6db1bed09d62df91f884b300549bc42518d9a37ea105c67f0b29033636d80cc83ff16fc89e41bb828e20520d5c6c90b863ef2095c46b07b9033606681278dba002c6fe411ba112046c34e40cd8256049c066829d1a6605069ac87f70fde1fcc439846b26aa235438686d504b244aa095c1270dba48546bc4127819a010c15686dd280602fc73840f58fea20b483c40cd81ea03347999215017e352207ac0f51c8d047636e8dfc82371e2c16140f5819a3ccc9079268819b375c005c0c525fa02ec00580b98dba39c2051c029094d002e07a800b0336028c93880c50dba3d6c41c8d788147031436d80a30daa35d410481ab1f51028e05186d50172112400580f5097a023c06686cd1b1a046c08e8d84819b049c09586cd019a3d7a095cfc723da3ce2093c6a904a102e62618e9d1d6a344c05c91ed0256439208ec4c31aea3d5c05c803504ce1fac3f7936710e62214a1f411ba7c60fac2e781c3024e42ea07ac1410daa03d408e811b031a49c48074141823a11ac7d1411d818a0474256811b09d206ec0c6927122ad047636a811b009e028c261811d08e611ac6828d5124e221840c6828d1a31047636d811b0376063493886d5014605040a986cd023a3ea20a0ceb50416344a08dc141023602ec0ff86dd1cf107fe0628592823b480c43394410239046e36a81ff04ea046a08ed05b10e6047213ac6cd014e15f2135c6cd1aed07fe36d811b0d5207fa105c84d0dba480c77241ff80ee028c135820b03fe09462d680a7019a0942135c26b10723cd2135c5630356033603084350199082e03b84ca8237029c06280a30416046c36e80a305fe3602105cd510996352a08dc11b1afd06b63f58360826b00e41e0400b8daa002c78c80bb026a03d40d39271001606b436e8e28835b20e40d58ee8819b082c06641358016031429540438dba3d6a005c0f5034e12f404781ad009e27cc93880bb10463df414b80430016393a021c13501ea069c0d69271017603440218e6c84a306ac71941ad817604d40d682510dba38d2128c0d1018a01043198cf4835b03440d680430dba3cf20d6c06101a210d40208358826b03d40d380c5014606b410492710176344c09a8eb4835b02ec05181ad0dba387a0d6c0c5014607fc0d682511d2606ac680425190721b3468a41ff9a2620e474e41ad81ea0314051808f086e47bc401905b0fde220412881ad2586170c68b80b9035503d606281bb01ea352c36a80f503763ecc07a80a303763ac401a8eff01a218cc79a86db04ea4e7c7d841bb8db607fc0dd80f504d65204780939f0d9a3c12135c5a1009e218406280bb09860a3471b8e4d053609ac9cf8e50851b034421a8061276e200440d92c90c6e29fc14682bb1a7507fe1b181bb06be03140ff80bb1c5d07fe068804103fa172c0ff435f86be0d8ea4080c509950d7e0dd80c501a20184261843523de200440d92c90c6e0a3436e800f006a010469c42519d2602e468241bb8dba028c76c41ad9a1e41f474d41a586de23c207ac6d501e9047695b906708124ddc2058251023a06ec44a882081eb13a48ab84e501ea069405d81ad0db61b34739939f1ced06b610481aa834b028c07a81a50176031467b8d2101a2010a0d2c0c51a1903d627281a501ea451a09ac1ab1c3503d6261803900b610d49388175017606b4901851310ce21c442788730fe20d7c98b894d26b6160c04085c50e5e046409a824f01ea213471286cd273e389a07ad20310da4264406886720b2144c2a280d11032188c8e586370ae203d49d787590e164f7a0d6c2090356) (ReplayFast.packedGroup 6 0x1609f81ef008213ec06a8449000a12fc33d808f09c60f942a993510a661e7402680bb033e01d488991050b4a1c7c38e8713090e042c08786610cd250ac08f4005800a04fc0f780410f3a3dd427d80d50926112433d80bb05360f4c007815f06f647bc1668801105a0a3c0fe8f4882bf03640cf804d0902426c0ee84a50ab615649a9807507ba497c19c86ff0c3e0dda007c0051eea057c00284491e9a32946548f9907a2003a0afc0051eea05940c08061099a057a020c0410355129e299911321110dbe25d83290e4a1e142c6413f894e010409f836f01760f4a1b7c0051b263704607823505320dba253c13f0082129a09fc04109ca12f40028de900c213340028435027e3d246b282411d81145e0628de889cb19ec25d80410356023c1f580051fe6010425d84fb035600142728f750f160b0497944e5800a145c14d84e48a2f0594288c29902c5059600281651df513ee02084bc89cf1ffc9b844e582c63bb2251c2c113a1090601b807c82cb01840028d1d02ca3bb2020c0050082397c0028240890b1e143bf926d24f107fe62d817d1d0d046625293eb0d71010605f8119055a08240208493012a00140ff921726b212143fb886b14d635ac11a84a2823300146b28041092600140ff81191fea11bc0028f6f24321fb414b82b1259a1e2c7ba411988de016c25d8005086a19ec34386a90c62101c7ba82b126b2464c92c93550fe61fdc132870d10e61fbc460836108a64e6408c84fb09924a244498897217222dc2ed85f688a330e461b86fe8083010400292690fee1fbc6b2826700b64d848a540418abe01040ff80051aca03942af80d50c621a1c354845089c300cc256d20f27491146237805b007e0a749d29355232649643f987f70a1a1444132826f118221cc3f7845108a60d842648119260604ea251c64b19e51216642921717e50f7606c818b249d0ec60e688cc80fb099c9db879900fa200a0f7c0051fe201060f7804107620f740028eac8763010432581ef83de07fe0028f9483df07bc02084852626297a0f7c0051f2a01042428a5f089202fc8bb40418082124a073c533094501060f784bd0356035427083b1273e07fc0208061099a001421a93b70f32200c6a3826700fb039c03e43b1a73e19ec00284e709ca12b468e85450761139e25f867b000a10ec27284ad1ad214fc1d8c3b10a2612fc44e88691492178c88286a10ede0b042b881871ee9139603084cd000a34c4237920328c6219a270d39f000a3a5c68487d91d59130e2e08df0897b03140d541ef800a07bc05d8e5e83df00140f78d92895b11bc8d4907e894f001405f80c51b25126e0769336892700147f8415f86fa06e40af4489a0664b02242c0051d8107fe0028f4881ab00147f880051fea07fc00280d5035609063258f9481ab03540ff934f000a031412088391e9111ce9db913108e50356224848503fe00147ca82bf24e24d3c03084cd000a03547ba819f0a420a6c8dc8b6a81ab1e749db880110d2480c760400f8556011403084cd086a4edc166851703fa200440186770cf2003c416886910ee0a3c220920326ee0df4288850d01a911ce41592031d2d11ae36c8fa083ff00147fa81ff000a397c00280bf053a48646b2444d8b3e2bd486a8ad28897420c37a855d0dda1842205c0db01b215721eac09301b200ba1bbd3fd0d6d07fe1bb81ff018e0f4a106c3ed041a1e421e9c0051cbd0dde0ff8d9486df00146708def1b8209b484f87ed104a085c6ea427ba4b609ec6b541ff817607fa144cab70c7e2ae213dd25b04d234c2120c2411a8d09ae28380e2848320ac69841ff818606aa0e7c43b0f52073c5c6801d02d506ae0028de882970cd41a082832509050e21f84890a71050601c877b088504ae28991ea824f17540fc40cd857a4222035cd1f02fe3392005c17f1a3d001636a800500160334093805b08e61fcc3fb905b0fde419c174914a801701ac7d4806b019a0f4c002847309861fd444187f310e64c5c9cc86170a5201ac00590cd09de04ac0d586cd1f9504ae25d867b09ce4fe421f40cd800a4904093406b80d6001409380cd0fea129c9ac40cd824e21d43f685832256033410482ef028101ae093800b0256451a002c14b06de451c035800504d501ae00593a1000a033436d86dd1b1633f46029232801701ac053800500164d0a035c1431f46050c093806b04f61b540a18fa3024e07fc23984c323621fd444184ef00b61fdc3f7914b04c61fcc43993990c2e31640a185c51f92001406684e90892465c7e241ff8286052e0028d488287050c09380cd04121b6c27041438286049c002846b09860f546b741438daa049c00280cd0412052c0a18d6e829713a48ab81270db611ac21a84c30d4e1fcc23287f511064b0c2b08845007e21cc22687f710d6033410480850925050e62c8377028101ae36a8005024e03341448175095a126c0358fb31a96165c15e80331dba4bfa035c1752742001409380cd098605fc03584730066050c2058fbb048207fa0a1c473024e033426182bd25fe1fbc44290f909dd01ae0288cf117e2346404881bf243e036462a84a5128e050c0a5844b00d5126e24d86dd1f6d126e0938185093512b614484ad097a132c3188127019a0824270c29d0281132e36d86dd205512f60028526895b049c23584c307ab0a749aa8565227d))) (q (q (ReplayFast.packedGroup 6 0x26626f862122ea119c3b29460808700f49d084df0cf64d4404784bf24de15642ad83dd008602642f19113050208d4129871b0e461c843519181052e072c92d820f08fa09b4146c8391c9109b62468b450ad22cea129c235007a023c25f926f09be19ec9a893a101322fd42ef84bf011e49bc2ab84df0cf6156410cc377040f0d2c29a8ef6813300f49d0804309be19ec9a8808f097e49bc2ab910525d60a5c11a820717ea1c741b493fb01321b6c107cf691f62061c7594099839617b426584790132061c901884d1c7d026670c82571dbd010e26f867b26a200f404784bf24de15642ad85570a7a4e841ee820f0d42275c2f191130e361dbc5fa85df0d6e0b2ca3380990086072c8ec82ab1c79083e26f867b26a200f404784bf24de15642ab93a107ba0a5c11a82530bc6083c8c8826d0c4a2fd439187212302072c050925b0432131449186db006e3934759805500f909b626f837706960bdc77b4253846a00f426f867b26a2023c25f926f0aae4e841ee9105040e2fd438e836927f60a0405086db0996113c36d82670dba2acc2898ee2840f137c31285e1040e0dda11ac0bb0079086636d8fb88397496ca0e40998cf64d449d0855917ea444c2ef86b705960264263805501622004401889d0fde42547dc83311f6102667248e4d1c9611f44438330808700dc23c844310da42643b783bb0662142c28983691dbe0f0470b403d808600f47a44057855a07f43ed403d807a010c243403d808637a41ee80cb0396015c26f862122ea46bc165804307ba01bc9dd821908ce11a41518d6504ce428401e8d6501321fec3fb883510521fbc435914b01060024098821505ea109411a8ec1034207e42d185d4846b03bc99b8f948397015c1ee81cb0196086631084df012201bc11a84371bb1072e1ee81cb0195083e26f867b26a218142ff869903a72fd493741cb80860f746b2826709be015c3109175235e40cc16193bb08d2010c7ba82b7007a0b2c1ee948b0ff61fcc3fb8835105241643f78d65229600240039053042a178c184830b0d3e101488a945f169a05d4760818b1e160f4417a839b23c90476037922880af010c02b846a823701540ce405989ce4d2a02bc04307ba015c6708def08f620aa02bc05707ba010c6b585ed18920f641884057808623a47fa4043a742010c02c8057090903ae00283dd1ab1015e07580570b1903ae02193a107ba046c07583dd187d03ae02b83dd0a8e010c25d867b055a23542f1840701d5015e02193a107ba015c08dc2350195015e146804300ae4e8402cc23507ba032a02bc059000a12f435480570dba3faa02cc3dd00b2032a078c4372029016615684df0122010c9d0867b1376016423493ab006e454c3fd88292642488a02cc2a3097619ec08d85e304ce0162075c4bb12090166916922e80870474021405784da11f401e8a670bda48ac4378871257649d4004805700b220a43f187f1056e1b5c10c838b06ae03ac078813b0c9a203c40888bf106e187436f830e823b047436e9012823b0f7406584fb0396047436d853f0b7e074c1ee8d72823b072c29f85bf09f604740e9c4c500de137c31093bb22ea119c23487970a52166c277411d89f604740e585bf07ba164c2df84c5222206d424b8469239a14a42ce88a70fea49a20e5c11d09f60f7436d81d31ae2072c1658253007a35cc9dd846924d20ab43fd913d105e12448e741d38db613ec4dd811d09be4e842cb85c5041e074c0e582cb204218849dd82a508d24a746638fad06a2099c93482ad03fa297c46a93550be6179c91787fb1db2143402b8059105e217c14790711e39083e2e2803d0b2a0b2c10793bb196a32dc7d2846904ce49a415681fd14be23549aa85f30bce23e43fd87fd09d615842868835105220bc1c182f5042a0a3c33c835b07361b94199420f807a335492d8cd324d20ab40fe87fb09da20d4414882f11f248bc17a8215051e0d6c1074595a22246bc0da81bf24b63c8c27685948b2f13ec08e83dd0b2e072c16585a10b270b2c61f85928b2f13ec08e86db0b2e0b2c80a85a1a77611a42c9459787ba44448d781e303ae06fc140925b1e4605fc55a459582fe15148a64593807a07f41519153227a1fec24891d48b1b0f74671458b8fe6416c98f425784ae4d3224bc5bf098a41ba022c04508ee414424b4583963a0bc4592429985320a6c79543dd818a0f722a4cf751c8a15247d08f971df60b340b2457d9ffa40144a8900288d711ac7cd452b9cc6400c78781b911a50f7629583dd260a3fd436c8ffa8a733c9c29c817d1f0115960e380708ac705fc9c893148abf3bdc1a7452b80ee001429545399e4e23b4816452b8db61392293c6dd204113ee00286dd1fc10f7624383dd0c6201dc00284e58dba486a1eec00507ba3cfc6f08fd31f0a313492e43dd800a0f7425e8f41000a3f6c23b925c897b1b6c7c644938dae3d1a243c0051f99121636d8f5487bb1b6c6f243d3898a131c72c43d1a2823c3214ac2cd04eb0df40b241ef8b8214fc4b341ab9106227413a41658536060496e914110a5057e01f80f2827f04a41a7411f857a423a051c69b07da437a033c67b0322154403380a324f1035634f92eb259501d61be82951039019e25d81910aa2121434e4041809605244cf818b119207040334005800a0104938939f034e0352007c1811b65) (ReplayFast.packedGroup 6 0xf7401e803704f60a0433d89c1011e10dc25f926f1eea011468e8d69046a33cc0dc835322fe2c5c1668b2b223e107c0a88ef6808b010c1ee803d006e19ec4e0808f086e12fc937823506a6011413d8f551e6238b47a6803908f60136166807c808b3dd413d8281091a0be412e88391c4100de01e8037011e12fc9378045013201bc0e54045811e12fc937855705e900de1ee80431aca010c01e80370f3a01147a58f551d2e08d47168055009901160218235008a0f7402182f8808b20e40338e44806f010c01b8f4b1eea0f7413d8281007a023c25f926f008a3bb40c080a0816311ec31140a19dda3dd41a9829b06fa0282026c12b1e6101160218037007a023c25f926f0aae3d3411a8e2d09a201547aa8f4b008a3cc423d8472806f010c11a80371eea1524026847b1ffa398c78782952009013641c8066806f010c11a803d011e12fc9378557009a3dd40c683dd04f60a04022803680fb0154268934b0ffe02c201bc037017603c47cb8e451d5a01542688187124601f2078c037086611ec7318ec700aa134403e40bb817620e472240bb806e019c9a587ed104a21a405d8ffd0536085a05dc03724060f047634045808a00f2041cc491f41019e4158e62809b00dc7308f990782400a021c03d011e001433d93a1008610dc026808305fa128c05d8f451c563cac0338eeb0532058a033c0bb000a013401e804301060f7469793a105fa38ac636867b09463cbc23c8039109a110c2f18067220902ee1ee804d000a3564002804d008600f4041936327420bf441c82148107121401e80430cf6128c02683dd000a020c36d8d5e8107001401e8043009a023c21b823501061b6c7b98fe91e12144472d4083800a013401e808f008610dc11a83d307ba1b6c0cd8551006e0a047b98e5b00aa099c09b8ebd06de0c2c4c2807c809b00f40478043086e12fc93782d9090a00f4021867b094600f4047867b008627041ee804d017610dc147404d807a010c33d84a30db619ec01e8043046a023c4e0804d08f203c47358f170a223da2026c03d00860f74140867b1382023c25f926f06a612341338b350dba50b2021d3a1007a12fc1ee80050086020c3ce82c1009a3d0c6978e95006a124c7aa908903fa178c7a284751e5d013601e808305824e8425f808f24de01340fe82d882231e1c3524083808600f425f83dd000a020c7a18d2f1e5602ec71581111e8a10ec77582cd06fa05947a3411180aa131ca3285bf27023cba075c76b0721020e9d0803d097e03ac21d804d0106072a075c03d05ea0132041c08f097e49bc03781cf013101360218484808b12fc047926f0cf603642ac855b033e013426f82a3090207744d182de80874e8401e84bf07ba0014021879d0582011421d81fd010603ac6ad8d071ac6346c2e284dd12aa3512075c083007a4e8402182c1008a07f41ee80050cf6137401b80eb1fca3e241e0811081d70b043ce84bf017603aa041c3dd007a4e8402182c1008a07f429d93a10086011401e82c1010607f625f867b011e138c1f2855326a2129a041c083201a11f411a828d006e0f047334083807a12fc33d804305821e741ee8083187e03ae36d844f01d6480c426835e81d700dc8f98e1881070f7401e8043008a12fc33d808f09c60f942a9853305824e844dd90b30c4a1bfc3c386a2808b00f402182c10f3a12fc1ee8005010625640228d5b1aba341c29f908925e635142f1876f0ad901161ee803d010612fc047926f05b20d8c1ee803d0106023c25f926f05b20112041c03d00860b0425f8005006e020c0758fe31fce13142e190891f12178c4d941118176395a075c083007a010c16084bf000a42242f180bb0222123c36e8f92810700f404784bf24de0b64265803d0086023c25f926f05b20b0433d80bb08e200dc8f986a10bc6123c36e8e7a8087010c075803d2742020c25f867b011e138c1f28553006e08d4021800504224d44253820d042a131c02a826703f9085636e8e5c841b38e41068f62842308d402183dd000a084426e88391c86396c2f6826705565072108c6db1ee5020e11a804307ba00147b882110106395c7c4820d88f220e20d5c1ab11e1020e00283d3006e00f425f867b0106015408885bf04ce095c23c81fd05564224106860506523aac0c3830b271607b45aa41fd852e07f4166883282233e2c23c82b6810700dc7218e5908f2123c13382ab11e2178c4418885220a227441288690fde1dbc901939b010607f41988e110a1604c40888214856f20e472c421189ba20e4721882b1cb5028655680a11651010e11a803d0422010c1ee84bf0876072c29d428f851e0aac36d82b68397023c25f926f09be19ec0e54211807a084417ac08f097e49bc16cc4df0cf618849fc421180860f7410880458dba011215bccf91b06058c69240459aaa362c0228d86854740cc14983908423352c6be847704210a3e36d8d40839f023c25f926f0ab2156c4dd84df235e188488982d925d645d41c880a1039d09b60e687a30b6909761be8b34841b01340cf84a88087010c11a820d007a023c25f926f09be0f7433d835303960972039c07306ed09761408c3f091a496ca218b43166a1b6c265942d0b8a1edc59e8439168d094e36d9020841f12348aa420d846a010c01e808f097e49bc26f867b041a441422581cba35e188404c825d06ed)) (q (ReplayFast.packedGroup 6 0x137c33d9351016e02fc0c586eb029201a40ba8ccf011a090c9bd84690052080c2858145020e0b6c1bb92c108aa06ec1bc840505e90bf65a783db16bd0bd617a82fd06160e6c5c182e916710c2e5ca8b3105ce2dfa17ecb3717010bd617a83a707422e4c3218b2e85eb0bd41d98ba30c862cca17acb87165a0b9c5be425784ae4a9c5d5425784ae0ecc1d38ba084af2e2c1d08b90820f1b6c7ba40b789be19ec08380b6839f3dd417a8f8281f70e3415140b7806e03dc02084df0cf64d4407280b7063e0c5407c810301fe4a0405290d501f506ae34e869f0942006207dc4df0cf64d4401b8205019607b404891f502ca006494e852f0d3e044c29886ff091a1d6c59f8f1f17b22f145de81cf16822a6a05bc03701ee137c33d935100a2085412b80fb14f602dc9bd40fb8cf600dc26f805101ee01040c59351042a062417e80fb0355095e19c8203014a090a0d5c50b006e137c33d9351019607ac0f6809100de47d401782cb21661acc12b821f0d4240f40d54257a1661acc165806f06f24a7412b848d0e3a2cfc05d82ef85b23e020d5c69f0ede06ac7ba82f7053615fa0d5c2ef007a3de47c081ab0afe0a746e642fd806e0144020818b01ee137c33d9351042a04349bd801d0cf6137c052836d019607b48fa82cb05f20bf4184cf75176a0bda17ec2ef279d0be635990b285ef3c447d0815f1be10bbe36d86dd05b33c9c6c58fc51c1600e407940f7868203da160c25f05b61ae213ad3cf1ee906260eb804081fb37bc2be8f9a81ef0cd41419374816f29ec9bf820c8083137c33d9351006e081400280b706020c7c02082ab18ca062403b82d901b2036c07e80f70dfe1e8435c82cb082607e4177808b058209d47ba854923322bc213ac6db05ee3c047b48fb104ea3f1217bcaf11ef610a490d42f586621b7444d8e0b0a7239f2177c02309be25fc25a84550baa126407342d9806e02dc26f867b031201a40208315063e01441458149011a042428f84ff05720b7c155812685170884115802f09421a820c4c0410cf604a626f8107855631940654041806e02dc18a831f0602137c33d9351040a010406b80db069e1bfc77b825f0f3e276a020c0b7060200dc02884df0cf64d4418a8107025205245e584692502010486a831f0212142c1458ef7037646ac0e381890583003c36d81c59d06369c7bd4189836205160a28def134e3e6a0a2d015109e4032007c00f1ee904a618a830125020c7c0288221190608ac0a28c9d0d42128406b812904ad048e56082ef1569042e1a7848d0591041e05b8301006e0c54065806589be19ec9a8803700ca035c1a7929d0c4e1ada032c09100a210340e28064814b0f3c0528282816f00dc0288189016e0b6402884df11420b0205bc03709be19ec9a880b7020e06247ba8051040a1a1c9d88215253236dc9a3810b001e007401480db041a1bac122916302461a6c38e83ed0dfd041e26f867b26a200dc0288ccf0486085487b40b7820e09cc13b8bdd0dce01a402880b6820f014466782430052080c0838c8125050b0611f937f04860a5c8f1848d0a16083459f8def1f362f649aa418989be19ec01b805103120aac16082d982924d1c014824301160b6216fd103082e4b0216cc149021636dc94c806909be19ec4bf868722aa4a6c85481cb087a0a8c3d186b9082602ec0c0cf810302048a160c337068a0a0c9bf86668573137c15587a303350aae211841f0d71062601b93a109be19ec9a88051042a4a649a3810b0dd6007401480d701b6090c641820d22c606240659111091a118c8aa86b3187e072c15580bb056f06047c042ab83fa2b8c56a92f715fd062626f820d0311029682580a483131a1c9d084df0cf64d4401b8205019607840f180b525820a6409793cf0dba06060c481811c0506260c4817d1e410a6638e90c4825f2c1c7c081238b3e2b745698adf0d622b4205bc0d70246051405b812e84cf3e5c1338f990eea17045bb42959be2400476689711f410a3e1478deb030e368a147c18903063b0a007d247001e37aa146c1751eea07ac0f6809905020a247cb8f990b823e82144d2750512359c23d8ffc851325c4201421595da0852140cdeb098637b213dcbf502d9099e1538dd484bb05540b24257851604ba106d29b02c900f6106803d08ee34ea11ac695015e43bc1f680250479085e1d48ac5274e2af210ac2c922d1084624681fc83df36a47028e0103de376a106c03d1a8107f657787d115f9073e0f581ed1769072e38e828a830306046dd41b1851219243218b108337137c35a84550b750196028840d069e4a04091846100ca12320b2c48d08c105468ed8dad030e380a022c04516c20c9c5ca83a3174904de145915481e303c493a8fbf1f6e3ae426282b8825711f423b8d5481e3381c6ef8e0319d200e482f40bba7e22eec19087c3177102867d68ed91bfa25c48094099813202845cf83af176501f603e85c30b7e3edc93a8e0280fb01f46ff92751f5d02861de83b7172102665aa8b7707662d9203ec5c51dc2381c4b88fbe80cf0efc34f4045884a504c5b04043a0d24a048aa403d88f211f47b440378086121c01e808f0cf6137c01b80450c4245d44bf83f6808b00f401b808f097e49bc2a7867b138201143ce82c103621e2c45d8067072e019c19b841121860ff2033c3fb07f20d9486140458086) (q (ReplayFast.packedGroup 6 0x42c4037886501fa2ba40b580b1014a0d9c5a68f81007a084207ec8a110ca42c44ca81bf0aae049a04dc33301fa07bc04d87f9213215bc265403d807a3dd20b5c0910d36072c1164117804e0dfc0208037004e0b8c025806715d201a404684690362041678b8ed3201a3dec3118fa680cf137c049810501462fac03341058126137c33d823f04b21a6c93c840d07da0a8c0b582ab022e041435c42e389be19ec9a88027008200dc10280cb05d2219414f8ae905c61a6c11f91a721fa06c42468bd9061d0b8e0658091004e137c1f68d7b09be19ec0208037040a4d441748865053e2ba40d8848d0122137c1f6867b15322ba403791550a06157488b85ab17b20b2c1778b010f6e2bf214fc1bf132a05ac2ac875f060e105412c418985c606247b38a9116aa2c7414f8b70831302640c48b1b16c6103c5b442e396ae2a4c5b9829f163d06261d98b591632103c5a9416982d22a6209ec13d15920b84557413d85c62b343e38ace81bb0ca45898b89075a2e6a013c02700d200dc025804109be19ec34e869f094212748a280bf027a06cc0f581d703da09e406e91a70456023414983451e3e16cc22a863903110a4e234829281bb06cc06e84df00d203fc12c808b190645541a8c8cd13b50d2e3e787d5176d09e626f840d02e640cc15186b9071a0b6a09ec0370d3e0a5c33d869d093a009c034804b0082137c09e91a7035608ac046846904f22ba48c381b108ce0ccc58381f701761acc1354279a34e0d1c0f0827902dd0d1e234834703f205bc2ea903303350d1e0f181c31e3e0d14149d0131bfa3b6452f8fac827b009c05f80370d3e012c034867b0d3a451424e84a1008203ec149867b09be00dc34f80270d3a128424e804b00d2451405f80fb03a201045748297011a0964234840d06ee115418b81f703c216cc78f813c862f0c8c13a40fb89be01a407f804b0cf64efc17c825919060aac07d816e85f3137c0b68171081a447c24442e989be0aac6324293845a022c8c39154827b2c3456c8ae5074e04f2135c26b05d60ba4557426b95520bcc56441d1a0660a4c375413d9eea3de426284ef11061fd404d813d1b91072e135843e81c32b1455e8ac30d622afa013c037019626ec03780910082081426f867b0d3a1a7c24e8297004e0c048d380190456074417c81b303d647d406e816701c24a7418b86ff0eda080c35993930c7211a419981cb068b0d145ea87d11765072e7b381cb01f90be68d38115160e2ba40df899504f207e20e8c06f09be07b40fb81e32766045405d90330d6605bc8c38466822b3e040a881b11f8a362c80284790665009e34f8297019601bc02084df004e07ac0eb81ed23ea045489681d105f22ed21a2c7cb0f921f0c5d841d183663e0485986b303a20cc419986db0689045626f806f171a19ec34e849d008206cc0ba803704b205cc96d90330dd21ad40e8874702290d161ae8fa12002245476643339dc63f147058915205505160a28b9a866304ac7d0925501f904ae0958fc508f2362a0a2cb9d16422e642078b96822b02ec0b28455167e3c7c5ec81451dc62a6c0778b98804f19ec34e849d006e032c0208027022a0784858911104b20b2c881816d06e22ba40d88b0705dd045606584df0cf61a1c0fc80b5037e1adc574838f0c4e04bc39c8a7b022a0abc2cf844d0f962b7a157c6dd1ee904567c0859f089a0bcc55540278cf61a7424e869f006e032c03780910082137c34381f703c64ecc5c68331045a44b401386eb230e060423386b30175009e33d869d093a00dc104899501c240cc15180bb0dd23e042928151004e0454157870b15120f1457a402795be2c1458a8027151d0abe1d98115950e2b6c54f8ad715ba1c2408a82ae866309640b68ae90dd61234190859f15ce0ca4555864317b10ca657f8ae3074e2b52058d3a111fa32ac5f98c57186e3dd40588ca28647167c5688adf07422b4a190cf75007a0c3e55882f315dd0c2e06581dd18c90a2e1458f7a86133c7c12b42f78b86171414e8dfe85eb0a6c7c042d3807e2592145c4771ec9080e2aa90da8397170c2e286db2051040e03885d481ff1cdc4a540b789be26ec16940498db61b6417b4041806e02dc26f867b26a2012419f806905562e344bf833700820144102814905be062c0f680ff063e03e4081828b011a435422a826d0006006497592370dfe1e8435c8f1f0596080c78b8e6b202a06e42c140ff808202dc034867b09be012415581ed068e03fc045915505ea13f429a81cb0f4640f434e42f5816e01a407f808b22aa010433d84df009207b40c5833705be052401b8051021a276c3d186b905961d3c0e782038db60c220e7c5271fe906267fa90210b8a4032083c10704ea095c27680fc820f041c12b80fd09961b742df902c820f3dd47bc8f81039e170c95240ff808202dc034867b09be01240f6833705be052401b897f02ea0144046937b08d2115428590a904da0a8c0a281071e3e0c8c12b4049816e01a401b80410cf601440248301062a03e407f828b011a02fc0eb818900d2137c9a8837708aa06ea0c4c003081901260c4803709be19ec9a880b7029201040f582f506d6080c64186e70091080e0288ccf04864dec101926b069d0bd601b805109be02dc05f814900d20bd4139808b05b6455496089db021a42a43d442f5808207ac0c4803700a2) (ReplayFast.packedGroup 6 0x9c30585e3040a001433d804103ce1854043808903e6077416480dd0132005411a814704f6275c46681d101e10376025860b040a137c33d86870d321a5c0518ae903a204ba020c00f017e011403480370096009c30582050cf6428c02081b303ae07b404980a315ee127434c80db01160f9c8aa83510091036e049801504f1010601b84df00d203fc2f180050cf6036c04c80d701ba09dc04583e7278e455402485050082276c8c393b50aae0e340b740dd806e012c26f867b002a08d44eb82f915d2074418b40db806e012c305820509be19ec34386990d2e028c57481d106460abc0c040d781262ba449382f1126902669d0804711fa328c60491268093137c03480ff009602348aa8223025a320a022c045006e012426f8315024d0126022800f006e009c30581f103d6012c2784045808a003c01b802700d2012c114804901f20262024c027006e003c03480450cf6137c025822907aa0744024869521de0fb4854802322c10266001802e80930c5411b830109be03fc33d92f313ae12841ff80db01ae4ed4101876d13b61e842af4045813203740728037004e137c104867b031607b40228695046a43bc4ec876107da1d6c85f86b91f020bd417e82cb009250b2022c4df004e19ec0e880451eea3e048518aa50689026606e84df001e01a407f80370096009c33d82270d321a5c1ea81d103ae07b407882032752182c10284df0cf6039c2588099276903c6184827481bb009c00780370096182c0a484f08147137c03480ff01262bdc05140d5802a0196028810f091a4d1c1648373047a007c09b400f801e07ac03240998a5a16ca03ec0f1052901ae14a812b01e1019e81982c080cb0194007817509be19ec9a88037004e182c2f18205019607b4048806f23ea019c07d81b317ea120c03591a707fe059c22d82030eda1acc9c9846904ea01f414a834504ce0a24140407d80fa0d14078406b804e032c04884df006e081433d935100ce03ec305800f03662fd424180a300de47d40f381ed03ae01942f1820904ea02640359033054640f437b828d04fa062417b82f480d702645fa917b08022d8400a929d064e0dd41a582f480cf032c0378091001e009c01b806701f20ffa033c67b09be00dc065800f031607440328051029601bc04881e7004e019c022827480cf00dc02884df0cf64d4430582050d2a120c25583ed081609740864065801e07ac0078037040a009c30584df0cf64d442f1829701361a6405181b3047208dc113822f0196079c048806f23ea0ba421f8143005e0b5c20580d70de2510c1bc4015802a319a021c8a106da0292007c00f006e009c065809100de019407d804300ce01ac1ff406780ca00dc013800f019603ec0218ae90cf6137c0e8806f01224d44033869509060fb49da848d0a061182033c21704e9010e04884df0cf64d44305820517ea06fc4ca8483277e05b48198043002a00a406a91a70462439c05d806705ea2a9c1798abe81ab08f41ba836d0176019c17a858f1f01019633d80cb05d200dc26f9351004e182c02893b100ca085418a84f0801f19ec26f8037040a009c30593510d32178c14b809b014608e411380cb012201bc017800f00d7461c107400f819619ec26f80270d3210fc01b8227012208e4037802f0a0e081430593510bc60a5c04d80a3028615743b286b9016a0b2c35a825f05d2074434b8237045e019410a81df0a1608341bc81f704ea003c06e845500d62c1c02481c480d707dc15b8e8b0fbe0b4c703400f86622c1c00781c508fa11dc0358cdc8147024c0e9409ba74223f46078bf3195611ec92c406782a23e02021c2a30ece0e3412f86f080830aac142403d8592010a013c041004e079c01b803d0136012c043806715d2429c0d881ce813700f426f867b26a2010401381e7006e0814065830b03e20774432911105960b5c1b9829f214a2ba40d8848d06422f640fe82d8807b137c33d93510082009c0f380370d3a1a7c250849d052e026c0258069010e022457b82c922aa07cc0f881dd029e02fc0a390a5119a2cfc81a89db007a1bdc0d587950546041a04dc69f052e010401381e7019607cc0ee911105ae0dcc852848d022a2cfc583803d81fa366a013c041007a06cc04981d7004e00dc33d8117009601a405f809b02d209dc9759325048a00a413c409b80d200dc02580410366024c26f808d01364c94051833717d6035204dc04108d200dc0d9809302ea1dbc33d823f04b20a5c34d8279087614f478f829327b21b6404d411789be19ec9a88041007a075c0d98175004e00dc065811d00de0ba416b8865022e0f3c1d5816901aa00548604169812619ec34d81690459045e01b804101f6137c33d93510126081408b871f01462fac8bd4117806e010407d84df0cf64d443b78205047e096414b869b22f605cc21d87130a7a4fe40b28455167e2f6478f809b1ef503ee9d088fd181e2fcc61b8ca3267a32aa01ec117004e137c01b803d04ee022c05f80fb024f0b7c21840fb808203ec13a828f0db603f61098da9030e380207dc0370096010413b932509be4f1c03490c90cf603f435092eb17be128407d874d169a3dd47c0828b03f903f601b91552192010407e874d230e08b487f80a9285a24c207ec037043e1a6c8aa8093087610f201ec027022e432402084df006e19ec06588a1079e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c1a284bf0942178c03484df008a0f9c4ed804f81161182022c04f02920112027c4c1008b094c14a401d8d2a00dc00782bd06260ff40f68037002a003c15e869506260fd413b84bf0bc60e64104868715063c7c851834506f205340448295003a00f681084771f59007602280790ea62f1a00ac037001e0af433d801d0d42013c26f8037040a003c15e801d097e02d400a803d00d619ec9a8869f0f0e43b2035c2bd0a5a3bdc141853700d5013e00e8037001e0af41899309067a12fc05a8015040a137c34f87870f021bfc2968164803b005401b800f003a02dc052401d806e00f400a800f09be19ec25f8695016a4d4400e85d70182013c05d40c1885e003a00ec4df0cf64d4401b800f097e02d434a849d007a005400e804f015e02ee9408164815f0aac3d185ba809f137c33d9351006e168c296804f0d724ed420c8202803b003c34a8037057a0c4c1fe83f5093a1284305803d002a081426f867b031e07a40ed81a1214612341bc8521015e16ec8aa90bd003a1422057c4df0b46461c35a845d07cd00f601b800f057a19ec01e80af0d4102de9dc8036815f003c01b93b9006e003c01e8015014b02d401b84df0cf64d440a180ca80cb154c26d404f8a62042a021d0d5215608fa01ec037001e00f425f80b5002a454424e82bd040a137c34f87870f021bfc2968ef70b6609b40e3834f06264c240b24041862608a411d813e807b00dc00784bf016a00548a8849d09be007c3d1879f276a14b477b85b3038e0d3c217800f006e005425f80b5003e1e8c8a8879f276a14b477b84df093a16cc0e3834f06264c9c34a82bd2515009e3e4834a803f127426f867b04be40f435c91e7223d005601b800f2772009c01b800f057a005426f867b016a007c352878107c62e9c01e823e803f00dc00780b5004e0af400a820509be19ec30580a50f0202bc1f18ba726a2010c11e86b50dfe007c012815702c900f61b68040804f175400a8037001e0af433d86a1006e003c15e8015016e00f42f1860b0176013c3c080af0aba141c430802706320684032404f801e00dc9dc8037001e0af400a80b7007a02ec2f180cb004e0c641fa876b009e0e5a05dc0150cf62a64047c43f011e032a05bc037001e0af4102867b0126066493780b70ab2156c05a8bf5276a044205ac2bd060a0cd41a080fb050625ca01ec037001e0af400a867b0d4200dc00782bd002a137c33d80a50f0202bc0a59351007a4ed49378503289600dc0578861019502c697882c0814b005401b800f00fb0af4979403d852242fa013c07d0079005601b800f057a137c33d80150f021a5401383e3174e08fc12f836d0505009e00a84bf0cf6009c09492f0804f1754013406b893a2fac2bc8508804f003c00a84df0cf600dc25f802701f61a5424e82bd00d6443c020823f07de47dc78f8099976a014c091406b802a1a5401b800f057a0c4c98484df0cf6097c08f83732192081425f80270d6a1ae41cc80cb016a07e40ba8f1f176a01ac03e808320760592041cb99178a1cac5b6407d8256020a033c9471201014e49c8dbb18b63a42027c41b18c9010645083cf0506412c12a86ba802b009c24e84a1006e003c15e84df0cf64d4434f801506020c4c114823b00820f341f085d7250200bc0b2918703c205ba020c67b001e00dc15e849d097e009c34f85e3002a0c4c0208a8321aa0fe40ba85d50bc6109c03e8f1f0689010626f935104be1ae418090d50176013c0ba893907f20a5420c834f277e030454b8d2b091e3c9201ec07d018224e454b8dbb12e23a4200ac037001e0af434f85e309be19ec01384bf01f6005402188a1014a0ff41fa837502ea2a0c0274015806e003c15e8015097e009c07d869f0c1619ec1cc8041085a10bc3a4803d150621e201ec4df26a2097c1a7803d03ca07d4081403d884e123401e85211e3e051459e8bc916da2f145e387b128f901060078037097e009c020404f817601aa020c2bd07fa07b415e83fd02ea1a7c2f18040808b2eb45e38b99281e0e72020cf1f21460d140354027801e0684013800f006e0c6415e87870d2a36bc0148064804f137c33d800f006e0c6415e81250d3e0ff4305804301a9003e00780c5006e19ec00782bf097e023c9379271031a009c0cf80b70162178c26f86a307da4ed4283804107fe014c21381050db635947ca82710281010601b867b001e0afc25f808f24de49c40c684df009e067c01380b1016e1a8c1f693b50a06178c0b2801f00a608f41318427020a1b6c6b281411f29009e00784bf273a00da007c041006e009c3059433008a00dc013800f0c160104873867b09be175c0f880bf03c2026457481f703d601a402588e30862458c19a808d08d2033c06b823500ce085c5838f8081af19ec26f85d70c16081434c82db01ce046493740cf819e0412050c4df00d203fc0258af7005e0cbc93740998096182c102867b0126028c57b849d0d32012404580da808301140078027008200dc034804b0c16469c26f80ff0bc6081433d8099036607b404980a307fe1a5422d816704063c7c1a280a0813302fc01b823100d2012c909808d0c160c9419b833b046e10ac8d383010d0e035c1ff809915d2038c37b87912312038416d813d05e9026626f806901fe00dc025860b040a19ec0518bf50d2a0d1a020c04509be003c03480ff006e) (ReplayFast.packedGroup 6 0x1e1401b82050dfe14b42a5843700464a342bd80af0b663bdc1488147038e508c1a781e100060de200fcc99001e12ec01b8015086e0094011801d0aea081433d906118fe1bac101854b0b9e16148a18c7f09be01a407f804b03ce075c2b291a11906013c0aa8242802b00dc00e804b001e15d400a8343067e0d049d0806315ee329c62b8c231612075416d807a802b137c00e806901fe00dc00784bb040a19ec00a801f0f0a1dfc910919b0dfe0094034804b097607ac0f881f70b0e45cc27e90fd08c2022c12186970479007e00780150976007c0f5862c803f19ec00784bb006e153c26f801d00d203fc015401589be007403480ff001e01243c28037040a1dfc37f8015008a15d43a684b1004a008c048804b00ee12ec002867b052209d402986a1052e007c2c0857b03e6042428480650456022c054805f21fe10a44f483a513f90196034804b09be090c046932508aa0ce41bb401f812242fc00f405f89ca4012029c00f006e0074025829104ea15d43a687850962008c048806909be19ec34b80530b0215ec0f98b4d02121424118842b011a11541bb4053812242fc17a801e8093003c25d867b00921a72027c58509e606da024c0370c16011400a800f0aea137c33d8747009208dc0e88a231f02017ca1686db22f9012600784bb25e5011601b801d09be01a407f800f097619ec10292211532010e2a7802b8a9a4ed434e40299b6a05e46d2401f9ce23c740b1901a803b00dc00e8043057e003c25d867b057615d400f833506824e8460780f70dde0a0c34e8f75195607fc0148577036100a601b82bf097600a200fc01d0086003c33d801f097600ac3c2869c805700dc15f800f097608140154043801e19ec928401f8692007a015d19b005310fc065401d806e182c00784bb040a00741a4833f233600a200ec015006e182c2f1800f040a007c015801d233500ae00784bb0053023c8e4401f89be19ec1a689bb05b6374200ec09f1812026a00ac037001e19ec15e89d0801f00dc00a804b001e0af400e8bdf09be01a407f82050172007c29080430092011401484df0f46073401586ff0a5a4a5a015c67b0f020e24101402980960af45ef85fb09be01a407f8147069e071c298807108c2022c5f5401f806e003c00a801d00960af45ef84df00d203fc102801f005610b4641804f048a014c014818f037a4efc13d878710a9013e034804b0442000c096804e80a700ac00f8037002a012c26f806901fe007400782bd017217ec5ef842d1e3e17546418113018a0824290814703d6171c5468b03065a2b62015c5d50055011618d803d8f0e1c9a015c037040a003c00a84df00d203fc00e801f007a02e478f802a807b012c15e8bdf0126063c01e831b04422fd41638387038205ba01ec18f00960af45ef824507fa0fcc0148787070e09ec0de8c828057007c01b80150096137c03480bf001e0af4062801d0082014c0158221008a00bc8c3803d08c1011625983ef128500f6234901b20263c747fd81a51ce100ae01b8015003a003c15e80410056007c1cc808b008a00f47fd404581062f0a015d0ab003f00dc00a80bf001e0af4062801d0bf608fc29b8beb0baa3c7c00f842d21fa0f341f082db10aa05c42e38ab515820b84565401f806e007400782bd0cf61a8401b801d001e0af45f5811f002a012c5ef85fb09be01a407f849d003e063c033401f893a00dc00a801d001e14dc02585211e3e175415e823f21aa0c6c5f584df00d203fc05f80c517be081433d802b003e1e041f786ff12fe0264284845508422cfc13580530dba05ec14e852a805700dc00a801d001e137c05f82bd0bf619ec16d801f25e21ae200fc037001e0af434f801d806e0054305801d001e007c3a4802b008a10b40358c9909be01a407f867b03e201946418a99038e008c038406b857a137c03480ff009619ec94281f100ca130454c852103ee0784011928d0d1e16da022c037057a0314102860b0096028c2f184df00d203fc002804500d601e418186fd0df24e8402388fd19464b5c4b8845080f309cc26f806901fe02fc33d80651532008c03e8781276a14b405781bb0b520b02035c2bd0cf64a140328a990046009411e89730a424a349da878104061e7c1eb8a2700a6248449382ed1269011601b804b09be01a407f82050c16028c15e80c5008a088c11885e30cf61a8c3c080a1004612c485f83b1072e4b5c1f98295010e022c0eb93a100e20722022c2bd0cf64a1403282ff153100ae007801d002a00ac01b84df017e10b415e867b01621a8a015c5d5006e003c15e801d002a3c7c33d86a30f0200ac11180a1136e0bc450c402b801e00dc15e80150c16007c3a480c50bc600ac5da8a8325ae01aa015c0c50089007e8518048803b00dc00a80690096003c250849d0d2a451400e801f0c160af4102867b214601240fb8079046200aa03cc4df00d203fc02581ed03e6078c1fe83f9011a066c1ff90bd0572168c06f855e809309dc189842f029e0de200fc015003a00dc00f800e80831b6436e8ff4803f012c0349145093a128426f80ff0762007c851879f276a14b477b85b3028e01040e38c83069e10bc1bc401d806e003c00a867b09be00742eb804b00d2451425f84a10bc607c403c808b009101e6260804500d71b6436e8702803b175401b860b003a003c00a87490d2a)) (q (ReplayFast.packedGroup 6 0x3b5408f8119017a03ec0638df9202e415c80e8f1908f6297c80784b70ba64ba42858232824309c411982010a164ba462d411f817a3b5408c84d9017a10cc07d8077018e047c65d9017197a0484807931912e2297c29f87f30bc611a49af92250c42056c332866b27a9048626c80bb08fe192c7ee411f817a37e208cc0b7017b03ec05e8119023e1b4c810411f88f617a208cc0bd01f6046446880c71bed046605e80fb11a2073a05ed157023202f405381010dc604763698fe08233045c06386d31bf9045e36980a4817315cc2b880b90a86150495540bd817a1b4c80d40d1a7ea06b205ec06301f603448ab8065017903f6237810d0729034607e80fb01a2234437185d300c6405408ac4b724ee3f6207ec0d100c602d2068d15701a2031c6d240d181f6455c06880c711a201dc6fb84d9014e378c23f948c81a3455c07d80c71bea471c26688d101a237dc25b84d900aa30446098dc31b6a174c300819101fe4ba413f850118e1034623784cd007203449b881b9077220049598f6a81f703146a480c501fa03ec3258d5881fb03ec06e80fd1aea018c6b880a70d9e35cc080c5d1020d03f606480dc81f7037406480c719c50376024809e81571744545408b8346154406c878924c9012e2e9878b057a4cb40d4888b240e4bec1ef4037818e001200ec00509b2174425c8a8b0cf612c4045801b0a3600746db830102b200dc05585af14390076830800509b2174425c8a8b0cf612c4045883f004a004c0f881dd020242fc8d08f8108aa2d3435b83770d2e0b0c12a8242802f001425c867b09b20f949a88051040a00741828225212e005a021c77f0f0a1e2c06780050192122c26c867b26a212e434b804307ca125406e80130a36052c9da40438a9a01042ef80fd0dfe01440a5402f800a12e433d869d019e032424581a30b12481c28e84b10082010c07d401da6a20f94025837708b200bc1f8801c81bb001426c867b0586035407e861106ee1bec103404381ba001425c867b0d3a08e426c935107ca010c020845907e1044e93386ae8223174c25c93890f1606a4903869d0a9a30d2087c2cd228104362668435108a19ac12640eb84e250a2040c6010c11017e083801182b60044310847f09b207cc0f6805e80cf00e402a808100ce1fb203dc5d3096e01ec0ca80ea821711fc16486210cca41d43304109896e0faa083d277093e01ca00fc03903420c6486b801f0a1604c48f4410589b2188423f845f0d6a4d248fe407389b21884039815a82070c4407bc29701ed03fe049855107c9022e04586b481af0a1c06b40fd8e3603ee2ef861081f311fc15940f78bc6035207ac7a3093e136427a82ab207901ee25b84d900f503c625b81af28b21e0c04840eb8aa2024c46788468113022440040e3853a2382070c4d305aa19b4154908681bf15642ad93b525d502ee2e984b709f101062578040805702ec01540a1814245d206ec0bb25e5036e05d926e81af159c00240d5a8a60012067c30d000901d605d843a80bb0a9c03a402980ba00a2066c5191001032e889947a818b032402440bb89720012050c4d9000902462e690d0811b023405080c7012102866f9808d811a031c065809d034e49c405091c5100220b494780a281430314050408d811a11a404785d301764bbc26a80c18192338c6eb846f1bc5023604680bf018e0302050c6cb0141030604e81a7013e455c93880c081971b0405b40c1a3da028a05fc6cb1bf902ee3608df88107020c78540b98106172205bc0831fed02d60418ff28163020c7ca40af81063b02054c0831ff102960418ffa8147020c7a440a1810635b204fc0831ac902760418e5e811b0324046409b9bae11ec6714099883a0e4c627409181063fc2047c0831bd102360418516806b09c401a408b88aa16c201ac0352899020e0419146811320b452c40879b4a144c6f940838d9a13a4002821a80fb404452f8ed680f715440cb83e880f3369442f8db480e3070c424404787221da4023406f8a8a05fc999931480db497c17d810880973bdc4ed840c809301b4025804880db01b436e804880db3fdc369804880d70b348ad4049818a01248ab806b000a0942035cde9009301248ab80050d9a409a024c0bf0092455a000c2d109a619d414e80f511b220040004069836a4fa2024ce5f000a0122000c0012109017e22f934900bd019e3fa924080cb01541da406389a20ad202fc9db21c1014e04e81610fe5013e158817d013a1fec417835480971b2c36e80051ff101267fc91b51f29010e25d84af0085011e07586eb008b024c1f24041894a4fe201bc733053100ae30380cc802b15ac00a4023907e0482007c4bb080d0016002800f1fc21b747e6401f84b24d1a00ec5070dfd0056007800500823f82007c037001e005464c84df0c4245d43ad867b12fe4d443038205003a0a94123866324ce1c4c9bf945b0dfd007626f867b0c420b1200acc99001e19ec01b860709be18848ba897f26a24e7c9828205002a0a943cf82470cc6499c9bf84670a5a1d1403680ca802b003c33d80370c0e1a7425091e109be18848ba84df0c4225fc3d486f70dd2086426f862112fe01bc036846726ca276c19d822d2709003e002800f0aea007400a84370122007c3c580232742011c47e8c571612057c7ba40238cf6137c00a801d00d203fc007801f0efe) (ReplayFast.packedGroup 6 0x405478b811b2019010602f802f007e010c020805788f60146138934b0fda00b63fa88690059010602180210056018c002805f0022062c01784b901922fdc00b80411a6649a492e85ed055a1fec23484471052033c0f9821c808700840158063000a017c008818b005e12e40648d731972005c7aa803180ae49a2017c0210056018c002805f002203240638ce31bea37dc04d802f00b236d2017c02100c60014063802b00be00446fb80c919c6304425c818b0062005e04980db0ab2156c06c84df0cf64d440288205276a2fd434e871f070900460089486801f00ac26f805f0cf6018c00280210192031c05381a30ba6019c07c80bb08d201b4007802f0efe1e1402180d5052e4d54285897b002e0b0a036cce31bea36d46fb805984e200e402c405f8056018c00280210192031c0538df91aea017c014d01d08f600a2034c4b90c423cb40504005800a02da031c02b022e008406480a700c21b4c81088d11af10186080805e8083496c6b982691a6500c609a8dc280570104026802b1f0e03242708d4880570104018804d007e01a403080631fba3c1c6ac84b9274a0a74166805711c203cc7a084d11ee23f64015848b015501a608e80638c960102030c0c90099010602680c71bae01046fc80c10cf6378c26c86a9014e47bc400880310d21fbc43b80611be6102430b83770492032467180391072460ca064061804201340638de323de200c43b87ef008237e433d8dd709b2029c05d80c908d2338c2459125081200e441c934b0c2e370c13183770d6e0144303825b02264452020c04d018e00c46da80411be615146f18061099a4192020c04d0042031c6eb8de300c210cc0188db51822304c3398a9518ea31cc1be8dc31bea372c07886cf0c0237da018c021008200c442f8fd909a23e1c01f93a5059a0a743f988e120b6356403480b280630084026806300ce010406c818b012613640398fa90cf612e41f284ad006200cc03681491a9101ce325804080cf174c25b930f00ce022c65e40418042013406380631bf219ec26c809309720f94039885f009a031c6f191ef100621dc20486170081018e010885f00f601fc0318fd880ff133415a807b804201340638c131822019c6f98de300c2217c1da8df480e7031c060406789b201ea026c00522ad00de23d8138805b040c9ac402984e2019a010c02d000a136425c80210052013403a8eaf1dfa00dc62d80ab08d201cc7d193190a8a08043f98271021a3e9c23f8f8680e7418414e8f6527ba043c3f9404d80520084016867b000a136425c8eaf1f4a134401b90571dfa03fc7d1858b263100de010802d006e375a014c021005a00140648d48804300b400284b909b219ec05e8055004201d4014804d012a17440558469008a4fd475d94871da609c48f582010a1605d417285c6809b00a403940458fe6219c0819152805300b40108075017a015421980050972136433d8029012a316c35387f30fee4fd43f785d1015611a452f820124ea119413185e3217207ec0228fd704e2521c806404581aa001433d810920c2004c00190f4805300b40108075017a001425c84d9018e02ac6da80291be6021c2a2823301fa37dc23f8de2805300b403a8005018e36d42e8867b18fe042483086eb1b9637f4166802905360df48a084291406214c3e483c6804302f401c8055005a001425c84d90cf6011403f8ed101a23b3c0ce8e8901260f942ac855b00423aec0828ed308f609c40264021987a19ec00284d926a211bc010933b04e20a5c0658ed281a30114016867b000a136425c80bd00fe3b44268805501fe04447448ea3037218ea03fc04500e700b401b8da4808b02f401680050972136433d807300fe03448058513030a0204037853d008a3c52068d0570216015433d800509b24d4425c8cb31e26024c1f280ef01a248c47eb8f51020a037c806829704e247ac97c80ed040103be03b80050cf611ec91f80f9201901fe05e80730072015401680050972136433d80ff18b61a9c3fd87f30fee215c82d93f50fde174c05d811108d2080493a846500fe178c07780d50d3a0a5c3b780f5022a09c480a40f598b6415c91e8ef505ce0f2a068c00509b219ec12680d10fe6219c24d86a680e702f4016800509b219ec07a8037000a136433d80a71bea37cc043853f01fa378c11980731bed03d625c80ff0222031c6e58df502ba36d2068c00509b219ec06840bd805a001405e80c91a1502f60168005097203d403a80ab019211a405e8c5b14be35bc00284b9015611a493a85e301aa0a5c35387f3019201d48308d1f01f7043c69e40f5805a03d407d81071ade35c4085c53f0103144c52f80812669041e01680c9000903ee00284b909b219ec07f80c918b61a9c3f990591a3e49246b840f5805a02f600280c7000a0324671406f80de1194040c5bd08d2033a016c0811f5202f4040802d1d4a02c42e880a70dc6041c7c3402d810200b405840bd81023e9426880bd056a375a05ec0c70161020605e8ed50102047c08c80bd01f600e402a85d1203a11ec07a8df914be403c2a584b704e245749e640f5818e0462040c0bd1daa046408f80bd01f601dc2e880c71bf2020452f900f096e205c93b8fdc810332ec2e884f709b211a49af80bb01560b243108af3201e127c07a93490d6a14b44b8879f0bc60204085411f817a))) (q (q (ReplayFast.packedGroup 6 0x6603880110d520b7400c806906fa05f4167804f00ce2b1a00cc2a700e2013426b84b70a96004435482dd00f60f9403e837d02fa002c0f592070d262af2005c5cf00162d743ea8b5a801701c402684b709ae082c2e7854b00160f94830809505861a443498a8b1016024422b81d703464f0c8c387a700320cdc12b8831004d01f6008800080f7418400886cb012601a47c0817d059e013c49580678346019a026c02b0023030c0084039807211bc1e48453233e460c2208443049e502a008c01101860132027c03b009d01b62368271243203dc03640798da6007a03bc47b008101ce063802a80db016c0a0406b91520dfc8ac40018002388a034c0011c51019e0008e1e80cb000472040638002389a030c0011ca9017e0008e2e80b300046ca40578002385202ac0011d0101460008e6e8093000471d40438002391a020c0011cd500f60008cfc806f000467a4035800230a2019c001184d00be0008c248057000404e4029800239a2010c0011cd9007e0008e70803b0004733400b803e0f92000c00b003a0004053808d0055002e063800a803f0e7c2d885550ec60f9200ec00b018e0072005c00b003e000405f401f800237ea00ec01d0002023a00ec02b003e134c0108029003a00a402480b500ca027a014c01f0042064c0158049016e1e7493882750052415404f40218042007c0158049016e020c04f879d238a033413a4021809200ac2698083013e151402a9064803f007c05b80490042015404f40218056008413a9085100220b41aa808300564214400882d004209d40c6927100530a840514021803e02dc9dc80490056134c057809f014602c402a84330481007e360802a803b0b342ab92e3213606d41bd80890165001645c90d302750006000800b005e35dc014802f004200ac0028ed7003a404425b89770a160a749aa8469208500760178021000a3b5c42f8f1b02fe00ac2e8801d003e408ca438037203d007e3699026803b32fc015802f0042001476b8cc11fbe217c00e8f1b003e4042018c03124a61bfc3c0869c80630c7401e402f80020324015402980163eaa010c0010052002c80c84d1059a038a00fc03327821fdc3f787f320b600142668361049644aa007c66f0ce2230a002c005001e0014015401d88de205a002c01f00aa00ec010800500160074a429010803b001407093190ff242640c2800500161a1c65f8cc10da600c428989710bde179400e802e800b0084002800b20221b2c8094005803e4c643f9905b006a001400f93190fe6416c020800b21f5010600f93190fe6416c22240358972002c9c74031801602b2002c0050155008600f80310082002c01081b5008620043fa8051003e01040058021036a010c40087f50ba600d43c482611efe01163658f80806b12dc2e989af25d21c7428585510126007c0208035001600840da8043100221a403b803b01ca3ea429184410dee1bec342935e804300d402080310ba6007c02a8021008a4174028cc5b0d4e3bf2022c5d3096e03944d792e926521c7495f40219e36408c80c8789032221249948f7f0f5a276c01040358082174c25b801f007603940058035135e4ba438e93970fe6416c02181b5257e4ca2021d18b1026134c80c40358016010400f80550076521401a4041800a410a018c03b02ee025c00f8153000a1fcc82d91c50016410c01a4005800a00c40058fa901c23eaa01ad01920ae3c6a002c03108d2007c02084b70ba60014090801e800b001401a804308fe408c3718fde8087001480f403588d200d2020c46914be0014808803589a60b4401a40318d0e11a400f805501ca00c40058fab00fa48c47ac804b1efe060c539820108ca49d43f9827104ca1454439901f118211fc2048fde806b00ec897861910021fd443491d30d4d00c6234803108fe00c400f91b51f0e491414e93d325aa3ccc8db81830c0e3e8c1ac8f648063007c8da80351f4d007e06e80c9003e3522017c85d017100ae00580a88053002c6bb401fa36a007a010c1830b31007e00280a9019235da00ec689016e031c00590231f5246d46fc40178ffa0caa006c29d0066133c29f9243274a003483d40118152003e36580a48017029c010802b000a02c400584b90192031c6a48dd7001e217c03480ab1dfa00547d38469003a09c48b38fa2801f001401080b1018e375c01580c91a9200cc02a800b0972321c7d2800f1f46067477e818b002e00c4799400f800a008401580b1001600447d38fa509a2031c6eb80c91a9200cc34384df00ce02ec77e846901d5002e0028fa9004202c4053802b00c23a92002c02b0042029c0318005018e003c42f85d1005212e403480cf002a11a400e802f007e002c022805100aa3c5c806923102fe3d54100927504c6178c00f8f7b053a043a005c02f007e029c010802b00c60014063800f005212e403480c90ba2005400e80cf08d2217c6b98d1f1ade002c9e0925d24ea1fcc69985e301aa0a5c15e80fa805f00840158063000a031c007802900d203242e880cf08d2039467180791bee015401c827126961fb43f5882d20b6050409a85e31b86035414b82bd1b9601ac98f401d834625dc8a1801d086d00a60158063000a008406480c7014e37e46ba80610051003e0158063000a0084064805f001e00440178041007e010c02b8d711a3e158c6b740439ae6) (ReplayFast.packedGroup 5 0x3c014853f00ae010c0008079004201cc04080588003000400e802900ae01cc02c803b030a010c0038050802b1b6400f400b8192002a007c00100390026365801e8003010c0048021007a002400c8021002e001402b8015005618c426c86a9096e174c06480bb24ee0094234916d24b24d543f985ef0a16143c43992e9005e018401a8029000213248c99399078609940074015802a00948b687f710d64274020401780560a740134009802a009402b807300b2021401f86870866002402d846f242e005c8a9921923264be49aa92590ff61fcc132826f026603a42878515105e21cc3eb85db0bee22d485b92890e5a230442087e90702470200bc015004a01cc02c8009242e00ac158805f00960122004c07300b20a740398059002a009401580570ba612dc8a987fb0fee20bc3f7886b00c2521c020807704e2299c9aa914b00be142c004804b25d2012402e8000802b0324015400d803a002e012807300b20144006800a8023485c021400b800a00a2003c29d00a500160118011008e001c0028056800f0044022801700ea0002002c0050022002c022807300b2031400b804d0ba2033c234803704e218c400a848b24ba13dc25c817f00de4c5493a850b0fe61fdc019805f0bc6448482c87ef040a452c018800714fe0122002c045009a174400b80cf08d201d40628047002201cc02c800b0b2200dc002817f0001001603980590d0e1a9c23287f30fee0004020905910e61fbc4358545290e018402d921722560d8401c826f01a6001200bc01100a2011c008804500e6016401f804d0ba2002c363805710be01cc02c80410002521c9d28545002e0182023c00b002201140398059009a174426b8a5f08d24bba022c0110027004c010403d8d820142013c0c700b10096008803680470044021400b80220074008800b00330164063804c8017002c009c01100f1002e0088021009a4184011807109ae12dc0088019004e004c21b820b00aa019414e80630f4e0df420b800a802741840088049009a0044830802300e20324153801300d200f489c837d02fa07ac9ee89fd0fe60bac8a04013809a0044830802300e2006402282a70852004c89c80008027173c067802500264184026809503d642fc4d5806b0cb2044c161404580aa018c214913906fa07ac4fe402780320134830802300e200449e181cd004e035c032805500c610a489c837d03b227f2013c019009a418401180710b9e152c25b8011086e0154032829d00c60df40be800b03d617c45514023896e135c011804708364f0a00cd061009a135c25b80110d520b7403d820b004e0064011809903864f0a013d0610089)) (q (ReplayFast.packedGroup 2 0x1cc0168058801300240284005800a00ac00e800b005603240208043000e004c039805900da0092002c007089200ac00280c90915001602080050056136405d4007802a01040308013000e19ec015810502b6006c06d4007800e00ac064800c800f005403080130056174ca438040800b1b1c0284001800a) (q (ReplayFast.packedGroup 1 0x1aa433d804308de00cc008805f0016181c30087ed10ea0a741b0912b26aa4964098826304ca142c38688c126f64e6418f80030992039c014400b8026) (ReplayFast.packedGroup 0 0x134061802b019200940158013000a0004318800700e6016425c86870012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31191 : (runProg 6 (evenMask 217) (s31191,get4 s31191 0) p31191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h56 h72 h80 h85 h98 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R Z7807 u128 128),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4476,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1558 27),Z6019,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2571,Z7023,Z2571,Z2571⟩⟩,⟨⟨(R Z164 u8 8),Z3689,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1038 u88 88),Z4728,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1851,Z6517,Z1851,Z1851⟩,⟨(R u101 Z2738 101),(R Z7172 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z4058,Z501,Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5156,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),Z6750,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),(R Z7358 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z681,Z4256,Z681,Z681⟩,⟨(R u21 Z1462 21),Z5530,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2371,(R Z6873 u128 128),Z2371,Z2371⟩,⟨Z3193,(R (R (R Z7717 u44 44) u108 108) u128 128),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3463,(R (R (R Z7829 u44 44) u108 108) u128 128),(R u65 Z27 65)⟩,⟨Z911,Z4536,Z911,Z911⟩,⟨(R u91 Z1597 91),(R Z6130 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,Z7060,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z287 72),Z3746,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u21 Z1100 21),Z5065,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1893 101),Z6605,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2802 u120 120),(R Z7238 u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4126,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1354,Z5237,Z1354,Z1354⟩,⟨(R (R Z2165 u98 98) u108 108),Z6773,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2980 121),(R Z7387 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4316,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1504,Z5656,Z1504,Z1504⟩,⟨Z2411,Z6908,Z2411,Z2411⟩,⟨Z3252,(R (R Z7747 u98 98) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z4587,Z932,Z932⟩,⟨(R Z1734 u38 38),Z6217,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 Z2659 56),Z7126,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R u72 Z386 72),Z3786,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1141,Z5095,Z1141,Z1141⟩,⟨Z1958,(R (R Z6647 u44 44) u108 108),Z1958,Z1958⟩,⟨(R u56 (R u24 Z2863 24) 56),(R (R Z7265 u44 44) u108 108),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4160,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1384 91),Z5377,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2281 37),Z6835,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3076 u44 44),(R (R Z7532 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u80 Z753 80),Z4358,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1520,Z5760,Z1520,Z1520⟩,⟨Z2438,Z6951,Z2438,Z2438⟩,⟨Z3274,(R Z7763 u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,Z4664,Z985,Z985⟩,⟨Z1813,Z6269,Z1813,Z1813⟩,⟨(R Z2694 u120 120),Z7147,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1202 24),Z5127,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z1997 101),Z6723,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2923 57),(R Z7286 u128 128),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4200,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1403 27),Z5452,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2330,Z6854,Z2330,Z2330⟩,⟨(R u121 Z3138 121),(R Z7566 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4416,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1538,Z5954,Z1538,Z1538⟩,⟨Z2537,Z7001,Z2537,Z2537⟩,⟨Z3325,(R (R (R Z7781 u44 44) u108 108) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3408,(R Z7817 u128 128),(R u1 Z10 1)⟩,⟨Z883,Z4502,Z883,Z883⟩,⟨(R u27 Z1566 27),Z6058,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2582,Z7032,Z2582,Z2582⟩⟩,⟨⟨(R u72 Z185 72),Z3696,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 Z1053 21),Z4910,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z1867 u98 98),(R (R (R Z6544 u44 44) u98 98) u108 108),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2764 56),(R (R Z7181 u44 44) u108 108),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z507,Z4068,Z507,Z507⟩,⟨Z1307,Z5171,Z1307,Z1307⟩,⟨Z2112,Z6756,Z2112,Z2112⟩,⟨(R u57 Z2951 57),Z7366,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z691,Z4268,Z691,Z691⟩,⟨Z1477,Z5588,Z1477,Z1477⟩,⟨Z2378,Z6879,Z2378,Z2378⟩,⟨Z3203,(R Z7735 u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7833,(R u65 Z31 65)⟩,⟨Z918,Z4548,Z918,Z918⟩,⟨(R u24 Z1621 24),(R (R Z6143 u44 44) u108 108),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2641,(R Z7067 u128 128),Z2641,Z2641⟩⟩,⟨⟨Z317,Z3756,Z317,Z317⟩,⟨(R u21 Z1105 21),Z5074,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1897 101),Z6611,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2806,Z7246,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z4132,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1358,Z5315,Z1358,Z1358⟩,⟨Z2170,Z6777,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7512 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4324,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1508,Z5671,Z1508,Z1508⟩,⟨Z2418,Z6913,Z2418,Z2418⟩,⟨(R Z3260 u128 128),(R (R (R Z7751 u44 44) u98 98) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z4598,Z936,Z936⟩,⟨Z1765,Z6225,Z1765,Z1765⟩,⟨(R u56 Z2665 56),(R Z7131 u98 98),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3799,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1147 u88 88),Z5104,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1969 37),(R (R (R Z6652 u44 44) u108 108) u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2867 56),Z7269,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u80 Z602 80),Z4168,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1389 91),Z5403,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2296 37),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3100 u128 128),(R (R Z7539 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4366,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1525,Z5773,Z1525,Z1525⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6982 u98 98),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨(R u56 Z3278 56),(R (R Z7767 u98 98) u128 128),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1002 24),Z4672,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1818,(R Z6362 u98 98),Z1818,Z1818⟩,⟨(R Z2699 u120 120),(R (R Z7153 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5135,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2011,(R Z6730 u128 128),Z2011,Z2011⟩,⟨(R u121 Z2931 121),(R Z7310 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z651,Z4212,Z651,Z651⟩,⟨(R u91 Z1423 91),Z5463,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z6858,Z2348,Z2348⟩,⟨(R u121 Z3149 121),(R Z7693 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4426,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1542,Z5966,Z1542,Z1542⟩,⟨Z2553,(R (R Z7009 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3341,Z7787,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R Z7821 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z898,Z4512,Z898,Z898⟩,⟨(R u91 Z1580 91),(R (R Z6074 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2591 u98 98),Z7044,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3716,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4959,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R Z6556 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2786,(R Z7187 u128 128),Z2786,Z2786⟩⟩,⟨⟨Z511,Z4088,Z511,Z511⟩,⟨Z1331,Z5180,Z1331,Z1331⟩,⟨Z2134,Z6760,Z2134,Z2134⟩,⟨(R u57 Z2956 57),(R Z7376 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4280,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1495 u85 85),Z5601,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2382,(R Z6883 u128 128),Z2382,Z2382⟩,⟨(R Z3207 u128 128),(R Z7739 u98 98),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R Z7852 u128 128),Z35⟩,⟨Z924,Z4560,Z924,Z924⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6194 u98 98),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2647,Z7089,Z2647,Z2647⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3763,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1109 24),Z5078,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1902 101),Z6621,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2815 56),(R Z7251 u98 98),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z565,Z4142,Z565,Z565⟩,⟨(R u27 Z1374 27),Z5350,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2214,Z6798,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7523 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z717,Z4332,Z717,Z717⟩,⟨Z1512,Z5735,Z1512,Z1512⟩,⟨Z2429,(R Z6922 u98 98),Z2429,Z2429⟩,⟨(R u56 Z3266 56),(R Z7755 u98 98),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z954 27),Z4616,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1788,(R Z6254 u98 98),Z1788,Z1788⟩,⟨Z2677,(R Z7135 u98 98),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z411 1),Z3835,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1158 24),Z5115,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1973 37),(R Z6669 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2873 56),(R (R Z7273 u44 44) u108 108),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z615 u108 108),Z4182,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨(R u101 Z2311 101),(R Z6845 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,(R (R Z7546 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z765,Z4378,Z765,Z765⟩,⟨Z1529,Z5787,Z1529,Z1529⟩,⟨(R u80 Z2470 80),Z6989,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u56 Z3282 56),Z7771,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),Z4688,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1824,(R (R Z6373 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u37 Z2708 37),(R (R (R Z7157 u44 44) u108 108) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5139,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u72 Z2044 72),(R Z6738 u98 98),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 Z2935 121),Z7315,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z669,Z4230,Z669,Z669⟩,⟨(R u91 Z1427 91),Z5474,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R (R Z6864 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3172,(R (R Z7698 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4444,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1546,(R Z5992 u98 98),Z1546,Z1546⟩,⟨Z2560,(R Z7015 u128 128),Z2560,Z2560⟩,⟨Z3359,(R (R Z7797 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R (R Z7825 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z907,Z4526,Z907,Z907⟩,⟨(R u91 Z1590 91),(R Z6097 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2600,Z7049,Z2600,Z2600⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3724,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5003,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u101 Z1889 101),Z6570,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2798,(R (R Z7208 u44 44) u108 108),Z2798,Z2798⟩⟩,⟨⟨(R u27 Z522 27),Z4116,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1350,Z5209,Z1350,Z1350⟩,⟨(R Z2140 u44 44),(R Z6769 u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2976 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z705,Z4304,Z705,Z705⟩,⟨Z1500,Z5610,Z1500,Z1500⟩,⟨Z2401,(R Z6900 u128 128),Z2401,Z2401⟩,⟨Z3233,(R Z7743 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z4578,Z928,Z928⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6204,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2652 56),Z7119,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z352,Z3778,Z352,Z352⟩,⟨Z1115,Z5085,Z1115,Z1115⟩,⟨(R u101 Z1934 101),(R (R Z6638 u44 44) u108 108),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2856 u120 120),(R (R Z7256 u98 98) u128 128),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4150,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1380 91),Z5371,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2221 u108 108),(R Z6805 u128 128),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3052,(R Z7528 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z739,Z4344,Z739,Z739⟩,⟨Z1516,Z5751,Z1516,Z1516⟩,⟨Z2433,Z6928,Z2433,Z2433⟩,⟨Z3270,(R Z7759 u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z971 91),Z4650,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1801,(R (R Z6265 u44 44) u108 108),Z1801,Z1801⟩,⟨Z2687,Z7140,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1194,Z5120,Z1194,Z1194⟩,⟨(R u101 Z1987 101),(R Z6700 u128 128),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u56 (R u24 Z2877 24) 56),(R (R (R Z7277 u44 44) u108 108) u128 128),(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨Z622,Z4190,Z622,Z622⟩,⟨(R u27 Z1398 27),Z5442,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),(R (R Z6849 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3123 57),(R (R Z7550 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4394,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1533,Z5854,Z1533,Z1533⟩,⟨(R u57 Z2493 57),(R Z6995 u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3318,(R (R Z7777 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z149,Z3651,Z149,Z149⟩,⟨Z1030,Z4704,Z1030,Z1030⟩,⟨Z1831,(R Z6400 u128 128),Z1831,Z1831⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7162 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z491,Z3883,Z491,Z491⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5148,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2058 u120 120),Z6744,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2941 121),Z7349,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z677,Z4248,Z677,Z677⟩,⟨Z1446,Z5493,Z1446,Z1446⟩,⟨Z2366,(R (R (R Z6868 u44 44) u108 108) u128 128),Z2366,Z2366⟩,⟨Z3180,(R (R Z7713 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u80 Z826 80),Z4464,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1550,Z6005,Z1550,Z1550⟩,⟨Z2564,(R (R Z7019 u44 44) u108 108),Z2564,Z2564⟩,⟨Z3376,(R (R Z7801 u44 44) u108 108),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,Z7808,(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z4486,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),(R Z6026 u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,(R Z7026 u128 128),Z2574,Z2574⟩⟩,⟨⟨(R Z166 u8 8),Z3690,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1040 u88 88),Z4730,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1854,Z6525,Z1854,Z1854⟩,⟨(R u101 Z2740 101),Z7177,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z504,Z4060,Z504,Z504⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5158,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2102 121),Z6753,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),(R Z7359 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z688,Z4260,Z688,Z688⟩,⟨(R u21 Z1467 21),Z5540,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2374,Z6874,Z2374,Z2374⟩,⟨Z3194,Z7719,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,(R (R Z7830 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z913,Z4542,Z913,Z913⟩,⟨(R u91 Z1598 91),Z6138,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,(R (R Z7061 u44 44) u108 108),Z2627,Z2627⟩⟩,⟨⟨(R u72 Z289 72),Z3749,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u21 Z1101 21),Z5066,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1894 101),Z6606,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2803 u120 120),(R (R Z7241 u44 44) u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4127,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1355,Z5248,Z1355,Z1355⟩,⟨(R (R Z2167 u98 98) u108 108),Z6774,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),Z7388,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4318,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1505,Z5657,Z1505,Z1505⟩,⟨Z2414,Z6909,Z2414,Z2414⟩,⟨Z3257,(R (R (R Z7748 u44 44) u98 98) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z4588,Z933,Z933⟩,⟨(R Z1735 u38 38),Z6218,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 Z2660 56),(R Z7128 u98 98),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3787,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5099,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1959 37),(R (R (R Z6649 u44 44) u108 108) u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2864 56),Z7266,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u80 Z592 80),Z4162,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1385 91),Z5379,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2284 37),Z6837,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3077 u44 44),Z7533,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u80 Z754 80),Z4360,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1521,Z5768,Z1521,Z1521⟩,⟨Z2443,(R (R Z6952 u44 44) u108 108),Z2443,Z2443⟩,⟨(R u56 Z3275 56),(R Z7764 u98 98),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z4666,Z989,Z989⟩,⟨Z1814,Z6277,Z1814,Z1814⟩,⟨(R Z2695 u120 120),Z7148,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z455,Z3862,Z455,Z455⟩,⟨(R u24 Z1203 24),Z5128,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z1998 101),(R (R Z6724 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2926 57),(R Z7289 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4204,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1404 27),Z5455,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R Z6855 u128 128),Z2341,Z2341⟩,⟨(R u121 Z3142 121),(R Z7688 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4420,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1539,Z5962,Z1539,Z1539⟩,⟨Z2541,(R (R Z7002 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3326,Z7782,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R (R Z7818 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z887,Z4504,Z887,Z887⟩,⟨(R u27 Z1570 27),(R Z6062 u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2585,(R Z7033 u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u72 Z186 72),Z3708,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 Z1055 21),Z4911,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6546 u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u56 Z2766 56),Z7182,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z508,Z4072,Z508,Z508⟩,⟨Z1324,Z5175,Z1324,Z1324⟩,⟨Z2117,(R (R Z6757 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2953 57),(R (R Z7370 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4270,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1483,Z5591,Z1483,Z1483⟩,⟨Z2379,(R Z6880 u128 128),Z2379,Z2379⟩,⟨Z3204,(R Z7736 u98 98),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R Z7839 u128 128),(R u65 Z32 65)⟩,⟨Z920,Z4550,Z920,Z920⟩,⟨(R Z1629 u16 16),(R Z6166 u128 128),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2642,Z7086,Z2642,Z2642⟩⟩,⟨⟨Z320,Z3758,Z320,Z320⟩,⟨(R u24 Z1106 24),Z5075,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1898 101),Z6614,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2807 56),(R Z7248 u98 98),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4134,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1364 27),Z5328,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2193 u44 44),(R Z6778 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7513,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z714,Z4326,Z714,Z714⟩,⟨Z1509,Z5691,Z1509,Z1509⟩,⟨Z2420,Z6915,Z2420,Z2420⟩,⟨(R Z3262 u128 128),(R (R (R Z7752 u44 44) u98 98) u108 108),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),Z4600,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1773,(R Z6229 u128 128),Z1773,Z1773⟩,⟨(R u56 Z2666 56),(R Z7132 u98 98),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3823,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1148,Z5108,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z6658,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R u24 Z2868 24) 56),Z7270,(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨(R u80 Z603 80),Z4170,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1390 91),Z5405,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),(R Z6842 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7540,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4368,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1526,Z5776,Z1526,Z1526⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6985 u44 44) u108 108),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨(R u56 Z3279 56),(R (R Z7768 u98 98) u128 128),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1003,Z4682,Z1003,Z1003⟩,⟨Z1819,(R Z6364 u98 98),Z1819,Z1819⟩,⟨Z2700,(R (R Z7154 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5136,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2019 56),Z6731,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2932 121),Z7311,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z665,Z4216,Z665,Z665⟩,⟨(R u91 Z1424 91),Z5464,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),Z6859,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3150 121),(R Z7694 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4428,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1543,Z5973,Z1543,Z1543⟩,⟨Z2554,Z7010,Z2554,Z2554⟩,⟨Z3351,(R Z7793 u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R (R Z7822 u44 44) u108 108) u128 128),(R u65 Z20 65)⟩,⟨Z901,Z4516,Z901,Z901⟩,⟨(R u91 Z1584 91),(R (R Z6076 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u98 98),Z7045,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3718,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4964,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1883 37),(R Z6558 u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2788,(R Z7205 u98 98),Z2788,Z2788⟩⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨Z1344,Z5181,Z1344,Z1344⟩,⟨Z2135,Z6761,Z2135,Z2135⟩,⟨(R u121 Z2973 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z702,Z4288,Z702,Z702⟩,⟨Z1496,Z5602,Z1496,Z1496⟩,⟨Z2388,Z6893,Z2388,Z2388⟩,⟨(R Z3208 u128 128),(R (R Z7740 u98 98) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z925,Z4564,Z925,Z925⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6196 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2648 56),Z7092,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3764,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1110 24),Z5079,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1903 101),(R (R Z6630 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,(R Z7253 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z567,Z4144,Z567,Z567⟩,⟨(R u27 Z1377 27),Z5352,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2217 u108 108),(R (R Z6799 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7524 u44 44) u98 98) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z722,Z4334,Z722,Z722⟩,⟨Z1513,Z5736,Z1513,Z1513⟩,⟨Z2430,Z6924,Z2430,Z2430⟩,⟨Z3267,(R Z7756 u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,⟨(R u91 Z964 91),Z4620,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1789,(R Z6256 u98 98),Z1789,Z1789⟩,⟨Z2681,(R (R Z7136 u98 98) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z417 1),Z3839,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1160 21),Z5116,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1974 37),Z6673,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u24 Z2874 24) 56),(R (R Z7274 u44 44) u108 108),(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨(R u27 Z1395 27),Z5434,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),(R Z6846 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),(R (R Z7547 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,Z4380,Z770,Z770⟩,⟨Z1530,Z5788,Z1530,Z1530⟩,⟨(R u80 Z2476 80),(R Z6992 u98 98),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3283,Z7772,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z4690,Z1018,Z1018⟩,⟨Z1825,(R (R Z6375 u44 44) u108 108),Z1825,Z1825⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7159,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z480,Z3879,Z480,Z480⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5142,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u72 Z2046 72),Z6740,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u121 Z2937 121),(R Z7343 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z670,Z4242,Z670,Z670⟩,⟨(R u91 Z1428 91),Z5479,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),(R (R Z6865 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3173,Z7701,Z3173,Z3173⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4446,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1547,Z5998,Z1547,Z1547⟩,⟨Z2561,(R (R Z7016 u44 44) u108 108),Z2561,Z2561⟩,⟨Z3372,(R (R Z7798 u44 44) u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3443,(R (R (R Z7826 u44 44) u108 108) u128 128),(R u65 Z24 65)⟩,⟨Z908,Z4528,Z908,Z908⟩,⟨(R u91 Z1591 91),(R Z6098 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2616,Z7050,Z2616,Z2616⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3742,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z5014,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u101 Z1890 101),Z6586,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2799,Z7210,Z2799,Z2799⟩⟩,⟨⟨(R u27 Z528 27),Z4120,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1351,Z5211,Z1351,Z1351⟩,⟨Z2150,Z6770,Z2150,Z2150⟩,⟨(R u121 Z2977 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z706,Z4308,Z706,Z706⟩,⟨Z1501,Z5615,Z1501,Z1501⟩,⟨Z2403,Z6901,Z2403,Z2403⟩,⟨Z3234,(R Z7744 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z929,Z4580,Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6205 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2653 56),(R (R Z7121 u44 44) u108 108),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3780,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1138,Z5089,Z1138,Z1138⟩,⟨(R u101 Z1939 101),(R (R Z6642 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2858,(R (R Z7258 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4152,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1381 91),Z5373,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,(R Z6829 u98 98),Z2222,Z2222⟩,⟨(R Z3073 u44 44),(R Z7529 u98 98),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z747 u16 16),Z4346,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1517,Z5752,Z1517,Z1517⟩,⟨Z2434,(R Z6931 u128 128),Z2434,Z2434⟩,⟨Z3271,(R Z7760 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z973 91),Z4652,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1808,(R (R Z6266 u44 44) u108 108),Z1808,Z1808⟩,⟨Z2688,Z7141,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5121,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1988 101),Z6714,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7279,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨Z630,Z4194,Z630,Z630⟩,⟨(R u27 Z1400 27),Z5443,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),Z6850,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R (R (R Z7551 u44 44) u108 108) u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4398,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1534,Z5872,Z1534,Z1534⟩,⟨(R u57 Z2497 57),(R Z6997 u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3319,(R (R Z7778 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,⟨Z1031,Z4722,Z1031,Z1031⟩,⟨Z1834,(R Z6496 u98 98),Z1834,Z1834⟩,⟨(R u101 Z2729 101),(R Z7166 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z492,Z3915,Z492,Z492⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5150,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),Z6745,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),(R Z7354 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z678,Z4250,Z678,Z678⟩,⟨Z1447,Z5507,Z1447,Z1447⟩,⟨Z2367,Z6869,Z2367,Z2367⟩,⟨Z3181,(R (R Z7714 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z830,Z4468,Z830,Z830⟩,⟨Z1551,Z6006,Z1551,Z1551⟩,⟨Z2565,(R (R Z7020 u44 44) u108 108),Z2565,Z2565⟩,⟨Z3378,(R (R (R Z7802 u44 44) u108 108) u128 128),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R Z7814 u128 128),(R u1 Z6 1)⟩,⟨(R u65 Z866 65),Z4488,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),(R Z6028 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,Z7027,Z2578,Z2578⟩⟩,⟨⟨(R Z167 u8 8),Z3691,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1041 u88 88),Z4732,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6538 u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2748 u85 85),(R Z7178 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z505,Z4062,Z505,Z505⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5163,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2106 121),(R Z6754 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),(R Z7360 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z689,Z4263,Z689,Z689⟩,⟨Z1470,Z5550,Z1470,Z1470⟩,⟨Z2376,Z6875,Z2376,Z2376⟩,⟨Z3201,(R Z7733 u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R (R (R Z7831 u44 44) u108 108) u128 128),(R u65 Z29 65)⟩,⟨Z914,Z4544,Z914,Z914⟩,⟨Z1606,(R (R Z6141 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2632,Z7064,Z2632,Z2632⟩⟩,⟨⟨Z298,Z3750,Z298,Z298⟩,⟨(R u21 Z1102 21),Z5072,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1895 101),Z6609,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,Z7242,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z550 91),Z4128,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨(R Z2168 u98 98),Z6775,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2982 121),(R Z7391 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4320,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1506,Z5661,Z1506,Z1506⟩,⟨Z2415,(R (R Z6910 u44 44) u108 108),Z2415,Z2415⟩,⟨(R Z3258 u128 128),(R (R (R Z7749 u44 44) u98 98) u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z4592,Z934,Z934⟩,⟨Z1736,Z6219,Z1736,Z1736⟩,⟨Z2662,(R Z7129 u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3789,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5100,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1960 37),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2865 56),Z7267,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z593,Z4164,Z593,Z593⟩,⟨(R u91 Z1387 91),Z5380,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),(R Z6839 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3093,Z7534,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z755 80),Z4362,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1522,Z5771,Z1522,Z1522⟩,⟨Z2449,Z6956,Z2449,Z2449⟩,⟨Z3276,(R (R Z7765 u98 98) u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z995 24),Z4668,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1815,Z6285,Z1815,Z1815⟩,⟨(R Z2696 u120 120),(R Z7151 u128 128),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5131,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u101 Z1999 101),Z6725,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),(R Z7291 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,Z4206,Z647,Z647⟩,⟨(R u91 Z1421 91),Z5457,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R (R Z6856 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u121 Z3143 121),(R (R (R Z7690 u44 44) u98 98) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4422,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1540,Z5963,Z1540,Z1540⟩,⟨Z2547,Z7005,Z2547,Z2547⟩,⟨Z3337,Z7783,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R (R Z7819 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z894,Z4506,Z894,Z894⟩,⟨(R u27 Z1571 27),(R Z6064 u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2588 u98 98),(R Z7036 u128 128),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z191,Z3713,Z191,Z191⟩,⟨(R u21 Z1060 21),Z4914,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6550 u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2771,Z7184,Z2771,Z2771⟩⟩,⟨⟨Z509,Z4076,Z509,Z509⟩,⟨Z1329,Z5176,Z1329,Z1329⟩,⟨Z2122,Z6758,Z2122,Z2122⟩,⟨(R u57 Z2954 57),Z7371,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4272,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1489,Z5596,Z1489,Z1489⟩,⟨Z2380,Z6881,Z2380,Z2380⟩,⟨(R Z3205 u128 128),(R Z7737 u98 98),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R Z7845 u128 128),(R u65 Z33 65)⟩,⟨Z921,Z4552,Z921,Z921⟩,⟨(R u80 Z1635 80),(R Z6168 u128 128),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2644,Z7087,Z2644,Z2644⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3760,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1107 24),Z5076,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1899 101),Z6616,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2811 56),(R Z7249 u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4136,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1365 27),Z5340,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2207,(R Z6796 u98 98),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7519,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z715,Z4328,Z715,Z715⟩,⟨Z1510,Z5710,Z1510,Z1510⟩,⟨Z2424,(R Z6916 u128 128),Z2424,Z2424⟩,⟨Z3263,(R (R (R (R Z7753 u44 44) u98 98) u108 108) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z944 27),Z4612,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1786,Z6237,Z1786,Z1786⟩,⟨Z2671,(R Z7133 u98 98),Z2671,Z2671⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5112,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z1971 37),Z6660,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u24 Z2869 24) 56),(R Z7271 u128 128),(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨Z605,Z4178,Z605,Z605⟩,⟨(R u91 Z1391 91),Z5409,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),(R Z6843 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3102 u108 108),Z7541,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z760 80),Z4372,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1527,Z5778,Z1527,Z1527⟩,⟨Z2463,Z6986,Z2463,Z2463⟩,⟨Z3280,(R (R Z7769 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z4684,Z1005,Z1005⟩,⟨Z1821,Z6368,Z1821,Z1821⟩,⟨(R u37 Z2703 37),(R (R Z7155 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨(R u24 Z1212 24),Z5137,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 Z2028 56),Z6732,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2933 121),Z7312,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z666,Z4220,Z666,Z666⟩,⟨(R u91 Z1425 91),Z5466,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R Z6862 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3155,(R Z7695 u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4432,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1544,Z5986,Z1544,Z1544⟩,⟨Z2557,Z7011,Z2557,Z2557⟩,⟨Z3352,(R Z7795 u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R (R Z7823 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z904,Z4520,Z904,Z904⟩,⟨(R u91 Z1585 91),Z6086,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2593 u98 98),(R (R Z7046 u44 44) u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4980,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1885 37),(R Z6562 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2796,Z7206,Z2796,Z2796⟩⟩,⟨⟨(R u27 Z518 27),Z4098,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1347,Z5190,Z1347,Z1347⟩,⟨Z2137,Z6762,Z2137,Z2137⟩,⟨(R u121 Z2974 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z703,Z4290,Z703,Z703⟩,⟨(R Z1498 u85 85),Z5606,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,(R (R Z6894 u44 44) u108 108),Z2389,Z2389⟩,⟨(R Z3210 u128 128),(R (R (R Z7741 u44 44) u98 98) u108 108),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z4568,Z926,Z926⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6201,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,(R Z7094 u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u72 Z334 72),Z3775,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u24 Z1111 24),Z5081,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1904 101),(R (R Z6633 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2853 u120 120),(R Z7254 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z579,Z4146,Z579,Z579⟩,⟨(R u91 Z1378 91),Z5353,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2219 u108 108),Z6800,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7525 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z724,Z4336,Z724,Z724⟩,⟨Z1514,Z5737,Z1514,Z1514⟩,⟨Z2431,(R (R Z6925 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3268,(R Z7757 u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3602,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),Z4644,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1799,Z6261,Z1799,Z1799⟩,⟨Z2682,(R (R Z7138 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z429,Z3840,Z429,Z429⟩,⟨(R u21 Z1164 21),Z5117,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1985 101),Z6675,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R (R Z7275 u44 44) u108 108),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨Z619,Z4186,Z619,Z619⟩,⟨(R u27 Z1396 27),Z5436,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),(R (R Z6847 u98 98) u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R (R Z7548 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z776,Z4388,Z776,Z776⟩,⟨Z1531,Z5850,Z1531,Z1531⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6993 u98 98),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u56 Z3284 56),(R Z7775 u128 128),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨Z1019,Z4692,Z1019,Z1019⟩,⟨Z1828,Z6377,Z1828,Z1828⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7160,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5145,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u72 Z2052 72),(R (R Z6741 u44 44) u108 108),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u121 Z2939 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z671,Z4244,Z671,Z671⟩,⟨(R u91 Z1429 91),Z5491,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2358,(R (R Z6866 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3174,(R (R Z7705 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨(R u80 Z822 80),Z4448,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1548,(R (R Z6001 u44 44) u108 108),Z1548,Z1548⟩,⟨Z2562,(R (R Z7017 u44 44) u108 108),Z2562,Z2562⟩,⟨Z3373,(R (R Z7799 u44 44) u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R (R Z7827 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z909,Z4530,Z909,Z909⟩,⟨(R u91 Z1592 91),(R Z6099 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2620,Z7051,Z2620,Z2620⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3743,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z5020,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u101 Z1891 101),(R (R Z6601 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2800 u120 120),Z7212,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4122,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1352,Z5215,Z1352,Z1352⟩,⟨Z2162,Z6771,Z2162,Z2162⟩,⟨(R u121 Z2978 121),(R (R (R Z7382 u44 44) u108 108) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z707,Z4312,Z707,Z707⟩,⟨Z1502,Z5616,Z1502,Z1502⟩,⟨Z2404,Z6906,Z2404,Z2404⟩,⟨Z3237,(R Z7745 u98 98),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z4584,Z930,Z930⟩,⟨Z1726,(R (R Z6206 u44 44) u108 108),Z1726,Z1726⟩,⟨(R u56 Z2654 56),Z7122,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u72 Z383 72),Z3783,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1139,Z5090,Z1139,Z1139⟩,⟨(R u101 Z1940 101),(R (R Z6644 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2861 56),Z7261,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z589 u44 44),Z4154,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1382 91),Z5375,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,(R (R Z6832 u44 44) u108 108),Z2276,Z2276⟩,⟨Z3074,(R (R Z7530 u98 98) u128 128),Z3074,Z3074⟩⟩,⟨⟨(R u80 Z751 80),Z4348,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1518,Z5754,Z1518,Z1518⟩,⟨Z2435,Z6948,Z2435,Z2435⟩,⟨(R u56 Z3272 56),(R Z7761 u98 98),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),Z4656,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1811,(R (R Z6267 u44 44) u108 108),Z1811,Z1811⟩,⟨Z2689,(R Z7144 u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5124,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),(R Z6721 u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R u24 Z2879 24) 56),(R Z7282 u128 128),(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R Z640 u5 5),Z4196,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1401 27),Z5447,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2325,Z6851,Z2325,Z2325⟩,⟨(R u121 Z3136 121),(R Z7556 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4400,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1535,Z5890,Z1535,Z1535⟩,⟨(R u57 Z2499 57),(R Z6998 u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3321,(R (R Z7779 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3663,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1036 u88 88),Z4724,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1837,(R (R Z6507 u44 44) u108 108),Z1837,Z1837⟩,⟨(R u101 Z2732 101),(R Z7169 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z495,Z4050,Z495,Z495⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5154,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2093 121),(R Z6747 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z679,Z4252,Z679,Z679⟩,⟨(R u21 Z1455 21),Z5509,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2368,Z6870,Z2368,Z2368⟩,⟨Z3183,(R (R Z7715 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4470,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1552,Z6007,Z1552,Z1552⟩,⟨Z2567,(R (R (R Z7021 u44 44) u108 108) u128 128),Z2567,Z2567⟩,⟨Z3380,Z7804,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3390,(R Z7816 u128 128),(R u1 Z9 1)⟩,⟨(R u65 Z872 65),Z4490,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1565 27),Z6034,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,(R Z7030 u128 128),Z2580,Z2580⟩⟩,⟨⟨(R u72 Z184 72),Z3692,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 Z1044 21),Z4908,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R (R Z6542 u44 44) u98 98) u108 108),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2753,Z7180,Z2753,Z2753⟩⟩,⟨⟨Z506,Z4064,Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5165,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2109 121),Z6755,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),(R (R Z7363 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z690,Z4264,Z690,Z690⟩,⟨Z1476,Z5587,Z1476,Z1476⟩,⟨Z2377,(R Z6877 u128 128),Z2377,Z2377⟩,⟨Z3202,(R (R (R Z7734 u44 44) u98 98) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R (R (R Z7832 u44 44) u108 108) u128 128),(R u65 Z30 65)⟩,⟨Z916,Z4546,Z916,Z916⟩,⟨(R u24 Z1608 24),(R (R Z6142 u44 44) u108 108),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2639,Z7066,Z2639,Z2639⟩⟩,⟨⟨Z300,Z3752,Z300,Z300⟩,⟨(R u21 Z1103 21),Z5073,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1896 101),Z6610,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2805 u120 120),Z7244,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4130,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1357,Z5276,Z1357,Z1357⟩,⟨(R (R Z2169 u98 98) u108 108),Z6776,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2998,(R Z7394 u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z712 80),Z4322,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1507,Z5670,Z1507,Z1507⟩,⟨Z2416,Z6911,Z2416,Z2416⟩,⟨(R Z3259 u128 128),(R (R (R Z7750 u44 44) u98 98) u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z4596,Z935,Z935⟩,⟨(R Z1737 u38 38),Z6220,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2664 56),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3792,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5103,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1962 37),(R (R (R Z6651 u44 44) u108 108) u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u24 Z2866 24) 56),Z7268,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u80 Z596 80),Z4166,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1388 91),Z5381,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R Z6840 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7538 u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4364,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1524,Z5772,Z1524,Z1524⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6958 u128 128),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3277,(R Z7766 u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1001 24),Z4670,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1817,(R Z6289 u128 128),Z1817,Z1817⟩,⟨(R Z2698 u120 120),(R (R Z7152 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z462,Z3864,Z462,Z462⟩,⟨(R u24 Z1206 24),Z5132,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2000 101),Z6727,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2930 121),(R Z7292 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z650,Z4210,Z650,Z650⟩,⟨(R u91 Z1422 91),Z5462,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,Z6857,Z2345,Z2345⟩,⟨(R u121 Z3144 121),(R Z7691 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4424,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1541,Z5965,Z1541,Z1541⟩,⟨Z2551,(R Z7008 u128 128),Z2551,Z2551⟩,⟨Z3339,(R Z7786 u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3432,(R (R Z7820 u44 44) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4508,Z896,Z896⟩,⟨(R u27 Z1572 27),Z6070,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2590 u98 98),(R Z7043 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3715,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4919,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1879 37),(R Z6554 u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,Z7186,Z2784,Z2784⟩⟩,⟨⟨Z510,Z4080,Z510,Z510⟩,⟨Z1330,Z5177,Z1330,Z1330⟩,⟨Z2126,Z6759,Z2126,Z2126⟩,⟨(R u57 Z2955 57),Z7373,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4276,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1494 u85 85),Z5599,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2381,(R Z6882 u128 128),Z2381,Z2381⟩,⟨(R Z3206 u128 128),(R Z7738 u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z7850 u128 128),(R u65 Z34 65)⟩,⟨Z922,Z4556,Z922,Z922⟩,⟨(R u80 Z1644 80),Z6189,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2646,(R (R Z7088 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3762,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1108 24),Z5077,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1901 101),Z6618,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2813 56),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z560,Z4140,Z560,Z560⟩,⟨(R u27 Z1372 27),Z5341,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2211,Z6797,Z2211,Z2211⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7522 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z716,Z4330,Z716,Z716⟩,⟨Z1511,Z5716,Z1511,Z1511⟩,⟨Z2427,Z6921,Z2427,Z2427⟩,⟨Z3265,(R Z7754 u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z945 27),Z4614,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1787,Z6249,Z1787,Z1787⟩,⟨Z2675,(R Z7134 u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z408 1),Z3833,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5113,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z1972 37),Z6665,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u24 Z2872 24) 56),(R (R Z7272 u44 44) u108 108),(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R u80 Z608 80),Z4180,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1393 91),Z5431,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),(R Z6844 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7545 u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z764,Z4376,Z764,Z764⟩,⟨Z1528,Z5780,Z1528,Z1528⟩,⟨(R u80 Z2465 80),Z6988,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R u56 Z3281 56),Z7770,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),Z4686,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1822,Z6370,Z1822,Z1822⟩,⟨(R u37 Z2706 37),(R (R Z7156 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5138,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6737,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),(R (R Z7313 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z668,Z4228,Z668,Z668⟩,⟨(R u91 Z1426 91),Z5472,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R (R Z6863 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3158,(R (R Z7696 u98 98) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z819 80),Z4436,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1545,(R Z5990 u98 98),Z1545,Z1545⟩,⟨Z2558,Z7012,Z2558,Z2558⟩,⟨Z3353,(R Z7796 u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R (R Z7824 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z906,Z4524,Z906,Z906⟩,⟨(R u91 Z1586 91),Z6088,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z7048,Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3721,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6566 u98 98) u128 128),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2797,Z7207,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z520 27),Z4112,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1348,Z5196,Z1348,Z1348⟩,⟨(R Z2138 u44 44),(R Z6763 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z704,Z4292,Z704,Z704⟩,⟨(R Z1499 u85 85),Z5608,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,Z6897,Z2392,Z2392⟩,⟨Z3211,(R Z7742 u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z4572,Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6202,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2651,(R Z7118 u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z335 72),Z3776,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1112,Z5082,Z1112,Z1112⟩,⟨(R u101 Z1933 101),(R (R Z6635 u44 44) u108 108),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2855 u120 120),(R Z7255 u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4148,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1379 91),Z5361,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2220 u108 108),Z6803,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7526 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z738,Z4342,Z738,Z738⟩,⟨Z1515,Z5750,Z1515,Z1515⟩,⟨Z2432,Z6926,Z2432,Z2432⟩,⟨(R u56 Z3269 56),(R (R Z7758 u98 98) u128 128),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3603,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z970 91),Z4648,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1800,Z6262,Z1800,Z1800⟩,⟨Z2683,Z7139,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z434 65),Z3841,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,Z5118,Z1193,Z1193⟩,⟨(R u101 Z1986 101),Z6696,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u56 Z2876 56),(R (R Z7276 u44 44) u108 108),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z621,Z4188,Z621,Z621⟩,⟨(R u27 Z1397 27),Z5441,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z6848,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R (R Z7549 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4390,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1532,Z5851,Z1532,Z1532⟩,⟨(R u57 Z2490 57),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3317,(R (R Z7776 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨Z1029,Z4700,Z1029,Z1029⟩,⟨Z1830,(R Z6398 u128 128),Z1830,Z1830⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7161,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨Z1254,Z5146,Z1254,Z1254⟩,⟨(R u72 Z2055 72),Z6742,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2940 121),Z7347,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z676,Z4246,Z676,Z676⟩,⟨(R u91 Z1430 91),Z5492,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,(R (R Z6867 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3179,(R (R Z7712 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4460,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1549,(R (R Z6002 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2563,(R (R Z7018 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3375,(R (R Z7800 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R (R Z7828 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z910,Z4532,Z910,Z910⟩,⟨(R u91 Z1596 91),(R Z6100 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2621,(R Z7052 u128 128),Z2621,Z2621⟩⟩,⟨⟨(R u72 Z284 72),Z3745,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5060,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u101 Z1892 101),(R (R Z6602 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2801 u120 120),(R Z7214 u128 128),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4124,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1353,Z5220,Z1353,Z1353⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6772 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),Z7384,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4314,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1503,Z5636,Z1503,Z1503⟩,⟨Z2409,(R Z6907 u98 98),Z2409,Z2409⟩,⟨Z3251,(R Z7746 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z4586,Z931,Z931⟩,⟨(R Z1733 u38 38),Z6209,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u56 Z2658 56),Z7124,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3784,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1140,Z5091,Z1140,Z1140⟩,⟨(R u101 Z1941 101),(R (R Z6645 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2862 56),(R Z7264 u128 128),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4156,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1383 91),Z5376,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2278 37),Z6833,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3075 u44 44),Z7531,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u80 Z752 80),Z4350,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1519,Z5758,Z1519,Z1519⟩,⟨Z2437,(R Z6949 u98 98),Z2437,Z2437⟩,⟨(R u56 Z3273 56),(R (R Z7762 u98 98) u128 128),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),Z4662,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1812,(R (R Z6268 u44 44) u108 108),Z1812,Z1812⟩,⟨Z2693,(R (R Z7145 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5125,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z6722,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2916 57),Z7283,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4198,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1402 27),Z5451,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2329,Z6852,Z2329,Z2329⟩,⟨(R u121 Z3137 121),Z7564,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4412,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1537,Z5910,Z1537,Z1537⟩,⟨(R u121 Z2516 121),(R (R Z7000 u98 98) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3322,(R (R Z7780 u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3670,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1037 u88 88),Z4726,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1850,Z6509,Z1850,Z1850⟩,⟨(R u101 Z2734 101),(R Z7171 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z497,Z4052,Z497,Z497⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5155,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2096 121),Z6748,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2945 121),(R Z7356 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z680,Z4254,Z680,Z680⟩,⟨(R u21 Z1461 21),Z5519,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2369,Z6871,Z2369,Z2369⟩,⟨Z3192,(R (R Z7716 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4472,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1554 27),Z6017,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2568,Z7022,Z2568,Z2568⟩,⟨Z3382,Z7806,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31191 ok31191)
