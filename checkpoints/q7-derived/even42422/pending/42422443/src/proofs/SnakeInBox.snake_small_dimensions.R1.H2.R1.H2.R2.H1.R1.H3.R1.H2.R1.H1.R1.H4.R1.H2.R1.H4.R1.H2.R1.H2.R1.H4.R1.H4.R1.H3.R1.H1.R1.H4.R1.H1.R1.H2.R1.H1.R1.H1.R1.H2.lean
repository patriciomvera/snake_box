import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 16040583343) (lf 9371972920119112007752) (lf 16040583343) (lf 16040583343)) (node (lf 64327135043605) (lf 882783597659455502) (lf 64327135043605) (lf 64327135043605)) (lf 2105583)) (node (node (lf 918828891447050372) (lf 16912449603) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825541145) (lf 846775147242684452) (lf 3825541145) (lf 3825541145)) (node (lf 14967087323) (lf 999906875724660804) (lf 14967087323) (lf 14967087323)) (lf 16980598971)) (node (node (lf 828750302635278484) (lf 1135017070347386952) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819226783) (lf 127553281785876) (lf 12819226783) (lf 12819226783)) (lf 15101321377) (lf 17249018049)) (node (node (lf 55528894308389) (lf 8412499016312405999656) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477237857281687620) (lf 129755526299716) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 57731273498665) (lf 3440955))) (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 483379) (lf 10737836064) (lf 483379) (lf 483379)) (node (lf 121510330671253) (lf 1153002877057892372) (lf 121510330671253) (lf 121510330671253)) (lf 1859763)) (node (node (lf 1204243) (lf 1144021519011135528) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 990900781685899334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846489067610) (lf 1071977664975962192) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 139105067180253)) (node (node (lf 52229017165851) (lf 1144037463741677664) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197728441) (lf 140747824168986) (lf 141300197728441) (lf 141300197728441)) (lf 55531981545509) (lf 3162383)) (node (node (lf 3154452519) (lf 1135009372222488634) (lf 3154452519) (lf 3154452519)) (node (lf 1695939) (lf 122060555403356) (lf 1695939) (lf 1695939)) (lf 136904835915977) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3309953) (lf 2483200005) (lf 2483200005)) (node (lf 134702591025301) (lf 13288529990) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101255893) (lf 1062937480238071840) (lf 15101255893) (lf 15101255893)) (lf 16712114357)) (node (node (lf 810731505810817156) (lf 1026927929101942830) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1423205656064114740) (lf 9395896332) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 105784551419033653416149022) (lf 70927023726687)) (node (node (lf 105014032031887) (lf 11678351406) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 108862657576996) (lf 1613893) (lf 1613893)) (lf 134705812644037) (lf 3162395)) (node (node (lf 1333122668064743462) (lf 1135043457082949752) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7449747535) (lf 7231763265011608305676) (lf 7449747535) (lf 7449747535)) (lf 15906726115) (lf 3244369))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (node (lf 2023609) (lf 15973376110) (lf 2023609) (lf 2023609)) (node (lf 16711950489) (lf 130849266335786) (lf 16711950489) (lf 16711950489)) (lf 70926621122665)) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898681516) (lf 120955809267726) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 53332690051153) (lf 70927023808577)) (node (node (lf 6510092321) (lf 109964048269376) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768226848834) (lf 15972810794) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 108203214755541699262988326) (lf 3162411)) (node (node (lf 15906218149) (lf 9371810782835944980538) (lf 15906218149) (lf 15906218149)) (node (lf 5436465225) (lf 8117450174931155845132) (lf 5436465225) (lf 5436465225)) (lf 9298226494919463764140) (lf 3293533)))) (node (node (node (node (lf 548869) (lf 3309933) (lf 548869) (lf 548869)) (node (lf 1071961176664227982) (lf 9298276031209849946212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 8781650056275731136526) (lf 14295916741) (lf 14295916741)) (lf 140753462198504)) (node (node (lf 3154370575) (lf 1026927928028200990) (lf 3154370575) (lf 3154370575)) (node (lf 12416622761) (lf 135800692539428) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 1153029265336959044) (lf 14967070931) (lf 14967070931)) (lf 16846250171)) (node (node (lf 10404368998033136959498) (lf 1035944475614822484) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 70922862567457) (lf 87971265249306) (lf 70922862567457) (lf 70922862567457)) (lf 141302345474209) (lf 3293443)) (node (node (lf 99517413499043) (lf 9298185926231953539112) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012101) (lf 120959567364166) (lf 15638012101) (lf 15638012101)) (lf 66527500738633) (lf 3326269))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 11006271524) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 882790194729222170) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 10403094675) (lf 123156845822019) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844221082) (lf 135805658841168) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344076) (lf 1062977062656868432) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224653533)) (node (node (lf 52228882915343) (lf 1144039662764933220) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526433) (lf 107762877497376) (lf 12953526433) (lf 12953526433)) (lf 57731139018789) (lf 3440913)) (node (node (lf 15503532199) (lf 1135012670757371968) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 140752253354076) (lf 1925315) (lf 1925315)) (lf 136904835899561) (lf 3227975))) (node (node (node (lf 11074117765) (lf 900827138058944536) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759972) (lf 974928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255881) (lf 1044925280483409956) (lf 15101255881) (lf 15101255881)) (lf 16443547861)) (node (node (lf 954862087049461892) (lf 1144009971319988270) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399665325) (lf 129751768203276) (lf 103916399665325) (lf 103916399665325)) (lf 123710025162911) (lf 140204578824415)) (node (node (lf 7010483411371519295630) (lf 15033794656) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953940559313576148996) (lf 127554355527716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 134706081079461) (lf 3293467)) (node (node (lf 12416524453) (lf 8412553062806469427246) (lf 12416524453) (lf 12416524453)) (node (lf 5302181903) (lf 6936696424625011425292) (lf 5302181903) (lf 5302181903)) (lf 1126030764565946594) (lf 3375445))) (node (node (node (lf 13356032135) (lf 13422911560) (lf 13356032135) (lf 13356032135)) (node (lf 1564839) (lf 806234502648332300) (lf 1564839) (lf 1564839)) (node (lf 1117015867253227672) (lf 1153051255569743914) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 13872496543863466164280)) (node (node (lf 31338296188949) (lf 1008913531800387648) (lf 31338296188949) (lf 31338296188949)) (node (lf 8523358271) (lf 130851414065166) (lf 8523358271) (lf 8523358271)) (lf 53332689952801) (lf 70926620958785)) (node (node (lf 123158188531870) (lf 123158724870216) (lf 123158188531870) (lf 123158188531870)) (node (lf 127008023060679) (lf 12617121852) (lf 127008023060679) (lf 127008023060679)) (lf 131407277777095) (lf 3309867)) (node (node (lf 103915460010125) (lf 9150485886046581620800) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 8560280119092047478796) (lf 6107603027) (lf 6107603027)) (lf 13503516619794991923246) (lf 3277151)))) (node (node (node (node (lf 548871) (lf 3244399) (lf 548871) (lf 548871)) (node (lf 1433769) (lf 9396215820) (lf 1433769) (lf 1433769)) (node (lf 117112149942421) (lf 81369229508628) (lf 117112149942421) (lf 117112149942421)) (lf 2007267)) (node (node (lf 927837190347636870) (lf 878307491728326696) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16711622825) (lf 882808893070671932) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 990900775847329862) (lf 16846119067) (lf 16846119067)) (lf 70926889607277)) (node (node (lf 102815008776339) (lf 1026938375871692886) (lf 102815008776339) (lf 102815008776339)) (node (lf 11806492703664705601568) (lf 107762474844186) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 15504023779) (lf 3547567)) (node (node (lf 125906229436549) (lf 864790096044884020) (lf 125906229436549) (lf 125906229436549)) (node (lf 745539) (lf 130855172161606) (lf 745539) (lf 745539)) (lf 13282196222757368004680) (lf 3440961))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 1466410) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419007622332438) (lf 1062934181703188506) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 136350985551939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 81373255860236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135028616763703500) (lf 8781650099156684619868) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 139104664395965)) (node (node (lf 122606352326811) (lf 1135043458626453624) (lf 122606352326811) (lf 122606352326811)) (node (lf 565315) (lf 122056528871456) (lf 565315) (lf 565315)) (lf 130307766132963) (lf 3277077)) (node (node (lf 15503581351) (lf 1117002670294368328) (lf 15503581351) (lf 15503581351)) (node (lf 15906480325) (lf 140752387571806) (lf 15906480325) (lf 15906480325)) (lf 1925227) (lf 3162443))) (node (node (node (lf 13221798021) (lf 1135014318682636312) (lf 13221798021) (lf 13221798021)) (node (lf 516153) (lf 14899634270) (lf 516153) (lf 516153)) (node (lf 15101239497) (lf 9445777891021384646692) (lf 15101239497) (lf 15101239497)) (lf 1040503)) (node (node (lf 1677910023) (lf 1008913530995081268) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472885) (lf 84671925010446) (lf 139101174472885) (lf 139101174472885)) (lf 140202699579551) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 17047060606) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 12616957994) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9003074085041039229092) (lf 3227941)) (node (node (lf 1044936279962468516) (lf 8486403089496225153070) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14966972615) (lf 882782497342308364) (lf 14966972615) (lf 14966972615)) (lf 200119438647402) (lf 3408215))) (node (node (node (lf 352267) (lf 14362894422) (lf 352267) (lf 352267)) (node (lf 9076653869361316282518) (lf 891811142442729492) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 9445615774628938547260) (lf 1794139) (lf 1794139)) (lf 9445854497302812360888)) (node (node (lf 1261038684137005076) (lf 1135014321366990912) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4228243487) (lf 90169885884436) (lf 4228243487) (lf 4228243487)) (lf 70925010313249) (lf 141304359002361)) (node (node (lf 2885984291) (lf 125358553464916) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 129754989428796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9076870068535266394310) (lf 3424565)) (node (node (lf 1062952877763625100) (lf 8486466154184659615816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 8781695091172493295628) (lf 14430134419) (lf 14430134419)) (lf 16040911023) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1581225) (lf 12013699092) (lf 1581225) (lf 1581225)) (node (lf 16443416773) (lf 8707745989688981749780) (lf 16443416773) (lf 16443416773)) (lf 2056419)) (node (node (lf 5435940877) (lf 1026927928699289640) (lf 5435940877) (lf 5435940877)) (node (lf 33539064422427) (lf 107760126132292) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605909) (lf 8560280150977884684358) (lf 68725718605909) (lf 68725718605909)) (lf 70926889361469)) (node (node (lf 981886983751221386) (lf 1026943873429831776) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691421857) (lf 122056126218266) (lf 106115691421857) (lf 106115691421857)) (lf 1876069) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 1135006073687605300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695949) (lf 15570108496) (lf 1695949) (lf 1695949)) (lf 128108608659625) (lf 3178821))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 93091568025196665124454420) (lf 13154803780) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967038151) (lf 7305757417884556427296) (lf 14967038151) (lf 14967038151)) (lf 7852433461)) (node (node (lf 10182981044251920580612) (lf 139651064365182) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723570860085) (lf 9395585036) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 9445804950002544263272) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513899808129212)) (node (node (lf 122606352326799) (lf 138548666662936) (lf 122606352326799) (lf 122606352326799)) (node (lf 1614019) (lf 140748226822176) (lf 1614019) (lf 1614019)) (lf 125909316706469) (lf 3424537)) (node (node (lf 1333096278779019300) (lf 1144037462198173792) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 15906480269) (lf 130857722298476) (lf 15906480269) (lf 15906480269)) (lf 8255299691) (lf 3293515))) (node (node (node (lf 2617368583) (lf 1409091) (lf 2617368583) (lf 2617368583)) (node (lf 1515699) (lf 15838576691) (lf 1515699) (lf 1515699)) (node (lf 14295834777) (lf 1153030364848504874) (lf 14295834777) (lf 14295834777)) (lf 2089207)) (node (node (lf 10671546515) (lf 1144021519816441908) (lf 10671546515) (lf 10671546515)) (node (lf 9298023808194401697964) (lf 103363622961166) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9371954918371161129118) (lf 70927023841401)) (node (node (lf 6509830175) (lf 123157382692916) (lf 6509830175) (lf 6509830175)) (node (lf 8412670172895966150788) (lf 14764703786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9003074085041038983332) (lf 3375401)) (node (node (lf 10994736881380318601226) (lf 8486367063997741006900) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14966972559) (lf 8560136003903971360780) (lf 14966972559) (lf 14966972559)) (lf 16980484325) (lf 3178845))) (node (node (node (lf 1155085) (lf 15302418532) (lf 1155085) (lf 1155085)) (node (lf 8120639541) (lf 87966299349024) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 8560289152679581302844) (lf 6241869851) (lf 6241869851)) (lf 8523833403)) (node (node (lf 101715631349909) (lf 1008916280780783688) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114341567) (lf 108861583835156) (lf 17114341567) (lf 17114341567)) (lf 15101321437) (lf 17249067233)) (node (node (lf 15235063971) (lf 126459138850916) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 13153992772) (lf 57729259987013) (lf 57729259987013)) (lf 9076870067985174806694) (lf 3424567)) (node (node (lf 61026049810447) (lf 9371954905720602493000) (lf 61026049810447) (lf 61026049810447)) (node (lf 46734814781461) (lf 1071934784022069262) (lf 46734814781461) (lf 46734814781461)) (lf 9372022478413690945710) (lf 3457381))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 16040452239) (lf 9150620998433449492552) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509879364) (lf 8117450176030667472910) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1941737)) (node (node (lf 112161729912970) (lf 16913031292) (lf 112161729912970) (lf 112161729912970)) (node (lf 8120639529) (lf 882803944261713956) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 1044942872669454404) (lf 14832853203) (lf 14832853203)) (lf 17114816747)) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 129752305074196) (lf 17114325167) (lf 17114325167)) (lf 141302345490593) (lf 9482770506747171569856)) (node (node (lf 10773132748219717271556) (lf 8412616109902717845544) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 130855037943876) (lf 13490512069) (lf 13490512069)) (lf 66527500755017) (lf 3244349))) (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 12013797408) (lf 417827) (lf 417827)) (node (lf 134705007206549) (lf 738675006653104154) (lf 134705007206549) (lf 134705007206549)) (lf 1728691)) (node (node (lf 1812111379) (lf 105564659540032) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559963) (lf 1044943977214443590) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846287716436) (lf 1153042459476590672) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 139105067049149)) (node (node (lf 52229017165839) (lf 1035953271707844708) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559201) (lf 90170691190816) (lf 12953559201) (lf 12953559201)) (lf 59930430971973) (lf 3211535)) (node (node (lf 2751782919) (lf 900825490133680192) (lf 2751782919) (lf 2751782919)) (node (lf 1794255) (lf 127558113624156) (lf 1794255) (lf 1794255)) (lf 16712016101) (lf 3342661))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (node (lf 103915996881045) (lf 16577511494) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150857) (lf 882795692287361060) (lf 14430150857) (lf 14430150857)) (lf 16980549861)) (node (node (lf 954846693886673028) (lf 1035935128356700206) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1423205656265465908) (lf 120955675049996) (lf 1423205656265465908) (lf 1423205656265465908)) (lf 105785658228184424664121374) (lf 115457138711704186634747966)) (node (node (lf 122606218076303) (lf 12081004596) (lf 122606218076303) (lf 122606218076303)) (node (lf 55531042054213) (lf 11006509092) (lf 55531042054213) (lf 55531042054213)) (lf 134705812644005) (lf 3195163)) (node (node (lf 1333122668064743460) (lf 1144050656337707128) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 5436465167) (lf 8190993956846249820172) (lf 5436465167) (lf 5436465167)) (lf 16846266603) (lf 3260753))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (node (lf 1564851) (lf 16577839214) (lf 1564851) (lf 1564851)) (node (lf 16711753881) (lf 140746078945322) (lf 16711753881) (lf 16711753881)) (lf 13872528070710259515496)) (node (node (lf 7895918115861830975622) (lf 1144021520219095098) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592315) (lf 122055320911886) (lf 4362592315) (lf 4362592315)) (lf 70925010329693) (lf 70927023611969)) (node (node (lf 105563922088088) (lf 136352327729216) (lf 105563922088088) (lf 105563922088088)) (node (lf 98530627489893313900199942) (lf 17180917802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 108203214782563847118569510) (lf 3195179)) (node (node (lf 12684992653) (lf 8486403096093294919738) (lf 12684992653) (lf 12684992653)) (node (lf 6510223433) (lf 8560172032700990390284) (lf 6510223433) (lf 6510223433)) (lf 1957999) (lf 3342685)))) (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 12953444525) (lf 9372063007504822370404) (lf 12953444525) (lf 12953444525)) (node (lf 14295916693) (lf 7231817312605183361044) (lf 14295916693) (lf 14295916693)) (lf 958563)) (node (node (lf 81605370723245044522893318) (lf 1116999920575774750) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622745) (lf 1153019921904435236) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 8560280149878373056580) (lf 16846151899) (lf 16846151899)) (lf 16846119099)) (node (node (lf 10404369013426501148682) (lf 1117009268907638868) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11806208975238779568160) (lf 90170288537626) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 17248821409) (lf 3318163)) (node (node (lf 125906229436579) (lf 9371972902526925963304) (lf 125906229436579) (lf 125906229436579)) (node (lf 127556839325892) (lf 122059079008326) (lf 127556839325892) (lf 127556839325892)) (lf 66527500738601) (lf 3350935))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 1466515) (lf 12013830180) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 891797393983979546) (lf 52232641372183) (lf 52232641372183)) (lf 8121131109)) (node (node (lf 14161191059) (lf 123158389948512) (lf 14161191059) (lf 14161191059)) (node (lf 1126004373065261234) (lf 1044956071842349148) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008927827197329612) (lf 1071986461069115472) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 141304224653501)) (node (node (lf 88521357615255) (lf 1117019164512288870) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197695649) (lf 108862389141536) (lf 141300197695649) (lf 141300197695649)) (lf 64328745918533) (lf 3178773)) (node (node (lf 11745419427) (lf 1144019870012129344) (lf 11745419427) (lf 11745419427)) (node (lf 1925339) (lf 127558247841886) (lf 1925339) (lf 1925339)) (lf 16712016073) (lf 3293511))) (node (node (node (lf 13221601413) (lf 954870333587488792) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424759956) (lf 2023504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950551) (lf 1062939679261327396) (lf 16711950551) (lf 16711950551)) (lf 16443547829)) (node (node (lf 954862087250813060) (lf 837768491234181172) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139100906021045) (lf 130851279847436) (lf 139100906021045) (lf 139100906021045)) (lf 123710025097375) (lf 140203773386943)) (node (node (lf 8191210140627843104918) (lf 15436447846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565910645915652) (lf 129753378816036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 130307497435301) (lf 3326235)) (node (node (lf 15637749925) (lf 9150422825756193669166) (lf 15637749925) (lf 15637749925)) (node (lf 7449862223) (lf 8191075021639542636556) (lf 7449862223) (lf 7449862223)) (lf 1941613) (lf 3391829))) (node (node (node (lf 106507) (lf 13422362691) (lf 106507) (lf 106507)) (node (lf 1564823) (lf 846775145632071692) (lf 1564823) (lf 1564823)) (node (lf 1117010369560772760) (lf 7305793462074738245692) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17249018089)) (node (node (lf 1261025489527685140) (lf 1026927930309902400) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4228341807) (lf 140747018862606) (lf 4228341807) (lf 4228341807)) (lf 70925010329633) (lf 14167680482238421467232)) (node (node (lf 1008911880453079192) (lf 125357748158536) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486466157489772093634) (lf 120958896275516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 128108608413863) (lf 3326251)) (node (node (lf 130304812884133) (lf 9298167925027583557696) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107619411) (lf 8781650055176219508748) (lf 6107619411) (lf 6107619411)) (lf 13503584176538449985582) (lf 3293535)))) (node (node (node (node (lf 286739) (lf 3260783) (lf 286739) (lf 286739)) (node (lf 1581231) (lf 16577036300) (lf 1581231) (lf 1581231)) (node (lf 14832804037) (lf 7231970434992514236436) (lf 14832804037) (lf 14832804037)) (lf 2007219)) (node (node (lf 927837191354310794) (lf 900827139132686376) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9150449853405299277976) (lf 891816092325429308) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9224371956933029675162) (lf 999907975236288582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889558125)) (node (node (lf 837756402512576650) (lf 1117010368419266646) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11806492703664705568800) (lf 108861986488346) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 15772475619) (lf 3383707)) (node (node (lf 6641602578041397330052) (lf 954862088592457780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876611) (lf 140750776959046) (lf 876611) (lf 876611)) (lf 13282128667113555558440) (lf 3506497))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337380) (lf 2023466) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248573974) (lf 1071941381092147226) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389566517)) (node (node (lf 1220629) (lf 136352529481848) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 84671790792716) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471756) (lf 9445795936206219739228) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139104127525053)) (node (node (lf 88521357582479) (lf 1144050657881211000) (lf 88521357582479) (lf 88521357582479)) (node (lf 581699) (lf 127554087092256) (lf 581699) (lf 581699)) (lf 128108474425541) (lf 3326229)) (node (node (lf 15503515783) (lf 1144024268058640456) (lf 15503515783) (lf 15503515783)) (node (lf 13758931085) (lf 129757942218856) (lf 13758931085) (lf 13758931085)) (lf 7449976939) (lf 3195211))) (node (node (node (lf 882795696851353733) (lf 1144021517937393688) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 466983) (lf 16577708126) (lf 466983) (lf 466983)) (node (lf 16711950549) (lf 9445795905419894161444) (lf 16711950549) (lf 16711950549)) (lf 974951)) (node (node (lf 5838675991) (lf 1026927929504596020) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472877) (lf 87970459942926) (lf 139101174472877) (lf 139101174472877)) (lf 9371954918371161194702) (lf 9445881518900173848766)) (node (node (lf 35736342749209) (lf 102266661453876) (lf 35736342749209) (lf 35736342749209)) (node (lf 7822338331541218279556) (lf 13153894442) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8707908163813707907236) (lf 3260709)) (node (node (lf 58827026554915) (lf 9150611976940543574062) (lf 58827026554915) (lf 58827026554915)) (node (lf 16040714439) (lf 1152998479011069964) (lf 16040714439) (lf 16040714439)) (lf 1639378441399517284) (lf 3424599))) (node (node (node (lf 1155211) (lf 15033172035) (lf 1155211) (lf 1155211)) (node (lf 4362543157) (lf 806234503587856410) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 8191246184813662093372) (lf 6376104027) (lf 6376104027)) (lf 2056315)) (node (node (lf 88520954929301) (lf 1144021520621748288) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523341871) (lf 9932455956) (lf 8523341871) (lf 8523341871)) (lf 70925010214945) (lf 17249067261)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 130854501072956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9076870068535266394278) (lf 3473717)) (node (node (lf 1433647) (lf 8412724213885960978504) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 7231790287708884205582) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114718383) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 105564794618024) (lf 16577101844) (lf 105564794618024) (lf 105564794618024)) (node (lf 14295802005) (lf 999880487445594132) (lf 14295802005) (lf 14295802005)) (lf 2056403)) (node (node (lf 5436088335) (lf 1035935127954047016) (lf 5436088335) (lf 5436088335)) (node (lf 67624059232299) (lf 1044942877702815812) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057749) (lf 8781650087062056714310) (lf 68725987057749) (lf 68725987057749)) (lf 68726792364093)) (node (node (lf 8043618172539877081226) (lf 1035951072684589152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575585) (lf 127553684439066) (lf 12953575585) (lf 12953575585)) (lf 57731139264581) (lf 3260685)) (node (node (lf 8412526040113556504708) (lf 864793394579767354) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679555) (lf 15838576720) (lf 1679555) (lf 1679555)) (lf 16712016103) (lf 3195205))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447589) (lf 16577495108) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038103) (lf 882793493264105504) (lf 14967038103) (lf 14967038103)) (lf 16980582645)) (node (node (lf 10182981059645083369476) (lf 878307492130979886) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311925) (lf 103363488743436) (lf 68723839311925) (lf 68723839311925)) (lf 69825364451415) (lf 9335178535360133824700)) (node (node (lf 122608365609119) (lf 139648178307096) (lf 122608365609119) (lf 122608365609119)) (node (lf 1630403) (lf 11006197796) (lf 1630403) (lf 1630403)) (lf 134706081112293) (lf 3473689)) (node (node (lf 10920940896786378440740) (lf 1135032461966671972) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695823) (lf 140753327095916) (lf 1695823) (lf 1695823)) (lf 7449960491) (lf 3342667))) (node (node (node (lf 4764852231) (lf 1597612) (lf 4764852231) (lf 4764852231)) (node (lf 1564857) (lf 15839158380) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 122052099571754) (lf 16711852185) (lf 16711852185)) (lf 2023655)) (node (node (lf 14429642899) (lf 900827140340645946) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730676) (lf 107761669537806) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 9371954918370892693662) (lf 70927023841377)) (node (node (lf 4362346521) (lf 125356405981236) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 14898937898) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3424553)) (node (node (lf 10994736881380117200906) (lf 8486403092794760036404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040714383) (lf 8781496932788888633356) (lf 16040714383) (lf 16040714383)) (lf 15906676909) (lf 3195229))) (node (node (node (lf 147335430619140) (lf 15436636262) (lf 147335430619140) (lf 147335430619140)) (node (lf 4362543145) (lf 98417028759584) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 891820483728162884) (lf 8255168603) (lf 8255168603)) (lf 17114833147)) (node (node (lf 10805780629) (lf 1026930679290298440) (lf 10805780629) (lf 10805780629)) (node (lf 12819325103) (lf 9932767252) (lf 12819325103) (lf 12819325103)) (lf 141302345490653) (lf 17249050873)) (node (node (lf 1017911383462019235) (lf 138553766936676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 57729796874311) (lf 120959433146436) (lf 57729796874311) (lf 57729796874311)) (lf 1908841) (lf 3506487)) (node (node (lf 11745419407) (lf 8486529204579442917448) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045637) (lf 7231970431693979353102) (lf 64327672045637) (lf 64327672045637)) (lf 1958125) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 131403384938639) (lf 9298194951023394340936) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 8560172033800502018062) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2105581)) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 891811143516471332) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 1062957271447371844) (lf 16846135515) (lf 16846135515)) (lf 17114816731)) (node (node (lf 50031738707987) (lf 963886881576763476) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325151) (lf 130851816718356) (lf 17114325151) (lf 17114325151)) (lf 17248821469) (lf 3162371)) (node (node (lf 10773348921001831055364) (lf 8486403086197690269736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147973) (lf 140750642741316) (lf 128106595147973) (lf 128106595147973)) (lf 66527500754985) (lf 3277117))) (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1482931) (lf 10738393120) (lf 1482931) (lf 1482931)) (node (lf 134704470204565) (lf 84667764391962) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056518695862450)) (node (node (lf 5570207763) (lf 107215270019136) (lf 5570207763) (lf 5570207763)) (node (lf 138001528627387) (lf 127555362160720) (lf 138001528627387) (lf 138001528627387)) (node (lf 1567320846489067604) (lf 1062971565098647632) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 141304224719069)) (node (node (lf 17044242358287) (lf 1117018065000661092) (lf 17044242358287) (lf 17044242358287)) (node (lf 17248559293) (lf 10737762336) (lf 17248559293) (lf 17248559293)) (lf 59930430971941) (lf 3260687)) (node (node (lf 6912548903) (lf 1035933478955040832) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 129757136912476) (lf 1925327) (lf 1925327)) (lf 15638241481) (lf 3162439))) (node (node (node (lf 4630814725) (lf 107213927677976) (lf 4630814725) (lf 4630814725)) (node (lf 134702859460773) (lf 655411) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711868629) (lf 990882084149657636) (lf 16711868629) (lf 16711868629)) (lf 16980549845)) (node (node (lf 954862087250813074) (lf 1116999921649516590) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115557187765) (lf 122055186694156) (lf 106115557187765) (lf 106115557187765)) (lf 105785658228184424395685918) (lf 115457138711704186634616894)) (node (node (lf 122606218043535) (lf 13423181896) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910847266882) (lf 120957285662756) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 128108474179749) (lf 3244315)) (node (node (lf 11342766245) (lf 1144052855360962684) (lf 11342766245) (lf 11342766245)) (node (lf 6375989319) (lf 8781289767206029213708) (lf 6375989319) (lf 6375989319)) (lf 16040943843) (lf 3293521))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (node (lf 1466535) (lf 17181335680) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227720) (lf 1153042459476590634) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 113643749955258445950943288)) (node (node (lf 1253401) (lf 900827140743299136) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 127552879132686) (lf 4362592303) (lf 4362592303)) (lf 53332690051105) (lf 70926889590849)) (node (node (lf 123156108132504) (lf 138551351017536) (lf 123156108132504) (lf 123156108132504)) (node (lf 98531217785703672605851654) (lf 107764756545596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608643271) (lf 3244331)) (node (node (lf 15906349229) (lf 8412616123096857378880) (lf 15906349229) (lf 15906349229)) (node (lf 1513262256791076936) (lf 8781532961585907662860) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 69826438291503) (lf 3162463)))) (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 1433773) (lf 9395658764) (lf 1433773) (lf 1433773)) (node (lf 121510330785989) (lf 720657309608706068) (lf 121510330785989) (lf 121510330785989)) (lf 111830139851395718072385586)) (node (node (lf 783713206178758790) (lf 1135014319085289502) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711622837) (lf 103366105989162) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 8707854102468317904964) (lf 14967070875) (lf 14967070875)) (lf 9372081034554964132026)) (node (node (lf 10404369013426299748362) (lf 1135023667417153620) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11806492703664705601592) (lf 10335109146) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1153045214564941984) (lf 3326211)) (node (node (lf 125906229469349) (lf 900815594529030190) (lf 125906229469349) (lf 125906229469349)) (node (lf 745551) (lf 127556637229126) (lf 745551) (lf 745551)) (lf 57731139051561) (lf 3375425))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 11006828580) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 8191246166121964421146) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8121131093)) (node (node (lf 10403111059) (lf 125357413204068) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 1044957171353976926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520916) (lf 1153051255569743952) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224522429)) (node (node (lf 88521357615247) (lf 1135033563021803622) (lf 88521357615247) (lf 88521357615247)) (node (lf 17248559265) (lf 10738073632) (lf 17248559265) (lf 17248559265)) (lf 59930162274341) (lf 3195157)) (node (node (lf 15503515811) (lf 1026930677746794568) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226382986) (lf 129757271130206) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16712016041) (lf 3490121))) (node (node (node (lf 11074183301) (lf 1026927927625547800) (lf 11074183301) (lf 11074183301)) (node (lf 9002839869819446395028) (lf 14765416540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255833) (lf 1153011673150914596) (lf 15101255833) (lf 15101255833)) (lf 16443416757)) (node (node (lf 1237015) (lf 878307492533633076) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 140746884644876) (lf 139100906021037) (lf 139100906021037)) (lf 140202833862815) (lf 9445881521099734106334)) (node (node (lf 8191210140627843072142) (lf 16644407416) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112713432342661) (lf 130852890460196) (lf 112713432342661) (lf 112713432342661)) (lf 134705543946405) (lf 3178789)) (node (node (lf 128105521160357) (lf 8412580084404233699374) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989263) (lf 9445453618654073847820) (lf 6375989263) (lf 6375989263)) (lf 1639378441399517284) (lf 3490133))) (node (node (node (lf 122891) (lf 13423370312) (lf 122891) (lf 122891)) (node (lf 2023615) (lf 1112492471449255948) (lf 2023615) (lf 2023615)) (node (lf 1117015867253129368) (lf 8117450201319434911804) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17249018041)) (node (node (lf 10330428900450345598996) (lf 1035935129564659776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228341791) (lf 84672327663636) (lf 4228341791) (lf 4228341791)) (lf 70925010313297) (lf 14167680482238421270592)) (node (node (lf 123158188531864) (lf 126457259802696) (lf 123158188531864) (lf 123158188531864)) (node (lf 7896134315035445444742) (lf 122058407919676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407143526599) (lf 3375413)) (node (node (lf 130303739076749) (lf 9298185939426093072448) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 9445732841830971326476) (lf 14698586323) (lf 14698586323)) (lf 13503584176538181550126) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 1417385) (lf 12013649934) (lf 1417385) (lf 1417385)) (node (lf 16443482325) (lf 882786896194338836) (lf 16443482325) (lf 16443482325)) (lf 2056439)) (node (node (lf 7600842271574514024582) (lf 954870334661230632) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 891820490371940420) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1062958370958999622) (lf 1810525) (lf 1810525)) (lf 70926889492573)) (node (node (lf 981871590588432522) (lf 1135024766928781398) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11806492703664571351072) (lf 10335420442) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 15504007331) (lf 3178765)) (node (node (lf 8412526040113757855906) (lf 1026919682630516788) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876635) (lf 14764703824) (lf 876635) (lf 876635)) (lf 15638257893) (lf 3522881))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 93091568025198314593337364) (lf 12617932860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038163) (lf 738678305187987488) (lf 14967038163) (lf 14967038163)) (lf 7852564565)) (node (node (lf 46732801155093) (lf 138551552737404) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738222026805) (lf 87970325725196) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 8781713150650979549278) (lf 1826911) (lf 1826911)) (lf 9445872513900345131228)) (node (node (lf 122606352326807) (lf 1144052856904466556) (lf 122606352326807) (lf 122606352326807)) (node (lf 680003) (lf 129753110380576) (lf 680003) (lf 680003)) (lf 130307497681093) (lf 3375385)) (node (node (lf 8486285992611741450374) (lf 1026937274816561236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611405) (lf 130857453863016) (lf 15906611405) (lf 15906611405)) (lf 7315742763) (lf 3244363))) (node (node (node (lf 1105927) (lf 13087522846) (lf 1105927) (lf 1105927)) (node (lf 466967) (lf 15570722920) (lf 466967) (lf 466967)) (node (lf 15101239449) (lf 107757508788266) (lf 15101239449) (lf 15101239449)) (lf 974935)) (node (node (lf 5838725143) (lf 1116999922052169780) (lf 5838725143) (lf 5838725143)) (node (lf 139100905971885) (lf 90169483231246) (lf 139100905971885) (lf 139100905971885)) (lf 8265145767599913156766) (lf 9408965512754617893054)) (node (node (lf 53328528793625) (lf 105565196386356) (lf 53328528793625) (lf 53328528793625)) (node (lf 8412634141899923931268) (lf 13288128554) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003056068993060733092) (lf 3309861)) (node (node (lf 10994520702000933650442) (lf 8412553066105004310580) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893165199) (lf 7305757406889440149516) (lf 13893165199) (lf 13893165199)) (lf 200119438647396) (lf 3490135))) (node (node (node (lf 1171595) (lf 15033983072) (lf 1171595) (lf 1171595)) (node (lf 3825639465) (lf 891811142845382682) (lf 3825639465) (lf 3825639465)) (node (lf 6241869907) (lf 8560181066288524214332) (lf 6241869907) (lf 6241869907)) (lf 8523849851)) (node (node (lf 10268893333) (lf 954873085252239432) (lf 10268893333) (lf 10268893333)) (node (lf 12953575611) (lf 103364025614356) (lf 12953575611) (lf 12953575611)) (lf 12987084341976450695200) (lf 141304359002337)) (node (node (lf 6644129827) (lf 136354475212896) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 140750105870396) (lf 1646665) (lf 1646665)) (lf 9076843046387410583718) (lf 3359031)) (node (node (lf 61026049810471) (lf 9150593976835685220424) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 7231817309306648477710) (lf 1744981) (lf 1744981)) (lf 140203773485287) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 12013748250) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 1062930883168305172) (lf 16443416725) (lf 16443416725)) (lf 2056371)) (node (node (lf 5436088333) (lf 1116999921246863400) (lf 5436088333) (lf 5436088333)) (node (lf 34638576050203) (lf 108863664291910) (lf 34638576050203) (lf 34638576050203)) (node (lf 12839492374438441861204) (lf 8707908146763358076998) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768221)) (node (node (lf 1302559) (lf 1117015865977405536) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 129752707727386) (lf 12953559225) (lf 12953559225)) (lf 57731139264549) (lf 3293453)) (node (node (lf 8412526040113757855876) (lf 900822191598796858) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794253) (lf 15972810832) (lf 1794253) (lf 1794253)) (lf 15638257865) (lf 3227973))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 103916265447573) (lf 13288128563) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430036119) (lf 999887084515360800) (lf 14430036119) (lf 14430036119)) (lf 16712114405)) (node (node (lf 10182981059645284720644) (lf 900827139535339566) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1423172670715281460) (lf 107761535320076) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 69825364353055) (lf 9445872510601273245884)) (node (node (lf 87421577519247) (lf 1026915283241828376) (lf 87421577519247) (lf 87421577519247)) (node (lf 1728707) (lf 103365099356196) (lf 1728707) (lf 1728707)) (lf 130307766132933) (lf 3490073)) (node (node (lf 1333122667058085924) (lf 1117019162968784998) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 5436465223) (lf 140753461313646) (lf 5436465223) (lf 5436465223)) (lf 7181459499) (lf 3178833))) (node (node (node (lf 4764917767) (lf 13087653934) (lf 4764917767) (lf 4764917767)) (node (lf 1515687) (lf 15838666860) (lf 1515687) (lf 1515687)) (node (lf 16711950537) (lf 127550328799274) (lf 16711950537) (lf 16711950537)) (lf 2023639)) (node (node (lf 10671546503) (lf 1008913531397734458) (lf 10671546503) (lf 10671546503)) (node (lf 1135012671898730668) (lf 108861181181966) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 9371950412022486253726) (lf 70927023841345)) (node (node (lf 6509830169) (lf 125356808634426) (lf 6509830169) (lf 6509830169)) (node (lf 56630687899719) (lf 15570108458) (lf 56630687899719) (lf 56630687899719)) (lf 61029942616135) (lf 3457321)) (node (node (lf 12684992677) (lf 9298185932829023305780) (lf 12684992677) (lf 12684992677)) (node (lf 1071978770998018190) (lf 7305793435686459179020) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980484269) (lf 3244381))) (node (node (node (lf 94567463469188) (lf 16644595832) (lf 94567463469188) (lf 94567463469188)) (node (lf 4362543129) (lf 87968916832288) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 8117459212916736180292) (lf 6376087579) (lf 6376087579)) (lf 16980599019)) (node (node (lf 12416393365) (lf 1035937878545055816) (lf 12416393365) (lf 12416393365)) (node (lf 12819325087) (lf 120956211920916) (lf 12819325087) (lf 12819325087)) (lf 123710025212065) (lf 17249050849)) (node (node (lf 1351717) (lf 900814494748966952) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 122058944790596) (lf 57729796874309) (lf 57729796874309)) (lf 66527500755045) (lf 3522871)) (node (node (lf 16040452263) (lf 9150611991234194735176) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 7305757407988951777294) (lf 51132995510293) (lf 51132995510293)) (lf 17248936169) (lf 3228009))))) (node (node (node (node (node (lf 286725) (lf 3260781) (lf 286725) (lf 286725)) (node (lf 131404458745999) (lf 9298185957018279116896) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804051) (lf 8781532962685419290638) (lf 14832804051) (lf 14832804051)) (lf 2105577)) (node (node (lf 3154239495) (lf 954870333990141982) (lf 3154239495) (lf 3154239495)) (node (lf 12953526453) (lf 98417297195044) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 1071964470836330564) (lf 14832853147) (lf 14832853147)) (lf 17114816699)) (node (node (lf 10404224882845061103626) (lf 1026937276360065108) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581121) (lf 140747421515796) (lf 1581121) (lf 1581121)) (lf 15101304993) (lf 3227907)) (node (node (lf 10773348927598900822020) (lf 9150485872852442087464) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012103) (lf 13288210502) (lf 15638012103) (lf 15638012103)) (lf 57731273269289) (lf 3309885))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 1532083) (lf 16577200160) (lf 1532083) (lf 1532083)) (node (lf 9003002017000365523092) (lf 8560136011600552755226) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 10134659219) (lf 109964250415176) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393243) (lf 135805256138832) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 1071978764487606352) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719037)) (node (node (lf 52228882915351) (lf 1135032463510175844) (lf 52228882915351) (lf 52228882915351)) (node (lf 141300197728417) (lf 103364830920736) (lf 141300197728417) (lf 141300197728417)) (lf 64328477483045) (lf 3326223)) (node (node (lf 6912598055) (lf 1116998272247857216) (lf 6912598055) (lf 6912598055)) (node (lf 1794243) (lf 130856648556636) (lf 1794243) (lf 1794243)) (lf 15638241449) (lf 3211591))) (node (node (node (lf 10000375941) (lf 878300893584719896) (lf 10000375941) (lf 10000375941)) (node (lf 6936804533563976614036) (lf 1466448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150809) (lf 999889283538616356) (lf 14430150809) (lf 14430150809)) (lf 16980549813)) (node (node (lf 7822230218758660702340) (lf 1135014320159031342) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 139101174472891) (lf 127552744914956) (lf 139101174472891) (lf 139101174472891)) (lf 140202833862871) (lf 141304358887647)) (node (node (lf 122608365592719) (lf 14228488276) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953868501719538221060) (lf 122056797306916) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 134706081079493) (lf 3277083)) (node (node (lf 15637749927) (lf 8412526041208705155118) (lf 15637749927) (lf 15637749927)) (node (lf 7449731143) (lf 6936669403027247153164) (lf 7449731143) (lf 7449731143)) (lf 16846282987) (lf 3342673))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (node (lf 1466519) (lf 17181892736) (lf 1466519) (lf 1466519)) (node (lf 1008923978503880856) (lf 1071978764487606314) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 13872528070710259515448)) (node (node (lf 18143619768341) (lf 954870336271843392) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592287) (lf 129751902421006) (lf 4362592287) (lf 4362592287)) (lf 70925010329681) (lf 70926889394241)) (node (node (lf 1008911880453079192) (lf 139650862661696) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217821735768159698950) (lf 108864268189756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108608643239) (lf 3260715)) (node (node (lf 15906218125) (lf 8486403099391829803072) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 8191345237617185357836) (lf 5839167571) (lf 5839167571)) (lf 13503584176538450182222) (lf 3211615)))) (node (node (node (node (lf 286727) (lf 3211631) (lf 286727) (lf 286727)) (node (lf 12953444521) (lf 12013633548) (lf 12953444521) (lf 12953444521)) (node (lf 121510330785941) (lf 738671708118220820) (lf 121510330785941) (lf 121510330785941)) (lf 2056437)) (node (node (lf 927828394254614662) (lf 107213927809064) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416524441) (lf 108863664209962) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 9445777908613570691140) (lf 14698569883) (lf 14698569883)) (lf 2072701)) (node (node (lf 85232590957989897410068490) (lf 1144030866671910996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96718788228421268288241696) (lf 103364428267546) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 6913040483) (lf 3514795)) (node (node (lf 125906229502117) (lf 837768498280611892) (lf 125906229502117) (lf 125906229502117)) (node (lf 876623) (lf 129755660517446) (lf 876623) (lf 876623)) (lf 66527500509225) (lf 3408193))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 33538661720085) (lf 16577232932) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672278) (lf 999883785980477466) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8121131061)) (node (node (lf 14161240211) (lf 126456924831846) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450842) (lf 78074720927756) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520908) (lf 1153052355081388112) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 139104664527069)) (node (node (lf 105014166282395) (lf 1144040762276560998) (lf 105014166282395) (lf 105014166282395)) (node (lf 9445602264933595545760) (lf 120957017227296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 107598678076773038304280612) (lf 3227925)) (node (node (lf 11745419399) (lf 1035937877001551944) (lf 11745419399) (lf 11745419399)) (node (lf 14832738501) (lf 130856782774366) (lf 14832738501) (lf 14832738501)) (lf 9150634525732254580904) (lf 3539273))) (node (node (node (lf 13221666949) (lf 1116999920173121560) (lf 13221666949) (lf 13221666949)) (node (lf 9002857884217955877012) (lf 16577691740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868617) (lf 9445723847825856102436) (lf 16711868617) (lf 16711868617)) (lf 991351)) (node (node (lf 2080579607) (lf 963877534721294388) (lf 2080579607) (lf 2080579607)) (node (lf 106115557138605) (lf 81373390077966) (lf 106115557138605) (lf 106115557138605)) (lf 140202699612319) (lf 9445881521099734106302)) (node (node (lf 8191210140077751713934) (lf 16912842876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 140748495257636) (lf 125908377215173) (lf 125908377215173)) (lf 9003074085041039229124) (lf 3195173)) (node (node (lf 15637881001) (lf 8412616113201252728878) (lf 15637881001) (lf 15637881001)) (node (lf 7449731087) (lf 9445471633052583362572) (lf 7449731087) (lf 7449731087)) (lf 200118431989860) (lf 3359063))) (node (node (node (lf 221195) (lf 14228676692) (lf 221195) (lf 221195)) (node (lf 1368215) (lf 1044933529236733964) (lf 1368215) (lf 1368215)) (node (lf 1117015867118911640) (lf 8560172059089269456956) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16712016057)) (node (node (lf 1261038684137005078) (lf 1116999922857476160) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8523341883) (lf 87970862596116) (lf 8523341883) (lf 8523341883)) (lf 53332555735073) (lf 14167680482238152835136)) (node (node (lf 1335331) (lf 139651399532616) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 127555966140476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407143297191) (lf 3391797)) (node (node (lf 130304812884109) (lf 9371972915721065496640) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 8707908114877520871436) (lf 14698602707) (lf 14698602707)) (lf 17114718439) (lf 3342687)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 1581229) (lf 16577052686) (lf 1581229) (lf 1581229)) (node (lf 14832803989) (lf 8117450179329202356244) (lf 14832803989) (lf 14832803989)) (lf 2023603)) (node (node (lf 2214715405) (lf 1008913530189774888) (lf 2214715405) (lf 2214715405)) (node (lf 34638710399019) (lf 107764152664132) (lf 34638710399019) (lf 34638710399019)) (node (lf 68725987057755) (lf 1071965570347958342) (lf 68725987057755) (lf 68725987057755)) (lf 70926889492541)) (node (node (lf 981886983952621706) (lf 1144031966183538774) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953575613) (lf 120956614574106) (lf 12953575613) (lf 12953575613)) (lf 8634112179769926238370) (lf 3195149)) (node (node (lf 8412490009117514285188) (lf 1035926881885274164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12175328519692063621130) (lf 14898937936) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 136904835916005) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568007182266614972436) (lf 16577429564) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134471) (lf 87966299275296) (lf 14430134471) (lf 14430134471)) (lf 7852564533)) (node (node (lf 10182836929063844724740) (lf 139649520484419) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723839311931) (lf 90169349013516) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701915) (lf 9445795942803289505896) (lf 69825498701915) (lf 69825498701915)) (lf 9445872513900345131196)) (node (node (lf 105014166282383) (lf 123155503644696) (lf 105014166282383) (lf 105014166282383)) (node (lf 811075) (lf 130852622024736) (lf 811075) (lf 811075)) (lf 130307497681061) (lf 3408153)) (node (node (lf 1384489) (lf 1035944474071318612) (lf 1384489) (lf 1384489)) (node (lf 14832738445) (lf 140753058660456) (lf 14832738445) (lf 14832738445)) (lf 7449960547) (lf 3260747))) (node (node (node (lf 1543626759) (lf 11274838056) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123072213014) (lf 16577790056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852233) (lf 1153029265336860714) (lf 16711852233) (lf 16711852233)) (lf 2040055)) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 864795044787683500) (lf 9529802766) (lf 864795044787683500) (lf 864795044787683500)) (lf 9371954918371161194654) (lf 2105473)) (node (node (lf 4362346527) (lf 109963242962996) (lf 4362346527) (lf 4362346527)) (node (lf 8412670170696942895236) (lf 655402) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9003074083391570215076) (lf 3326245)) (node (node (lf 10994736874783047434250) (lf 7896071253637961613364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040845519) (lf 8191201122429109239820) (lf 16040845519) (lf 16040845519)) (lf 139104127639781) (lf 3539287))) (node (node (node (lf 1269899) (lf 15301959780) (lf 1269899) (lf 1269899)) (node (lf 3825639449) (lf 1044933530176258074) (lf 3825639449) (lf 3825639449)) (node (lf 8255152219) (lf 8781541995173441486908) (lf 8255152219) (lf 8255152219)) (lf 8523833435)) (node (node (lf 10805780631) (lf 963880284506996808) (lf 10805780631) (lf 10805780631)) (node (lf 12953575583) (lf 107762072190996) (lf 12953575583) (lf 12953575583)) (lf 12987084341976450596896) (lf 17249067257)) (node (node (lf 11208532131) (lf 138553498501216) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 108864805060676) (lf 44535120453701) (lf 44535120453701)) (lf 9076870068535266164902) (lf 3408183)) (node (node (lf 61027123585067) (lf 9298167929425630068808) (lf 61027123585067) (lf 61027123585067)) (node (lf 51132995625029) (lf 78070694625294) (lf 51132995625029) (lf 51132995625029)) (lf 131407411994799) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 434227) (lf 16577151002) (lf 434227) (lf 434227)) (node (lf 134705007206597) (lf 1071938082557263892) (lf 134705007206597) (lf 134705007206597)) (lf 1859795)) (node (node (lf 149538950348814) (lf 1135014319756378152) (lf 149538950348814) (lf 149538950348814)) (node (lf 94905178124558541550665770) (lf 135802974240838) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567305453124927572) (lf 1044956066809086032) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 141304224768189)) (node (node (lf 18144022454287) (lf 1135030264486920288) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557171361) (lf 130852219371546) (lf 106115557171361) (lf 106115557171361)) (lf 59930162520133) (lf 3326221)) (node (node (lf 1368103) (lf 1035930180420157498) (lf 1368103) (lf 1368103)) (node (lf 1925325) (lf 17180917840) (lf 1925325) (lf 1925325)) (lf 15638257833) (lf 3260741))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 101716973625493) (lf 13289021510) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1044923081460154400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114389)) (node (node (lf 117110136316053) (lf 954870335063883822) (lf 117110136316053) (lf 117110136316053)) (node (lf 11658900736126696767540) (lf 108861046964236) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 105785658228184424664186958) (lf 2089087)) (node (node (lf 122606218076311) (lf 11544100904) (lf 122606218076311) (lf 122606218076311)) (node (lf 1859779) (lf 107763145932836) (lf 1859779) (lf 1859779)) (lf 130307766132901) (lf 3522841)) (node (node (lf 10920940896786378440740) (lf 1144040760733057126) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6376005711) (lf 6936615359831718608908) (lf 6376005711) (lf 6376005711)) (lf 8255266859) (lf 3211601))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (node (lf 1515671) (lf 16577822828) (lf 1515671) (lf 1515671)) (node (lf 15101141145) (lf 129749620490282) (lf 15101141145) (lf 15101141145)) (lf 2039929)) (node (node (lf 14429708439) (lf 1116999922454822970) (lf 14429708439) (lf 14429708439)) (node (lf 1135011022429913260) (lf 9530114062) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1843297) (lf 70927023808609)) (node (node (lf 53330676293657) (lf 138550948364346) (lf 53330676293657) (lf 53330676293657)) (node (lf 56629748359175) (lf 15838576682) (lf 56629748359175) (lf 56629748359175)) (lf 108203214782563847118798886) (lf 3522857)) (node (node (lf 11611185293) (lf 9371972909123995729972) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412361) (lf 882782498147827724) (lf 53331750412361) (lf 53331750412361)) (lf 139104127590573) (lf 3277149))) (node (node (node (lf 112159649513604) (lf 16912449547) (lf 112159649513604) (lf 112159649513604)) (node (lf 8120705081) (lf 98417296883748) (lf 8120705081) (lf 8120705081)) (node (lf 8255135771) (lf 990899676335702084) (lf 8255135771) (lf 8255135771)) (lf 16980599003)) (node (node (lf 12416458905) (lf 1117002671837872200) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 122055723565076) (lf 17114325179) (lf 17114325179)) (lf 17248821471) (lf 17249018081)) (node (node (lf 55528894275619) (lf 1144008874627416104) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477224663142154308) (lf 127556503011396) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 57731273498697) (lf 3359035)) (node (node (lf 12819226767) (lf 9298185943824139583560) (lf 12819226767) (lf 12819226767)) (node (lf 64327672045589) (lf 7305793436785970806798) (lf 64327672045589) (lf 64327672045589)) (lf 1958121) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p30301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38162ae85909c070d24700ccf90b9d37fe1d78cff80e633fa6fec09916d137ee19c83af082601441a94cdb8d3612820cec2570c1a336c3bb4195833a00840ca420580ea018c10280909bf304f41384ca789061892649cc93078a0f1c6534df79b26174a6fac7690e911df612b87970ef937ce335846e8e8720dc3a14ddf80ea12340a18dde8e2f20dc38b4df1867a0eb2638c33900a20d52636cc6d0d2a31c26d4c0771b510ab611382ac9bdf23a447986df11dd1f7e3ef88150f3d377e6ef81149b5704b46d54ded8d0a09226e8c69b0ba11d866e887609bd714640cc4db5871e0e3434d8db49bd318642e385750bf1379e27884a08557089c15547418e8202e441a872a9bcb03ec0b24d6189f235826dacdb50ba1207e40f860c9bc72d5c14c8b149bc300a40cb4ddf804e023a67bc07319ed377624f8ddb8fb61efa401c803106e1efa6ecc3f50961375e1d78dd68e5b20dc3964dd7867212a420f840d1b9d1cbe412872e9bab20ac3f84dd38e82374641a87988fa720b43e94dcf875a37362e385c50c49024e03a80929b0b12046c24dcb8332325e11f82709927326c64b83cb1925326e1e083bf1935372601983ac9b3f140c6cf4d01875e34026e3c681055537161d68dc3867e18926dfc8371b7d370666888009b7f200c2e84dbd89c612826ddc4210185031e11f80c69b7333ac4004785902a1e1238fc78b0e3d36de20984aa8fb720dc3ed4da780ea369c00d808e9b6b201c67184a09b67120427d84d89b63191435b4daf86720ecc025854506a936b603b8dab81521af26d4c0a9091a04526d3c3b700ea01fa6d2c65d0cb213726d1c39d0732368632e865909a534ee13286210ae519b632c866d1a751ffe3ff83488e8f20543a34d9f8d8e1362353c69f0d4e18926cec66d08d9366e07d841b018536660ee821a9b2f03ec20d80a9009e030a6cac5d11b2734dc3f04d91845608a401b4ccd999a1742404c7ed101217426c7c04f075e10841a94d8d826604dc1384d8b834a32ea6c4c03b00f633342e74d378fda202226dc05106ad135e26d83a309ad1b461d283ab09a90aa632c82ff1a6d092632c86d08313089c164824b04920aa40268189015200da6bfc2271afd361e28384ae9b0b13f425747bb8f760e5a6c1c79b0f7d360638f878b0f8d35fe17e82a8907b0fd4254483b906e200a150c22105411e363c6883d107535f623e812902111e6e41b879a9af71e944004d79821235de66887149aeb1c7c3c587a29ae71f9441a87bc8ee320b43b84d71816a08d23bfc83d0efd35be55e809915b535b65f18c050132320a6b5c59f035306a42ba4d69805a00746b3c0fb018510c606a83e7086109ae32c84c70da209ac21f45a98cae16a43384d65880e18926a1c64f04f2350a6b1c0fb0181358620b84aa9abb195c148863b1ab9357e32b82911abb16b43384d55817e12aa3e7cd550f9d356e323824c9ab329541384235843e08d26abc6590cf61b323e5c8390f951dd612b86690eea355641e88269a930a0c3278d488ebb206c3ae4d538bba1ae26a8c791105720b44154d4f81122b4a6a6c70f1061093e112824e9a97085c0b64d49838219a46a3c75d103620ba6a2c225050e092a6a1c66904661dbc4144d25813a34920a4c3050291350622c80c08f2b2ccc5728097158d1c4638887949a7f026457d481d8cae190414686708e271c4c40e860c9a7b1dbc39b4d3b84ba096c36786190ae534e628885748f1f1e3c3b7c8390edd34de34386d09a6b1c4c3ba82569a671e443adc82d0eb51fee41e87fa9a6306042c68b4899af095c66b87348fa31f44663473986161ce441687909a5f2de4696cb8706f22e62695cb37013a2b2a694c281038203bc693c75d10361cea692c09915a5348e0948b088e7b0ddc51f470f8e1e1cf2690cb4306ee2cfa68fc2270cb21a1c3124d1d844a0922126c22504990a7e110829e9a372b1404c8ae29a3316d42e84d17907a1f3a68ac67b0d9d344e04c8adc9a232b0455e8377157d343e2838d0d81f605b2685cd0b017106d60bb81b49a171e7c398c8150e611af62438114848f089412346b98d7a183c35c4d09844e1a041574d07844e0aa2682c2e50626095c66b878c8ab3196c0d685150ae5154e2a986110ab1340e12d826903a1340621084aa99ff012c03f4cfd8c92153a67ac07319e933ee21c836c8fff1e842c9870b8e161ffa0f6c07303da0ee4024808099f320143cec8250f3910ce32a843299ef0edc67ac04700fd33060258cc086df0cec1b749e180e6012c1d9808085d70b9417582f313c133ce0ef808099e306a42bb4cef80ea0242676c1b10a2215ca0ebc07103ad33ae41a876099d3148c2e74ce78942339638d8ce3902a1f7a670c3310a5a0d2266fc3310a5a01141a447698e161da266ec04506620d240c387a10eab1fb43aa4763906e1d8a667cccf0ec5126624c85d28fa318343e88cdb9072207a3d2c8350f4933662da85ce99af20f43ba4cd58ec220d438a4cd38aba26ba662c3050cf63312390c8350e41334641a8740999f20dc3914ccd90121fb438e4ccb8e321d464128750999314942e747f38fea1fca663c3e7085d331632c84cd0dea1b42661c65b035209c2156c2ff0d0e0ab2660c3b306a932fe0d88578997b06a42b941c7839e071c13849cb85c60b944e54cbb8a1e157a331c64f0cc5) (ReplayFast.packedGroup 6 0x1a41384ec7814602e2762c43507e5108e1da86af084612c2749ce930c493b0e2a58d8a99370f4c64d4ec189c6127275fc7690e113af61dc8ebb83ce020a75cc56b06e105fe0bf80ba9d6f04a441b4eb5818219340614eb3882e0312758c509095d3abe1ed8d889d5b0f1c2ae83609d5735d41a44ea98b8617043124ea782620452752c0a3104938f62dd81711c793a8e65386250b860eb2750c5bb0ef13a7e2dd87b09d3b14641a44e9b8f621f9a74cc33907620eb274bc5071d1d399e1e38e669d2b01340614c71876231c2749c0ab07e53a46018819698e3152c6384e0d9c1a092a065c22d018b032c00f80c49d1f01941ea8c9319de07ec745cd8d0652175e07f816c8a930ed42a485371d150d3e1d885350a8e0d3c65384b10bae0eb2746c48f0c4937c635786a1194e37c4312453b825a367a298c3b50a7614c4745cca7095e12ac3508d649b37013c6cd43ed87da122c3124e8987aa33ba743c3791d053a1600783649d0714a41a44e8187fa0d1a73fc2890c9a092a73ec1e713c139ee028854b06b139e617f86870da939de28885729ceb3634047809300c207fc1384e73811e01841384e7188360d62737c6030aa939b63a383969cd70f6426c4e5b88fa396a20cc5c30b82102620484190c4939a6239849e9ccf14a41bc83490aba1e643d283649c9f393c72c4e658092077c03e4e638a5a05c42e98db903ad39160218e449cc31b1c2694e5f9a6e1c226f9c50b1be53976051833100de16d472dc3970e8e042206cc0d901ba00da72cc0a30211395e09781191b0f1fdc6c34e558d1e174a667c08b199e075a729c3b701053946023807c9c9f374c7184e4d82e2075a2b4c56906d5392e3cc84790ef1392621c836a803316d40b880190f75390672081d69c8f1f6424f4e458b9e33e47184e439b72173a720c76b0f7533fe1d98cfe9c7f0e1c1b74e3d83f2075a71dc3a30d16024c0ff82aa9c7305dc01b4e3788f2042a208c4110c4938d601d807a9c6714e42a68624905b12344164e3187fa0d2a717c63d0b2e14442a84e2b902e17a241fccd108f238ac08447778eee20fa716ccd108f20434715c0150ef138a623c8e27814604326f4c55d06c9377e1b285e91b8f205c3d54d9f815204526c5c3af009e10841ac4d89840633ba6bec47d106d35e607980f904e1350e1e9836c8e0b080c1ed809282ff05fc3824cfb87aa019404a4cf38152030a663c483090a14e43124cbb8062030264dc56906dd324e1ea8065011d1ffe19887fe908318546f4483980d6362241bc03b1af120d63178d428cdb19bc336482d87ae367a218c655086120960378d7c9047194c6c5482187a233ea40fc07319e5075603881d483b701c40ed481b8ca632ea2b0c6530ac1158e32985628abf194c2af434786620d1a0ecc07103b10d2e198834a868b0cc41a2434986620d22216c655085910be32a842e901b195466346678c9e199a332c64f0cc919a632786688d8b194436246c38ca21b0a1b3c33306cd043e037810e820f01bc083410d80de0432085c06f02150d86199836086cb0ccc1b2410980de042211cc21f047108ce10f8232846f087c11b408b80da022a1b1c33306c501ee035807a8fef089c6e347978f2e324a3fac3d91bbd1e5e1de8c9a8ebf1e5c3af473f8f2e1cfa3dac82d0f691dde41687768f1720b43fb40198f1600623c4c78b0f111dae3c5876a8eaf1e2c3ab474b8f161d2a399c78b0e651c9e3c587268f6320dc3d8474f906e1d3a3eac7f50fa91f363fa87cc8f5b1fd43d647f990361fe23fec839103d1fb63f688408f0f1fb43c34707904a1c1a3f2c8250ff91ea641287a88ef320d43bc4705906a1c123dcc83510191ede41a87e48c1b208c30647b5904218321cbc7b7072d1ece3da83968f631ecc1cb477b8f720e5a3bcc7b1072d095e3bd82568eef1de412b470d8eee095a00cc70d00311c2638480188e0f1c1c00c47058e0a0062711c07f073a04520d4c65b035135ae32d8d6a9a2b196468a45a9852216a226dc33909b534e632d8d388d7b01dc35e4ced8cb633b2678c65b19e1045e03b8116822701dc089411980ee046208dc07702350dce19d837286d70cec1b5408d80ea023204ac07501291b3632c86cc8563089c15842af844e0aba36ac6590da91b3e32c86ce822b01dc08a43f3867a0fca041c073010501f6039807c8ce3195c338435386720d4a369c6590da502c611580b08497089412545758cb615d265fc65b197d15e632d85788ae3196c2b84cbd8cb632f22b9c65b0ae515de32d857686e30cec1b8436d86760db228bc33f0a2d0d4619c835086b30ce41ac435786720d5a1aac33906a905ee114817a811f01d4047408180e6020203fc07300fd10fe32e843e9a770ce4711420587b6081230bc6171a75363e19c8d8e9abb1bec6ae4cc186723302712c5eb0986205640987e9902a1fa26bcc06b014635e403d4e2380a20ebc20f854d06b138862838db6994f12146534e1f86760e0c6c74db7875e36da6d5c0751b55024603a85071a1e03ec20b832902ca363403181fb012238761cc83a30955386e0fd81b49c3301d409686bd02d2009c056831b0652023470bc1fb04e1205e3f688169c2b14cc2a086249c270ebc19c841306b1384603585b51b11383e36085ea9c1b01340cb4e0b80e60edc03f4e098b6617aa703cdfd1575)) (q (ReplayFast.packedGroup 6 0x3336666807a9f53016c1b14fa79c5202ec15c84a29f4b1a6c2514fa388f239627d0c7df09453e7e285832702d93e763a587e29f371c5403d4f9981f20ca40b64f97868e1f7c24f4f95877233d272bce5702293e4e11e80c09f2316d40ed4d3384f634ca7c7c4731eb13c5e1dc8f169f1b064c0cb85a310393e2e0d885729f13163c6a44f87891a045a0d5c0371b2206ac1384d33838219fe69983128cfb19f433f83ac9da3013c1c18ed09f0b006c014819a840f081c09b80929f0711cc3bd4f8186720ebc1d646f58cf61bd435a4f7f8c5e19a2150c67905413a260328e888d8719d436149fd8de60c0c2f98d14930f02d4076498393fa261c4c2857d130527f64fe858b0b0a27ea4feca030b0227f2187c2e70dca09fc3338d51061d36f62398dbc9ec712041eb83ac9bfb329c35084a897b701445ed4bc786662f1a40fc4e107c9032e1ba80cb06820e2c5a88dfd103e2d42701cb2701362b6240fce030072011440f8b3c9c073dd459e8f63066216d42968e029efb13b41f24f778a0a30e26fec37506820e2c5b38abb1bfa3d8e3018b709bfb01c45b483bd0b6a1d3c1988f7716d637f43cc87a30ef21c7c238847908e638d45878b6d1eae2bd26fec03f06623a0457a8dfd15b23d8c78187ba9eef00fc1988f7707ea0d1c7bdcf030f453dde2838f769ef31a3c2544497892e17327bbc4ab096611c43478779100217427bac049103d3dce36884d3060a1b3a7b8c75d0ee53c6678c8d9e9edf04642588f6d85fa1fda7b5c13902d53da624384aa9eab0eac25540cb9eaa032a208c42508213d9e24381189ecb03fc07b82709cc30f5c7304f6388f211cc5878f5d9e9e2db27acc39719c612727abc1311b3d3a9e2468ea69eab0e245b24f3780d605c403d87070e313b661ec8139011d3a2e2398f109cb704e40b44d6783e6024a63bc13102d131ce196816c8f8f1c9c3e34bd78ef21ef25eac0a308f20062065c0cb19fe0e2a0c2c5b50a4a173c0c287578eae202a5e3cde90b663cda1ddc6c709ad032e1c5837516d2032c00d804f15762bd45b38b5116de0eec3a7c09d164d0eee04c8ad91d5e2f545b940cb96de0e2c5eb83bb06ea2aec5b4809d16d2106c1ac8519164e2d9c5b88b5101f6152c59e803d02e2026456c85fb16e616ec5e3874f0196061a5ebcf5917ad30e635484a897fb152c76c4bdb8a96384a5ebcb6f07760dd455d8b6716a22c9c5eb8b70830b05c40c24bd796d22bd404c8ad917aa17ec5b94bd58b762f1c5e4c7171c692f1e2ae83bd0f4e1efc4078de91d5a0f942f485e700aa07cc25c808d02722db25dfc3e50f521f02536cddb094929ae75780631eb50eee1c5837516d20eec20d83590a3229ac04e8aba94d7106c5b78b6714d62c9c0138d6694d70ef47aa8b2715b22d4407d8eaf0b6a2dcc2e7855d1002201469b87a50fca1f14756859107ca10a432f84df08d10eee5b78f5907762d4403885b51c0e2bd45b48bfd00aa3d5c5e48bbf17aa018c1998a6b07ca1ef43d28de917b62f1c3824a6b94d629b426f8bd717b63a2c3824bd7866615746f487a70f561ec440b8f5d0bcd2f1e08e8139025a2f5c5e380a31cb52ff61de83bf078230e463b8bfd18e63d8609c87049ebf04b435e4f5d8d7e11c426f84b717ae39ae09c8e6a9eb71c141018d8d0652072410d4f59957602745b443bb96d2381c1dd8b5100e216d455d8f5795ea2da441c803b16ce146403d83331c261c7438a871716d634dc3bc87bf0ba2362624b83e487770eec1de83c118ee36245fe4f5581322aea7a9c4871c41373e19d8dce9ea301143b08ce09e470cc47914eef9dde0eb27a7c1431b51063e325818e9e9b029c1384e2b9c561dea7a5ce6d02193bb60f98eec9e933a6c2604e9f878e3a7a7a3ce171e8b05140474f2d8e861d8c79681089e8716d42e78f419a6e1dea79fc3d9011d3cf624583ac9e770114296834a9e7316d43bc4f378f521eca79ac43d06d935862408d60831f063c68e4f338b6a1ec2786c41b1e193cc60388f109b9f0f4c6e74f2f8b6a075a41ec0b90d1e20f2794cf29068d3cb600981d69e570ff47408f298fbe39a2793c69509e21292792c2790cc93c8e2918e029e431d841a44f1f890210e478f83ad0a260dca78fc4391e3615cc1b94f1d870e326a2fac481087213e41b985f509a53c6e19d838710411fce0518ee685ff1a1c17f86ce8c1b1fcc3064f1985fa0462740c0431d013c5e0f380809e2b12442478f138a6a151c3124f1199c60e5a787c4131e1b0e0c1a94f0b8a8a0662784c04b0766207a783c4f909513c1623887789e071c7c03d4f018b66173a6e2c6a11d52371277fc5b519d13bf61e587789c2f023c70b8cee9d573aac03d4efb881e3aa277cc0951def05140a382709deb10a41b04e178602385a734c4e51cd13bce0f98cee9de302a408c4eef82321a241554eed823a0252775c35306aa14cc2044ee98142004c064822d030d3b9e0908ee588fa0422771c5050951031e07e80c69dc316ec0eb4edf80c2018c1384de9878e37a26fcc1411bf13b760548d9f09623b6e08c81410fed1f363e6860c9db307840ca4ed79b1614e469d8ca7075e0ce420b807507b213e41d684a90cfa38cc0558ec49dab0bfc34382aa9da7013c768c3b108360d4a767cd350eb20702766c5950bf13b2e07e80f504e11f5e3be87d69d93) (ReplayFast.packedGroup 6 0x3a5607d8e94a18f0f6409c8092a18b008c01a8192a1873d940b150c1847606521d2c399074a1782739cd8d1ce542fe02a8ef2a17b197406f82709af335e40b150bb8d8226e285cc7c507c942de1da86b31b0942d63dc87bc9c1f0f2c7074fd59faa0f92859c37d212142c68478348a0cb090c0ca4d0584f6341279bc03d1e6d3bae1c48eea9c9f010c727483f80de20fa80dcd5720c93fae1e58fea9d6f11f475b430f8c520c3a7c1c3bf1f053a7e0388e9e9fcb0f047be4e67808a399a2fac3d10be93eb623c901a8727005c1c94f7f8c563f92743c0451d0d38c60218e30906b087c41a4f0d8a123f5a762c3b71f5909e613c8f7e85430bbc150420787b6081a244c4891d8935861db8d609c03013c786482d826220b2411c58110453476700834885a30b4468e4fed80963fb205fc28b017d16a631e85a8a15f203c2f550ad8b76076a706ce0d0329088e2dd8222a1570de46f450a98e3a16ec80f42238442088c0ed50a7890e12ba852c68f0961428e40085d2a14311cc260509f9ae6130a84ec4e31f5d3e4e07e8f928c97192c2a748218676208265ec12f063605a22ccc5110b3232f284dc48109fa12aa80cc04d203142662a284daa12f1214789509589023c1a849c487096142461e08e87211f360c1f2508d854604bc089508b891a0452844c79b101d421e1bb8cdea10b04541d1808ea1071d443b25081879638aa83fc3b5095515a621c83870ad141f60328f1c992f38e464b507b88e6128283cc0651e35370e19e8dc29ddf007c01186bd02823bba7b7c0a9090e3dbc6cf507780ca30e283ac33308e60f143bc4e71809e39c27abc48d1ead41ce29e8ffea0e314f41aa4e7b876239ea787c3af1e1d41be1db8f68a0db012c2098fec88cf10e4233506b88e63bf2834c37b1bd13d2e03782990b763d2a803c4e11f7a1f6480350678152044a71cc33b00d238e2832c6d305520be416e42358c6e08d2831c62b0b160a0c3325061882e092a82fc0d301dd417606f814e9fdf034c0764d1d850e191c68e4e5f8b6a05c472f85ce8f1b18bc7f746c38f1a1b0a82dc09916ad416618186d2a0af0bec158505586161e3c1194bd580822f520eacceb19a207640ea839500260432665cccb030d059e27e8166a0a71ab42574dbb803a00b46dd5051814602ea33fc27b0cfe06ea827c28d0495413614686411a391ce639c80eaa097200c2e84e638b7607e4731504982e233723d9c79d0f65388e0968e2300fe009c1cc808e902b17b440a84bea08f090c7e050458872134a821c56b036941063588624a07f019401b41cd847607340c9503d88f20a6480d8013200940ee1d485f89f6f0cec7db503987aa0194649836d023a10a42604da787b204e46d350378516091a40cc5bb02e217a440c81d6a02b01943e29015102e0e542f34e4987a2392281ac4391fd138b602d8de8857b01bc14c85bb1c59054e0838153057940ce1e084ed20631a647be902f9bb61282816c2031d112f5e5eb83e4a057006c03e49e98dc627a26f0c01b1bc140a6014855906dd20663b58818a04f14442b8502581ca137c0b55023864605b21c9c391002a0e4c80d829920431d2480fc76903b540760f1807ca0370a64086412b815a04ac08a50198486064a80bc06519353fae2dd8fea9c4b023c677811d03e6389280ac3d50f8a1ef440b87b7098612fc08e8429012a0dcc0f9855b0bd9404e34d90118b6633323bec3c11d02360c7be428181362b9a0dcc28103710bb611082ed0ef90b4e16986b8a01f0f6c032856d06dd372603b8491054e3722806c06f0b6a0a641cb877b0e8e1da4086900b80263e42670c04519c21e843b48d370a5a05c42da8cdd1f22174c11682950d1e0b7a0f7c3b903de020a804c4e5200f11cc66d500599a233ac08581d5023a359a801c8030b9d400601f83469fff0e2420989a09f7310a47dc4ffd83fe07ec7b28d8d02d537663478dd89ff71f7c24e4ff99eca05aa7fbc7a11feb34dc2e64ff38b2a33b27f8c12d19253dde09c8c9298730cec1c1882089f7120427d8c38930f120412ac3b51eed03c613b898681d703c412a80ea9fdf09e43334eb980d23ae2764c0671d913fb61d983529fd71b042f34fe989020f442694fe78376351c3344fe58b1219a2202c3e708093f8e2c58d489fc301941ea836c8ad30f4c2b44dc99b9204627d4c3af06b135de1e48fa893430ebc1a8499b899a0c1436949999c6626460288358931f028c01d810d1aee01ea193c227044a0c9a15dc2bb1352266415a89a085770aec4cd82b913210aee15b82bb131d3d0e0388f42849b035c0a740bf817e09327efcafb106e2c527eec421009e03227edca5506fa28e27eccfc516f13f5e35684ac864f0c9c35682da9fab1d1c3e14fd38a460df41a44fd18cba195c2344fcf81b600da7e6c61104953f2e32d86590bf10936326824c9f9310546534d05834234127e3c05b0792022a7e2c37d06f62dda600cc81025230027e1c043068d3c963178f249f8301340604a838a4614945414f4d809a031406182251e993efe00f801b01c50da621f836908dd3ef62d983c10ef13eee28c83569f73047426a4fb780ca20827dac47902113cce23983bf0f6112ce0388f32895b12b41ce84b29f67338c2524fb1890e01fc257801f1edb04647b681149f5f1b042614fad83c6020a7d5c01f00fd))) (q (q (ReplayFast.packedGroup 6 0xfc911522b8b6a2b5a914c76303ad489e04c8b42a2fb2d0c8be8b9ca44b07cc10d506583ba4192911c697199948863df883b232d36066c0807aa42f485c303832d173247cc291850b007e33a440292230f3a48845ca5223900a1e747188d0d15f548861a583f5095a1a3c2e98f039e06202a90ed21d02d9487e7648820a43b035c0b44bf98b6616d45fc510983ba442290bc099242d486e1fa8f0ca4330df457244978b66439c24b8fbca42f181c77fd2170f4234dc5728eff15ad485e01f8fd315c932ee0269019048603ec65d5215823a3f1a909c43907a21352908c5430c8e0652907c52d0ba5075614c81d51f354836032836c9bcf1a546f3520b960a0ff45d3512f848644ba904cb5b23c22c320fbcd8321cd07d60fb81f50339481e8f08f9aa40b0c1c0b152038ab616ba83dc4e520f5480614a9116a3ff0a640ea51fd8b6633a27d2c3fd08e63e928fdc4170a0a0da28d4c0a7235147e62ad8e3ea3ef141c20b84aca32b0f1c2d987b9236e11c48ca8b9720d647845ca8b150a0e04b48678117073212bc0b482c785ea0b1c3fb519587b204e42809195218d47d607d8417018547ce2da8b56a3e31a5466640c7809a031a7dfc3c521c1312619f8179006d16e6296852318910eee27f83ba88f716e423d8778887710ec7df51ef902e476a8f6c5b3210147ae3478d18a3d308ec14951db8782476a8f3c507095932d61df8cb4a3cb10a423251e38cde11b2727c4791c9d4206037847d2101421611e80c49c47421471151e1879643828efc5b31c5547768e88f9d1f45476e2d985e8a3b3364c2ea51d7971641f45d551d59d021f7c8e851d3823a324a842c01b003e04b484251c799be14b48e351d188f2473e1fe849ea39b08fc06251cb90060f928e4c65d0cb2135a8e3c69b23013a8675087989e7301c479c45938aba164a71fc3d51c7d471676c8ac4903f0efc40f51c38b6a2ae225bc4b707c947061fa8e1ca37f3f4c3d08d371dfe2ae28ded08f1d0146ee18f823d02da114406251b99fee0d228dbc5b3078e1de28dac5b3078e1ec28d9cf4f1629469e28284aea2872e5c58a914321c91e263c482c28817102c8d34c97809a325a7d9ce8107fa3ecc3cf51b18d120aba783cf070ba146be2b78372a35b0a6486c51998ab646628d5c66b0a0a11a28d4c0a90295469e0558488a34b047426151a38a3234728d0c1790a2d17d619d85f49dfb01c477e4435886a39828cfc6a5095146568ca84d8a30b01bc8c2519d89c22cc28cdc065233310e41b951978b6617428cac6bf03e617aa783c4810d1e3c1a8c9c519068917d62fa8f62a3230324018819aa1c701bc871518f89be0f928c6c47d20193d467a89164a317050c649518980de11f474d84c0a30f148c8b0518588f23ef289cd13907c9460e2d99178a3031e8469b85d4a2ff11f47a5517d8a5a45828bdc4791f7a20028bcc04522ef14b468e5175844a08a40cc51738e8a1cbc05b5171808a3a0a8b7c7431f6945b614c899c8fa301743e8516b87b233ba1b0c36506c2179c005805d1f7a19dc25d87d0a2d316cc87051678f4a37a28b2c5b51c99458e6fc8daca2c316cc68e515f88f240328aec3bf09d20f928adc0310325456612180c4992f01d46d680a9019204f40a08c96a2af0ddc52150ff87aa43fa8aac143012543361ec8143219a046a8a9c5d30686128a8a8ceff16ad453e3ab85d28f071cbc3c1514d8f0a201c2ea514b8ba21e263c4880aa2933b5426c514784860b62893c0491c1541be02481e983d201f26b2d1270a0a1a743528d6520dd451678890089d173a2c804514380de11f473651418cd61414072846ea27f41d43ec90089faf14147eb513da0ea44ee23984e51c8f0ff472351399f7a1ef289bc3b7090212aa89ac23b032544ce1db90929b672e546d98b9e8983048423e84c0a26301bc23e8e6d0fe53656804869b1b2944be0548fc0a25b11cc1cb8ce322570ff47345129890e045a7a4c47309ca3d22893c3b70a0a3f22870c06f21c14496282906ea24714b42e751219a5a0df41bb8b8ca23f1ee4400511d9f9212ac3588ca69f9312bc7e484aca2370df4599511996ae0df45ae5117890e3bc2748c01f1d21445611282290335444e0e4823f0329444601f910d221f339403d4f4580c23d12886c4790941442e013811aa213090c883c32305c144160269105032a3e140cd81c5039243f41148e72a20b089411f8e759cea09bc0318e16a20707fc049510180ca324c0998e16a1ff196c32e806506e5361e09684870d7a045c01390fd1b0d42a601f8299215201ea87ec1ff026e023287dc47908e62c626e9ce811ba63e8a658c3c1077e32c287cc3c1077a2e4287bc4e109da2ec287ac323065a2dd2879c3bd077e2e2a878caef165e43be7408d759aea38d2876cb3909da2cba266c377165503d626684d108d1038e03081450876029c07a80e2a1d7196c1b94ee182e23b82751c3b51d4543a65d08fb71711439e1e083e49db702a476d8d9ea1cb2bec58a87f3172d438e1df90e188fa1de286fc37517320de47db8b86a1bb06547c2821119dd436e5ab8b97173a3bf623985bb1df943060e490c0a1b311f4090810aa1af08ac1138118a1ab023c09e8e16a1a71fdc08c50d187b2050c04750cf825a1af4866c027011d432e054804d04860322746c4911d1943261ce83ab0bc1) (ReplayFast.packedGroup 6 0x2a241ea907d21fe324c744920d150e2d84530813703f642f40e585b51eca0ca43379223052608ec5b94a8986ee17fc5c84a878e4201ac198907d19263a245b08b4d025a07cc2da8171163e11f472044bd8a0212f24dcd1d7175d167604886d70e4200fc54381cb0b3a26e477f8b95148e292c91b924c93730244543859d0e42308c5cb459d8b66178c36b872106ee0f042ce84b51dfe1b042738a8910023c048cb85190d2e2aa45c48b670a0e077480d89b895530f5487f8c931d120194712812d026e07ec23e8a1d161e39cc54fc1dd21812a1e2d980910e4200fc03583311552308c5cb8eff150e14b42e788010f72478470781f31d12465454f8a9d1856495c6484c23948e307e86381ff0a0204e48e48ed900c60f647b54aa98b661c841bb859d1dfe2a244008f010a5a2d045178a2b1d2e2d12544c37706621ee48f08e0f03e63a248ab8b89147e495c589459d86ee16cc1ba8721007e16748f890e88b3b0ddc3908507097a29445298e8f171512f61bb8ed920f20f648638f4500c6455c51f81ff04e23d94611409195123fe4048869521de12f4271847322223fec1fa859d0bfe30cc60f80a91d2916762398331077e207c3df84b30bfe2d8225ec7211512072c91a8ff90bfe2eba048cff915121b5c01f8c671b7e02440ee8b6918c216d491140918e42072c63085b5246a00fc1988d1d0a3214ac6f081951d5e08942ce8aa91942141c70c809100f630cc60f871508fa438425e88369b7f3ff40ee85ff1b7d3ff601f83bf09ce0f943df879b069214640e587211bc2065475782251b7e298c5d383231b3243042838ffc98cf1c8454481cb246a3fe401f8c670b6a347428c9250a46b04e428090c7246a082c0b44ff9a0221c8454481cb007e458428c8ff90a5616cc2f186d724aa1b0492c859d137f0774929459d839605f42bd8de121fa1b4c4d9897f0b3a16ac4df89c3034a3f9e1418fe6a4b30f2c36085b303961c8419892190f7e1f143de883b102e47848cb85eb0d2e07cc6cc8a3516d62c3c51b92578a0e386292ac7211512072c01f91610a3216cc928cff91742294c528850724a20c8c0ee8d9921823ff27fcced90272140486392350036018c8e481ff041645d47fc4c678bfe319a91bc5070646366481180ff1ff948d676c81390a020f64863801b0052018c8e481ff032608947b5cf651ce6308e1948f6a95132a2434a9181184531862ff8c6098472a248088c22951317fc5449236988b3dec66f4c238bfe2d32544d2350e4200fc19885e30b6649543cb91610a5a2d1c5439219145e2d1451587bd0a0e38648f08b0a950f31145438a890a0e38649038c22a4ab1c8401f8ed9027214041ec90c700c647240ff91610a5a49541948a2b1ce549560b58a2b1ec948d6390907d246a48de5b085b5246d3fee01f8ffb068d48fe29691b8a0231a5401f9010a46b48fc91a4dbf877e48645b98b610f7e1a5c2da8dbe9b330c8c6cc5253a4462da2928d22316d948fe390820d1d1148de01f8d1d0a5a2d3291ac03f22c214b42d986d70e423ddc6498e89026e07cc3698b470d82383c4d9880f042616ac41d89ab13861b948cb521989ce0f92904c34924121e6290bc523176d3146296852318a148560989212a2a31ba44f64d5b85ba356c16b50bb879a1de277fc3cb1dfd2fde34a91968e432fdc01f872117323c0c8a84bf78e42026490c8bf68e4317fc85d8b9d0e42485c91a472197ee494485d8adf0b660dd490b803f03962e7c926832303ba48dc28c85cf043620042ca81f30e421ee47078b970a0239240b49215170d48de928803f242e42ec92681dd06462e7c0e58adf0b6637848f88b950a0e2d5c0fc92370e46203c7078169172e047478d8fc7170d42ee9258bf706ee494490b803f2176026490c50bb813216cc56e8ccd15d6285450b86970d2a2b6457081dd0a0e48fc571901b09ce42ea928d251173a00fc92792510a5a2d0a928d24b007e4924296924f9e063c02926c5b316d2488c5cf524b81322ba2924c09915a9491e23c8b0aa48b338c2514ea580d611f47368ea4a47f141c78d83d108721204014923f09ab04ec26a523f803607347644eff8d2a16cc035833109c611cc8358f5910020d0c8be4bf98c361ad25fbc03f247e148c1a487a11a6e2fdc04c915097ef48fc01f852306921e8469b8bf91dfe2fda91fd23f17f24902921cb0121de2e8a725ce4b1d01356652b8d58a48302645cc523f97f22b9291ec5b324771a542e652398a5a148c5a452358b9618225fbc5cf0b6a2fda8bec5b30b9932ee276910c804300c401080c897f332ec5fc803f013217fc8be523388e62db265dc1cb17f2485c2ff8099173e48d491981dd197602649165235813217fc0e58507246a2da419181dd2046086c0b481f3023a0c045238a4b173a47cc7b281af16ae48dc391880f1f8e383c5c38f1b172d48de41d87630ba20764347829505b948d601f8099246148ce01f809916d22e548098b9ca46347cc911522d95f643bc5ca50d3803e434a915c5b324452fe65fc803f15aa14b49158d1ca30314b48c08cde97f348b42ff81cb242e00fc5758bf91a3a14649118ad906460774860821b032a089450b8acf21de2b84283816d02d2487418082710362333434784ad245f116c22c85aea45b072c2ff9217007e2bac5fc8d1d245a14648328ad8a45b)) (q (ReplayFast.packedGroup 6 0xfc0d98f23013a16d459241b3813a2cca0a2c4ff1cc104f6048803f06621e5c0d98b2d028a2e5c1228b43039647cc162813d19f62e1c1e28567245a450c03d87190f3a0d2428c847f0b43077474886bc8acf06cc3cb82c5027a33ec5c391f3028a2e5c01f806b066201ec38a8fbf20ea2c546d68b94827b0b140d98091165a09145a18145148e292c3cb803f0e1a48b403d87150e3233443d2879d21ca0d241a3813d0282146429583f50b422da42ff813d03962e5c5ce856724620f2c12e80631c36410c5cf81010ab62e1c77a91aa8b43072c2bd81dd153e37844a28941127e09c40d08d491c3616844a6470d823a06cc0488b2d048a2d0c8f981cb028a2e5c3cb803f009a2d5c3868b6900f61c7438a87190e361da43c38cd10f3a338c4d8834720122c541fa8b950152121c0648edb045a12b41618505173d1c3601f91a320c90b160d98091165a09145a191f3028a2e5c3cb803f066207cc0fd820316ae2e741e582c5245a450c243807b0e3a1c643b4879d03b20d2414a8519022e159e5238a4b1bf22a7c23fcb6924620fe63038b9e858b01ac03d8b9d16ae2e5c38e87150ed2436c8f081d9172a0a769008b1484df05c47c841458f2e0f64137809303661e5c0488b2d048a2d0c0e58a451492291c525803f023a05140a38143162a01ec38e87150e321da4668872f0f3a0d241a385190a56147c5ab89b116d2077454f9065032a09c457d8fdf045a067c05183f908fe041c05b87fd053a039c074870c84df06cc3cb82451686072c1ec8a47149600fc0f981fb040607fc5ab8b9d04de3d140478271058a08fc11d922d16d21254240922b03aa36cc58a8ed521990b16014801b007e066428c8eaa84df2d5c0fd81f3148e292c01f81431dee2c540ea807b16d21c6454f879d1d39091601f8c44836b077480c41b3813a17fc0488797007e0cc459b85b322c214642968b231846309c8788aa90396288c51381dd153e26fc74881951bc2086c1378269036a159c12282c5011a06cc65381190295309e0488b37007e458428c852d1646072c8328b2724562a220d9c3d91dee06cc6774c2381221e5c01f91610a3214b459181cb0b660cc40fd8aa9137f289c0ee8a9f1d2237844df808f07460f645989207022a2c22554cb2724462a263038b38937f288c6fc8ef71612481c59849b185323e44009810685871a5c18482c28f2f26c43cb49b9813a2ce24d9c09915d526c60488d248f2f0244390cadf0b73025c59640918e421e5c74485b922421c843cb8e890b720244303897d973e0ddc5c947978f2e1c8410185b9012225f24c6cbb706f22e4a4bec375137234b41ea90ff00ca0dbc30b8b9f0a163a3a3cbc6070e4216e40488b630b6a080c0f98b9f06ea0cc41bb8b93177a0f547bb8c9300ca0dbc5d8812d0ab6420459045b98b7218043cb809116c616d463c47978bfe16e601f85b90f2e2d842da8f2317691e5e2dc80910c0e2ef22dcc9bf0e4225f48638e89007e461c2d9809102a20d04648838b0f2e0cb42dc8a89056607746cc89a3131a33c41728311135e34743c885e50a5620ac4d986f7136209fc3324a898e42431c01f9187151204b404983990746361c29d9242951300fc8c3833115522d724dfc72112fa431c74487971846072c6cc86070e42431c2d9809116ea26fc0968093011a0e8c013853b18b926fe1988b6317624634590497d8122309c648832d0e4216e40be81fb03e616cc0a8803f068208341088d1d0a32148c6f08ed9137e15dc1c589af12fa268c0d2867f05c60ba44ce8e79136526fe39085b91bc23b642d9803f0662324c5448c2b025a26fc0ea8b1a992316cc63cc03f242e3472613cc230c0e309a630cc61219d319e77e8f9a98c30e646c34c27839616cc0488721007e083468e85191bc23a4476c8c2720ca317601f833117622c1c877920717523d7c5904c278e4207cc048803f184e2dd47af9013175130ce5188a1d03aa28d2613cc2716e930ae87f83d503ba347428c90dd218208948804c27807e2d8c0ea8b20984716cc01f917701222a9e3038b4e954b0ba433f4a898b6600fc1988f77192604b45ae8523241126fe63c9207184d16e601f859da4724582048c5b90b3a024436b87210b9634b474482030c1116e6048859d18461c841018e89218e1c1408e85b9007e26fc543c52323e634724dfc205154e2a9462e8f5b0b6a26fa2dcc341071600fc2dc83490f421e6469b87b70b960d042a985b9135a34742ea8217071e0e542da89e50dba1b9c2618c5a8b3b0244390859d13730ddc1be837506820cc47ed8b8d2232307c1ea8c931d1201941b785b5175604b40f982030ab62c6c8408bb48b3b26e42ce8a8901221c8401f8a61176a307c7918fd3175e0e3c54349b981221c841a08c2304063a24863838b21e626e2611c0910b961b5c3044a8981221c8401f83310b663c8c8088a5514ae2e8c60f8507175638649038b1a8b3b1c8410190c71d1243cc382812d012200fc198859d03ba2a242da8f2315532eac58d918d16dd2a2601f8b5d16b63f4c543cd8324311676102859d0b6a3c8c52a8a571eb516761028a330b3926e601f85cb0682154c91c8349135a1e843ce82171a6e1f044f285d50dce0f922ceca311eb512f634b91968123167404881378bfe2e72048c59d01220dd42bd8721007e0ddc25e89b9077e) (ReplayFast.packedGroup 6 0x332a770d09521262b148988ab299971a3c3569197159a34dc27990b893b3104c3c48abb141e284c1d7837506f626841a98ac70a321504299801f1e02329c4008cd119d6276456287f31566046414a8ffb1571276684a84890d45254636089509297050c8ab8ab88f130ebc1e3822f0826252c3c487bf10763c0428c85251ffe2b1a3c4d15d07ca2b140b090950d1e1e248cb494b882608bc020837506f6268456385191e022014403872f0ea21e140c382c300262b348a08ffc83671f2401e807b0e3a34dc78085190a4a3ffc0d947c9813a2cd2293cf7b1582453429387c9229a2e6c3018b9903ca2b045ca8b2d15f601ac1e383330bc638d438a871b0f4a338c278894b06ea37a402a8b5721b616ec81083d90ef207cc04a847902862c52278ca47149601d41fa84191cd22e5c1ec8e9908e2181424f84f1173d252e5cc855d229a2e6c1d8835b0bc60d44813894a8f932b045ca806b078e0ccc2f18b6921821c7438a876916ae436c2dd8f051dc114f61d883890a7a0d42293cb9b07622bec59689d908261f24359860321262e6458a855d212a2e5c5ab87f30e92205c30285268f93104c5cd8afb16d208bc84083891492291457d849516d214745cc45279fd62e7a28ec22f007a01ac1e3833321821c5438c87a50e5e37a4756800f001a017466580bb0a3a149c1f384030f92345c389847b085d42061ad85e3134214f42a390271732093c2ae89da9dc30f647fd8ee1052a0a640f98b150286442a4ecc3b1165a2bec5238a4b06b6178c1ba8413134214f42a38535204e2e64653855d04aa2d5c5cf89d90d66424c25484f921ca42045cb49d996d2093c1178309132e085c4ec514d95822bec03583331c6a1c548db9177229a3a741c48b98a2ef11c457d8ac11c6a1c743b487150b6601ac5ca906b22c311e45cb8b1507b2050c5ab915782e245947c881f3052a442e8858094a29b2bec2d984131342452628c88389ef72de4594829d813a2af2082c1051ef60a728a2c2951ff542fe05182990e0e1d947fd4f7b9d7a2e6a3a9c22f01460a647fd81538eca1d9c39787470f0a054c7fe429d96f21d4c14e804515822e544d6cb5700d60f1c19985bb00f61c7438a87690ef23fec2388479052a3bc458a429d8ea62de4082835b0bc62e6c560829d16d207947bd860307162e64294855d135a409c4d74f7b86b63dea14ed0c10e3a1da45ab8c27053a3fea7bdc6031a591d4e5bc810517362bec5608e350e321e747438603173104160828b4289330a647fd410596f214b43a98b2d020a011c67b901d16d216cc1e3833316ae2e5434d85d31d0a20045cb82bd2365041629680450b660ccc560806b020a2e547bd807b1e761c7438a8d37093246da082cb57082e451403580450666452458a807b0e2a33ac8db8ee1217e04128a4c52d0b66445c14a8e431ff5451629680450b660ccc1cc83d9172e01ec38e87151a6e47842e99143962a1a3c849512596f62d4c8928b64820b3fec0828f36a24b457c588475396f22cb43a98b429ddf0edc03a8e0b090e3bba3a9d14315f614b42d98b570ea639145ca475382e214b40228ec516d208bc0c3874d0ea61d5467587850f4242b41618f3b05322e7c1fa91251629450e57d852d0b6620e45605119a29a0b0a5eac07117a906ee14181baa0f71a6c2524e859dfa1f6483d48118c8e093a3d4c5b3078e17a440788110ec61ea47428f2e9bd720ec3b18f011bd63cba888cea9127d443e28c8d8aa13f1b0484f50038b6a149480183e4a1e311cc2da8071228943a6096808f02370e8c08d50c1807a01ea812ccd10f4a409477350819fd6205c3a4507d9d5a12e42f350498f8a463a821c03d240d1fbe3a587eea08320fc3ec50218b761c7438a87690f4a4082812c00d1bd112de1e0871d0e2a1c5c40b87790f7e12dc2f3502183ae003c6f4459386f6164a808c52513593a762928e9c9ffb010411780b69ff705c48564ff9873233ba7efc47d053205c42dd90211c4d3d161178186999708bc665807a835701d40ff81aa992b1afc26943799e8a32a41bc8c949e8b0ddc1be8c9c9e430f647a24bed808a3c847704beb8f3a0d2a5e6c3c1077e2faa5e5c3e5179645742798bec97972f3490c8bca9f5f04b40b14deb82de37aa7b5c41704a93d6e0c0858b10693bfe11790489deb1acc8534e9d8b6620e2351c6a320813a5e12182d69d2b103c05580c29923090c0268c909d271acc8fb4e8f820e042c0098e61872a076a6e5c1c51d2136fe0e28d989b6716ec5af4d49880e0fca68ec481242507160e481c504e1328609782a3225132461a483470a320fd48c84c799d021e7c671873107fa374c05191d1023a409405c41af835606bc1384c2384ba31e2604cc092482308a63cc25b041131761c38466988b43dc5d084e7175116e604c85b898570ed421184b10d423a4a1c6c38d071e0436086801303b5309e0b890a898472b94604c6030f2d2aa601f8a87a21e26fe34c8dbc88cf1404233494d878230223cbc13d0ffa1e5a165c2cb0191250629f9064927f1acc1da85e08ffb02645cd4797827a2b9a23fc3cf08fa04a47d74201852a11fa0fec1fd04011e1e11282290325080610082708e1b050c8a490cc8acf01546f4447f845a0b02162c1c9063a086a122c04d22ea00a40308dca827b00fc09e8245150e2e62122c13d0122)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c697400b801606cc56044dd815e35221b0c3d90e1906ce00581b306b6178c1b08b2d1732157426e8b79071634b409e8b9b16ae16ec33b8691204e25b2348c60503c22e642f18b9f127e2da418489a3135e08642bb8571032a09747e6467795f601ac1e38333172a44f47408b970f321e943bc90ab08f201548688b1489bb2bec26e8b9517b6168420c8b9a89bb2e642ae803b09e22e6c33b837508320144035835509b60e641ce807b0b660f1c199871d0e2a205c8db906b0bce11e45cb86bf162a050c26c844109b919de01d806b00f619d62d983330e2a19d483583d9172d19d62d9855d078e0ccc38e8715102e1e948db906b0bd237a423c8b9703e6015458a8143012913c65cc855d00d60f1c19985e318e239ec5ab85bb09e2114422187e10fb2205c3bc90db0bce11c41ec8c948b4301447094361801606cc1b08b2d15f6180c5cd80a5814a106628c81f59c222d5a05ecbeb0e31029657d803f0396181c5cf923116d2077409e8a45149200fc0ca822d16ae01ec38c872f0e3a1da469b85b3007e346470886930d220d0c28f80bd0176039c0748013014a07d40eb44018c062e6a1b0c1b300162de43018b9b0cc22bec01d807b0e3a34dc5ca8bf707f1002e1e3800b06ee10641b08ab5156228345088ac7008615742008ac90b66148c7e987ff0f421e643ce8d37102e1c2c3d287c122fa179c2f485912156457436c82f30cea1b140d0828300ba1dda200c377158e28445068ab907d23bd487343e98b7615740218377078e0ccc3df87c50f7a1e6c74f88170f4a0d1c1a483e90bce42ac75684010a3619dc25d87d083ef13bc0fb8e8086c31064005837703660f1c55a8ab10086260c3018ac906c214641a4879d0f82280a1b0c5b30086284450681cb06ee0f1c1998ab9140a1efc3e287bd10761e6c2598817068e0d241f484010a3e0d842ad8607159a168425e8aba8b4307746f08e1b0b4128161e38a0387ca13cc4ec45a1941e284c54f85a1156644c43f98ac48b432a7c6fc85a086c31e942d983c706660d824c1cab115861df44ec47f387b23d1a20cc00b068206cc1ad84190716027401f8377027a0d6c2f18b351666157459285bb0fe6260c599855d06ee0f1c1ad85e30a32409c1a487a10f3a18142ec88170f822ce450285e70db6439a4c1c1e11666181459c893f135e33c42bb85710ab209743088e0c927f0784359893f074a170486e8571103a280c50289830dca08644f347f395de04f459a8b2f0efa252a20cc00b06ee0274350400b83661fcc5e58a6d157a2b1c1bd841915920dec558800b21ce457426f84ef158a2b0c377c4811b6d002e2d9855d078e0ccc3df87c50f7a1d0c40b87a50bce37a475686bf001610a48da847109762b141ec84d309ba13e408e814315863e8c5594419941e284c0f0854b1cf60ec41fa841308322b0c2f084ef0ddd29b65e587f303662af402885450c062b24536837506aa0d5c1d783f50c0e2b0c56684ef0d2a12943f08d3717ed29b655e86031592151402883890cc20d5c3038ac307ea2b342778fe50d2a29b25e5c7f315692a261d78d3b00a23ea428c85390b9a329c7bc47f3813a06cc5948aef0fe62cd45448b3317962cbc69d83af06f6288c51383c70826264428c8539194e3c0469b904909552f2e1bd85b3078e0ccc01d806b1c6a333438a87170ef21efc6c44a898b662bbc01d8661165e47c454447f39446289c0f08e7b18e20ec42a583f506ea104c20c8605165e43b42f086efa1ce1a3c53646618a8a3ffa0d9c66103660d0408281b30dde1fcc6658f0506ee2f2a782c377008a2b1c8488ef589e63b863028acc99971bbc0d983770c062f2e8c18ac88fe72ad4377c09d03660ddc022834106b62bbc377838b166614a4733855d212245c400684df0f421e643cf870b0f4a1cc42c88ead0cbe10a4236846501ca0fd405c47cd876a3bd2377c3770d4304f43018b34836706cc330cb431646027455b45279fca200c5fb44fb8906425a201c22f0d2e44620d9cf7b0a4e06cc20184fb15de2ad40208603166614761bd860521da360487344fb8366027456184ef0c062b1c2ae837b08f7439c3df87c50f7a205c3d28ead08522ae41e383330b763a7c77e85e708e211e456286bf15660f640a184dc88073dec29381b307620f1c28e8ab5082614f4563837b08061acc849909515662b1481286050f7a2f2a201cab100822ad455d822f082614f4563837b0762178c03a84fb0f7e1f143de872d0e86205c3f687a51bd23ab400684290176100c56283d9090213e484a8e9904aa1a847b9440386f61e9475683e71bd2002c2ae8a11141a12541e3833309d21fcc23d8ab3090e095456683090d821bbc2f386610b6e1f3420144fba1ce45742798ac509f62b3228ec4951ef6149c0d983b1078e0ccc04e84130a7a2ccc1bd851d0d66424c84a8b09166211f466587bf1d3e2c92665d2191297181459c451d94422894577851d164d1e268688b30836706cc3c48ab515922b0c27783c712960f943df87c510763c042928ccb158d252e2d9833306f62b1c66587e11dc22b141ec8607159a2fdc6f3880108e211e4675894b15653b867c180711571332e69b8bf713b3181c56647898f9200f42d9809d15de2cbc8f88e9d1672181c59941b383662ad45588ac906660f1c1d785b30f122aec2098ee113b2) (ReplayFast.packedGroup 6 0x10a461544f1902e3fac55c44eb8aba0f1c2d98f01100234dc3d287b90f8a37a42f4915d00aa07cc8b58ac4836702741e38693158613bc1f287bf0e162ae20d5c0c700162b040d58b9903662e542758b9b09e22d0c560803d172a26b400544eb80d619d42d9855d078e01ec0008de9178e1eac2398479102e2e5c58a85e907b2050c6b341b39732291c52580750842362c1d7851903662d0c01e840117360d3c29a854706be2da46538b9704aa2e7c184807b0d8213ac38e87150fda40948a186ec880300f492741b39b1614642a58b9b0b66173c400880b0f4a1c7c6f4800100f506ae56080c7001606ac5ca81b31686100401e806b066616cc03d871d0e2a1da48db907508e245820d9c545128106ae36280c78356031c49f81b2818f06ac0638957013a2b1c561855d08f713bc23d495786b606ac1c5800b0bc62b040828b79173201344f241ab86b606ac688809d06b606ac68880c716f200fc005806b00f61c5438f8b95078e0ccc2f18b5721b616ec3dd847923651f3e77e8ac48e1716ec03883331d3e3ccc23c8ac51e9e2aca0d5c0c70356027456186031592149c4ec41ab80160ccc5608a4b148e2e540828b79027a00fc02681cb1736078429f8b57032e319c01a81ab172d031e0058957018e24fc3e7829d127e0d6c1c5809d156e2b1c74380450aba14a484887a10f32137c38587a50b223ab420b865f23c91f3e00580c712ae0274026835b07162af4563855d06b6178c0ae89af159105768c391fd0002459c40040c78016255c30180c7013a2b22063c35b018e057404e8abd23062ada063c0c7082e1f3a063c0c716ca2aec502c3770279031e1ad80c702bb027468840c7813a2ae404e80710b660f1c1998a13141e28145598299020e2b1479083d90396013420b8a290fe6057411f915b018d28a679083d9004e018c0638ef7220609c2502cf4f158a45743df883b140712f44ec495780160d6c2f18ac1020a2de402689571a5a0e2c5cc89e5827a15745cd89af83c226bc4d1ccf1204e15640cb4957880200fc20b89570f9e2da24abc07b0e3a34dc25e83f886bf01d41ec835e9283013c20d838906ad1f3e02681dd0396090c3e7480d823a38da1a7c3b106721acc6c784211b160d3c1d184b08fef152c1d88e708f9f032401890188eef072c2a290648eaf090c6c784211b160ebc062853908be4472362c00b0d270e246c74677808e4072286c1cb128106ae79081aa86bf120427c8da106bd06ae1ec804d2226065c6f08e9102ee06ac77c435f89020ed420b840b212a1abc6e2415d8396385c677823f01fa19bc1058292820f11f473690d88017002c083815d1d7a2cd2161c6031665057608386770d8a002c5918b2502e205740f189e116520ddc8c1415d96462bbc0208b27045e057428c85250a5a2ccc3498b2882bb3c043ab8186820f19dc362800b0586041c1af815d19fe0d821f4cf3307731efc40f43619d7a2e020aec377008a05745818b01212213cc3028b0682bb01141bb83610aba399c2948e8721220574006805d0f421e643cf84f309d21c2c3d287310b223ab405b80b90f1a1f3c406436186c22ecc1dc808286c3079c0f18bb316be2dc42948efe86bf0f1c5a48a2d14522bc459d8b4b0eee0dec1f483e509e618145a7410780161b1433b82c306be041c286836106f61fdc5bf869183c627821b0c00b0d8a19dc161810706be14341e3836116a62d644f081e30d7a2d421b0c00b0d8a19dc161810706be0f1c1ad8cff0b960e2c2a98b7f06c24042286c50d06ea0dec8368b7e8a1b143467f8b528a1b0edc1e3835b19fe020c1b0c5cb0716154c5bf85252006058410b89e486bf1a44083c37706be041c1b042c380161434161895713c2260e3018b8092af079c3ffccff17011dde59f8e7d16950b0e28689830d8a0ddc1e38777058614343018ba48a1b002c33b82c30d8a0d7c3fb81e313c22dec27787ff0fea2524303850c8fff2dec19987fe8fef33fc38cc5b3078e0ccc8928b650fea1c6235ec4ef0d3648841f2469199fe2cfa1afc37706be0d868c18af086bf0ddc1e3877723062d12161c6770d8a002c1db8ec50fee0ddc1b0869112ae0ddc2d983b719fe01fc51d8b5314722d941af801f045e121c35e811902820a541558ffb0c321d9c6b2878505862e121afc041078e0ccc5a98b65162244c43868b7d00aa0d7c1ec8ef31031260e3018b0292db451408c47f7801619dc3fb8af112da1a463488af692db0edc8c18ebb1605255e67f808303ce2e023fbc96d00163b141db8677010601fc0f3801f16e22d2c5af87f70ea62c723fbcb4b16e208bc24386bd0232050415587f70c1e12bc258824f08a2255a4b6c00b1d8a0edc33b86c5078e0ccc0838cff16a62d944b687bf10763a7c25e919708e22e1434791a692db0f94279883d8c0e2e121b0c691167d041e76283b7078e0ccc8c18b3b020e1efc41d879b1d3e465c7e184711bb1041e8c183e522ba137c0ae8159168e041c2408360820f010c8c18b3d168e2cec585848101460a6408387490e8a34dc397883d232d24fe1bb837b16fd1ffe58887ff0c0e11e43ec8de717091ffe5bd918516211f4627984ef17511dde27791bc8e332dec6ca8b7c8d8b19dc362800a8e1b05c403890be8d8b33fc082469387123302348c41307123fb2082c105168519de732800a8367)) (q (ReplayFast.packedGroup 6 0xd3c1e0805d0b6609041c28d8f06de156c04e832523162b0c559847900de324c744811d03e6476c715880f002a45ba192c05d069e090404e806507aa0e141b7856b0aca48342148d8f067601d40278d9121fe0f042d98325158a2b0c2398419156602a401b8e8921aa40e40f98ab902f6073c11f8deb0fcd09060328f1b00ba0d3c04e8abd158a0cc41208ac3070e0f541e085b3241a10a4649811d157201c47a44241958a13a41e085b3157a0cc45628a0f00ca0f5487f85cb1c7e0e1c20b85650ad64834214843d086e4624559911722c6325c07e866f156e03148fd852d047a09041438acd07d62aea1a7c001069e2e1a1b2c5191caa12a21a7c05d00ca2b041a7847b0b66178c5cb83cb09760d94134c04f00ca0f5419d807508360e0c1ab826906dd0d96027806507aa0cec03a83850d2648341b78b95085215942b58419162a02a41b2803689772e5c23d83d50b66172c5bc813d06ea483421484c1172a12ec20b85e31fae1822260c331079601ac8e98f48897701941ea8b79027a0dd41b7856b0aca48341988b97079611ec2d98429172e291c87f8437082e1a8c25684df089a46240628b15047a458a23dc06516d211ec1a7c34f18722de21a7c0651e360d3a23dcb9708f612ec70f8b94897701ac2d990090fb21f8c835871f001201ea23dcb79007e01ec38e8d37097a47f45cf8607173110be40087d90b9e127c28c83f506ad106627281212312130400a916f0fcd100605482a702310fe6804869b1bed0fae2ab862506121a5c34089ec86cb1ddc0bd434fa1be04f2134d0291cee33b401b8269235233ea052c1dd228d017600080a5020a01740328c39069d0d7e0578e32869f029402e806507aa0e0c1b7855b0782027456284e9069e2b0c2398e89207207cc8f787ea869f0f541c1920d087a01941b785cb0bc60ebc2098dfb134214442ca8e7719da15441348cfb0c86424c0a5432589de13a45f340a595f6029402e800115822e1c0328c3900022e1c71a871b19c62e6474e8b43172e08e45ca8e6907ea0e0c20c84da8473014478741f58e823e8a0d5c1ab095d06ce2898572814b01740008ac1170e0e141ea806506de156c0d98b95014a30e45cb40a5814a0fe20d9cafb0b6645247ff41ab888212c2052c473079616cc3608de70bce1ee43ec405d80020174052829d03562ac4580837d027906ae0828043078216cc1ea8065013a2b1c1be8fd30f421e7440b87c11d1245740f98ac5233217a2052c05d00020294082c09d157d02961e085b300ca02740528e8903e604143e2881723f217a2082d15d20f22b12052c06507aa0f042d98375241a0dbc214855b20f22b142748c931d1204740f985e910261fa426286c113b1017602e8afb15822de45cc852303e9017602e85b315f62b045bc8b430a5a20e202ecac116f2029457d400b886e1372000c3330016031c0008cf7008e407478b8b2d164a2cbc5938b350d3606cc8cb4001818e002c03a8b2d156a289c51181ab16660414000805d164600f402f8b35069e147202fc03d0a4a493a02ec105018e002c02f80c706b6002c5118a27000204143ab8b2f0bc6013c0d581dd1346090c0be8b2d1666172c159837b0aba02cc2f189970a4e182420d8325136e269431c827304721e3c18a4001820a031c59681ab16660dec2ae8ab500160f1c593805d16460d7c597800121822cd438b87bf07ca1814876435f965a2ccc1bd8a23144e0f1c2108d8b0a32100459a85350a8e0d7c6538b3104aa2ce490c87bd0f4a19d202ecb2d16660dec2ae805d165e000402fc7f7166900061e390130d3600048cb8d7b06c901765968b3306f615740358a211446289451383c70666362c5ed8d3b0a3214e459a8ca70b6613c440088050f4a1ee47de87e51bd23ab48ed85e707d612ec2c9859100be0174179842f05061f5a082c0c706b62cb455a8b29020a2cd400581ab07162ccc1bd855d06b6178c23d8b231d0e1e8c266c71f218111ee02689ae8357031c55a8b2d00160d6c0d58b290d262cbc592835b03562ca43018b350666250428c8f01036720048c28efd16123d3c59841ab899a1a82082c4cd0279031e0638cff020905768c287bc820b031c0058047203a33dc1e38333020a06ac23d893f078e0ccc0d98b7b02ba2e8a0d5c3c7066606ac23dc0471e2e2d7c2dd807119ee2e9480e8b7108f62c7423c82990f763d2c3b58013215911ee0238f1716be16ec0388cf7174a3d3c0548bad1cca33d47c18b4b073a1da44b641ab808e407467b83c7066606ac1bb87188357011c80e81ab036713bc1f287bd230a1af45a88b0f1dfa3d720d5c047203a33dc5b586070fa22ea41f28803097904160638e650209031e00580c703560dd40d9837b08f60274563447b866602746c78ac31da62b242d989410a32173c400918515663d3c3e78ab883670dd46c7804f15822e540d98b990aba3b4c20d8b9b06a60d5c1cc85190b6601ac1e383330b9e20043dc91b720ea17a423c8b9703e6455458a41b3809e06cc5cd83b120e106ce2d98d8f172a01ac19989410a8a2d0c01e807b0e2a46dc83a847923662e5a0d5c0c7001606ac0d9809d08f513c62d984eb8842362c1d78519214a173223dcac70aba13ac23d8ac289d72b1c6c58519084215745078a1309d62b2429a854706be329c5628f6b159a13c43d586759d5a) (ReplayFast.packedGroup 6 0x14941c28b6e991f2d442da8b6906ee39948bc8b3c98a331443bc879910021ec43df8a3516d2323c5b38c95167a3dd478483b716ca2dac1bb8bd7103e13bc5b68c1f164d32565b38ebd16e22da48438b650766032c66085190b9d323e628877b0ed22d4474481f31c9a31e67328b3c98bb3c247268b3c98a301c45a84c3387820ef45b9902d16cd052627c8481087220849098fe900cf019c0a44c2b873e3d525f5c299235a05c46fa8f908bd307e42f44be796fe149459f44938c3e18642494bcb8b6a05c42e98db903b52f1e1428fee952f011491f4a7b8c1e18642ab4a6d99c61d9a3f1c1ad0a2a05ea26ac1811691107608687e2881710e41e880fb0a02102c1c38f1b18ba3924236841d0aca19bc3128ec90916135252dc10d0f75293640e846e9493140424692148fdf3e8c3f790a0948b1f647344a2d8146010c6859000945314b47274a25882a4252511c05b17a9171e1ce83391e7a3baa248c39f0b8d123e248848f1c290c5665b8c51191d0c46146906084a30c54128831094431bdc180430d861a354479249ed867214d4751432b8a160caa36fc6e10dbd1e3e1da878e8d7b3b1435e40c782a2031a4f5c3331f7d1c2e87f870a93cb0ccc74f49d589fa44da1fcc0a91e310bbe0f683f8846f18e411b429f85de0a7a26ec48309b9002e247800a936f019471f49b58036382a4d7c10114f526b60388e5e93430f2c712417f808205fa4cac3d11e3d00660388018932701c47204815879620524b6c3cb2029256e1e38bc692af001477449538d060eb249fc7e7207124f61c180fb0836119a2ebc3db040a081c739432b8656175a401c7150f6e40e23f9c333236d171e2e38eea8fd714647ff47d78b663d0478047d181123e8a3e7c5f11fe51ee60218c788f5b339c71a47ab800a3ed22f4ce2d1b8e17a23d1c39d07323f1c7dc8d768bd315742d983c70bd10c062f983030d9d0936180824c8dbf1b6436f89ea86331eb441842fb84b60c6417d8d5a8bef2f7402d8bc0817b00fc05e807a863f0c7c0b641b38bee06c40d9440189221002165c2cb21251e3e3548eb085a3343c23d82d123ed1e1e288836e8eaf16cc6e847419872006c78742cb81520b2c88b427784663dc40df423784ee02d411b473d809a090c0cd45c18b82145a38cccef0602023a14fc679053d1c2e1ea910081b70fc406d80b08d7b121c1db85071c1612bc65e90d2821b1d2c3b5810c8d43040454b43ed9eca04ec1f692128a3b20040038ceb1f210d1602881cb06890b7e04c8a1482270b7c04c8a15022628e416f803f0202296c518851d145605c435e8591146a30cc50e8299218207cc6138715218e298452883db08fa401228ec2df14b6044c08082250d4207847ed870b071601947bb822919261474528804d023a28746be8a188e1717ec30b8a6104b2099c13182651ab21b146698a3e8d8b01941ea836e88f703ec75942df941e044c51c8101045611ec16f8a5a88f708ac3098623084e296c50c81ef03da08945158a35149a079c11783fd13250b7e0f781ed044e08940ae8a311456286451a8a1d045e0a644a9422b808e1c2a089c2df022608aa20cc3b319e908ae52d8a0f14320ec467a411385be040411382250456026452d8a1514323f740278a31149a08a451f83bd0d7a28d420c8a2b21821c5423d8113143911ee668903d057a0f6c53042df8e32026452d8a15146200ec080847b02ba0b7c50e8a3518660a640f9898f218e11f4528447b820238d438a871b19a2338c23d8591143911ee5268a310202089c112810301463eb451a832303ca0b6423d868f0d891c6667f8a0e8e1708941158d628d8b293450e8cbb14c91af611382250646079416b42df83ca0b7a350c1e1039614fc0ca46758d6612b2336c043143108a603a822904560cec81f4593844e08940f1859288f7089c11281e508f5177e1c48dae8b270c8c16b4591844e08ac089c12d02250b7e11382250d660b7a28ec227045643a2289c3b50d664252278c5df0aad04060808a150136288a262c2b91f21040626281011d7a296a262ca23013a283a080c5cb020228ac1fcc6210c2608a411281df00923c241f5854f0335040651885cb0c42184c0be84c51472155c29683f9146a3b140f18677044a265430982590c46099c0808a19084e24f405a89b487f328e429686210c26172c0be8557144616d4113822507f229340ae8cf7143a286414c822f13a90fe651c852d008a1a6c1fc91b914a23f6c83c873c898b288c51885b500e2089c26089e1009601940f18a3f146a0ccc1de8e0b149a457c50e8269227e2942260c0730672012c6c843eb83be01241f544bb86ee1e5a254c17100823d1220cc1e1083111ee35582d8883308a4112854b03350fae0e58786869f08bc296895a868b08a41128f0a85171cf451c4269891a43320aec48721ad03f601f807b21521c540098cd11f590176061828b0191000e001834f002b00040824003869e01740328015000609a461c8ac7157a0cc41be80fd15863d3c2778ab302ba439a07eca0f00ca0f5487f85e3087213e420b83731fd21fcc07e866d08d109a604e834e800700541a7805d0bc6027413490ff0b662af45078ac5158e0cc4291837d22ba1efc3de879b23c2337c7e9834515662adc00183f5192e3ccc5614325a4662daa120cb7d06fa2eaa00ac06507aa))) (q (q (ReplayFast.packedGroup 6 0x71418b82a505ad13062a2838909b5103e055804d0486103c06444238756108c77d442b8e32052a1f5c0690ade0dba1a2cddd07c90c9e2da8dd0815b02b46e5430d80da42ea11bc2371a7a03c2177c48b09a50bae320904e85bf18ac33440e181c23f3a15dc3c307822f12145c0710b760f1c3dd42678b660f3c3dd419583960652131c1710a5a16d466f8a9719ba1e8415c85c484b30ddc63c422b8ab6476a114c3891be5089e27f9044843b0b7c52341d1823a35f2089c989022608ac51f411394c2044c0e8821d04b2291c11481010c0e16cc1998a0f145600f41338a3506461644113820d218e098a133d22b14c908a61e081010982164c71184190452015419980cb145628645188a1d04cb01043864227844e089416b4229809613042c98e23083237fc1148055152629d45388aa1150a2a3c1c98bd484c7283c5158a512086287212cc21d03a2181c0898a610456096451c800104c60ddc52342638122172c30e8613044e460c5458a690b26388c53f86b7150229cc34b829912bd096654e8a95150a0a2c8c1422b822607443038227044a3a24109820d05ae172c30e8613044e089435b82bb146908760e883eb068a2984089878d1472024450741d1948e08ac19c85cb0c36182436b811303a208347448215042e185c03a8a610202431c52a8a3f043a09640288a9b1b22146402a8f011af641a210ec265147e15743118267087e04040a8821d044e089413189e7130a27c44e889db13c6077432a8d05056a10ac5b6426586f628fa131c5cb0c2618842a88c57147e15744fd42598b96044c0e88217041a3a2430d86090456040430e8263218e1b5412c821514c20dd428581f1064e0994381865f18ae3c0440088050fca28fc7028a6f14ee2aaa132c2b30202172c30986210aa21874131861b0226074410690c70daa1b5c10a82170c2e298437d8c57044e08944bc82eb130227344e989c9138e09d4171826485d7089c11282eb0bca262c50589df13de09d4132c58506190966310861d0c26078c0ef83b3009637fc2a8835506b21aec22b850b0e0508ae2e5861b022607441068e890c2e2984310861d0c26098c2a78a4705160e2c080822b218e077c36a8a83140227ec2f289ce83a3172c530861b0c3a184c1328259044e0894304866d148e3f6c115810105de164c729832d03a22a0c35d821b057607cc5408a8d17da2a42115cfdb04551e3600189ae8cdb0994131825904ce356430d8113148e19b43c649978a323c023c6c5cb0c361824080832d02a21b5c30b8a61044e089451f855d133e265c4d282e3056a09cc1898a350f220b6441586fb0f1a26f2336c6170b3b0e0c36244d58b021352089c113148d08ae51c813d141d044e53086210c2604040898aad137608ac1778ccb13ba181c7ed8a390cda16724eec10105de08ac2c98a39022627742968a2a93bb044c2e586130c3a1adc1128a2b146a299450c8697045e277254dc0511536085488a4aad99fe26ea551c05b20d1298630d8a6094ef16cc035822715461fcc83a8479155a09a453b4c6989ca4282631c9eb0e2931666c984a498af1464132826304b2099c6ac85250a4628ac51c8a9b80a245d2541d23915062a6a511c583124928562708bd694130ccc1e48a228c37180430d49898226291a30dca470bfe188430e826504c609641338101131226ec7b083db1d5e1c14101824900ca04b42ba85f90b6229945078d5914a228fc8798a1d00d6139c199837b0c3526ee50a8099141d26262ff81130b96040412c86130ce2188430e826504c6099c177859303a2154435b8c57146a28545328d59146228ac1e186970a4a26ec4c48a09042e163c8a8900298af1874080862104ca098c7b083db1d5e080c124801b00ca15d42fc839f00fd186e23e8bd689a3134418280df0492186c21f42f185e2033c69a4bd398c631645e98c57140a31a2673c68d1b85332e7378556991b1c84646487987b221e25f4cbe922423f624bdc12923b925c61e68ea490f3018c047449b92f625c424d897289eb375427a487790f221dc01b486990d221b401b4cbb874240ea1c0c1a1037d0c6618c838089b30e641ce84d88a2b14542ac83870af1327e03483d3235d05de0bb81968e4334943904c9980022caa646caaf1582026c55a4c6d991a31b45b84c8d8d321a5c6464c97867217642a74c8b95ca02645634be9a2422dfa51bc69b146d198e64f8be9193212ec64541bb8376351c3314c9580c607ec0464c8f8076404a62ec47309c2317263cce810f3a1f0440f4c7588e640e2637c6951b7931ae2738bd6986710e44109213027630ca62ec03b06ee0ff47cb4c51882e426a619ceb91d922f667b291e2946f2d945b48a3717b204f455d4bd986f60df46354a3798de31d45028bd88d071a0c36645c58b6a407a248c3311df9032e06583539d7a2dc2065cb510b6a172c03a8b69186631e45b38333191e31445b2847106720ecc0258f0901960d541a98b3d0c92325462e81f3146e00045b983db09220eb42e28550946f37fc863832489230ce403a8a37146a0f6c24883ac992b1d94675879d1002325263ccb6918662d442da806507aa3a240f98c9716ca0cc46288c7906ea20845b6832508fa3bbc5874c7996a23d4463c4c9780ca3abc5b98e8903e630cc5a885b51e12317459e8ceb103220042ad85cf0d8a) (ReplayFast.packedGroup 6 0x11e43bf84a1053e20263f085b51011215611682df10fa0ab410b88670bee0c5419f8339067a1a3c36e8c6d110a0b6c5c08d1f0d2a18fc60b80b510dd1a8616f846110f90b7e156821710ce17dc18a83a7004600ac1d080330dca1ba4370888310ea221437a89fd198a1914323809510ba045442a80c905bd055e0ab8d4e85bf0e6c19c802300fe02245e08bf518062fcc23c87ac855b085c4338315074e0cfc19c833d00560e8401989db05be21f437486e110ea221432c89fd198a19ec089809510ba045442a86a31b860ab4323886310c20ad44e942df842e219c4ed85f7062a0cfc19e865705be21d4371888502261a8c35b42df842e219c4ed863b0cae0cfc19c8023067a00cc2538461018621bc42185070d421a8c6e182eb0d02218416f886293b70c541d3839b095e220c25886e508a621f2067c0cf12f302d44bc49d381122fea4d5c33f067626aa10bc21710b517c644f8901124e34c446b42538c8a109a0e1c33f067617c465f41bd8386094c0de49cf939e24d4371891e939f1b9c36e8920937726ec49886e9123d0b7e15a80b518250a1614282de938724cc36e8930860b0c1468a49bb8dca1b9c48e48e597d223924d5c5ef0ae106a619f833b124606a444c48bb8cb219ec6e1488f911e288c47d488f8afe273a2c3c587071623ea3fcc7f9117517de30185f70bb226ac2fb85db0c0617ec44d888e915f270c44f488f8bb60cec19f857100463c5c44788ad867222b244dc33f067200d40118f8d0c7a15522fbc33b0c060cfc2fd8571062a26ec2fb8923115e085c10a85dd11da226c4de892d0b1a1b9c47e845d123522be301833b067e17ec2b889bb0bee22ba4e6c38b11f926ee19c80231e2e22b65f1833919060cec45684db114f0e2c5f488a6915b0ce44dd45f78bf6180c1d4839b139a22b42f0821509b6274c2fb8587113122b630185dd1159274e19c833b0afe16044e8c38b1125273e2be88fe939b008c78b48ad915a0ce419d857f0afa16041c588ff1aba224a4e4c035004620742d481928bef0ce419d85f71392157463d809917fd272619c8c870132301a4dec9bd125917de19c833b17ba2f445f285f71781223e45988af0b0a223a2fbc5f70b7607e42ae83c693872244372889c937b24ac37288ec9377026460249ab862a0ce419d85a904320e2c5f4898d91ca23fc372890091a3234437188d8862b0ce45c289ab1776180c4dd8acd137a0cec4c689ab13860c544e48cb7181217ec0008cb893930cec4c689ab138626ec18a833f139217ec2b888fd0aba26e465749c9937232b24dec33b06720e2a4d5c9ab137a0cec4be813c93631d0c3b189b0938f0a6474749c5a3a23b1c0aa8fa290f721ec1ae887093870cec5c944db80560e8426d49b993722b324e0c64d049d26ee0118f1707360ce4011833b01023dd40f18b75170a2d3c4be8bbb04c62d8a4d7c8a5056e22d218ac339170a0e6c19c8023067626bc4dd89c31c1640747ba8f170d722dd44e0838b0672154c48088fb0d360c542948c5293872b344dd89af13862edc19d833f0ae20ce41c588fd172615745de49c3973e00ac75789b2938332cc627826318c926ee1cd89bb138215ec4d78c09159927062bd89af02a20e6c19f8339006a008c01583a106763b6438c8cef1d5e1b4c0f981fb0af2180c1068211042602045e989c1032e1694481889311fa23940d282e91a6527065dd80911ea22f3a4decacd073626ee011807e935f0ce419d897d170926ae19c8b848c2f010c30b49a9875e104c1c18350934f04c47c349a5877e48624cfcac31317026457049899f4238c24c2c01b003e10dc1f983a306d9231632b8464904715540f0854e8de30cc43dd43c7878e377a35bc67b0c761bc435b47f9918e1b9446247d58c5a19a23b9c0cf05ce34d20dcc0eb1a4e06e2388cb4903c232a231bc0d301e1094638882508ac30f0489c42338c6e08ca287c2e506250e0613d850f034a060431b82330eda1dcc3fd87f90eba208c2b0852f070216cc1e38e09223e17420dfc1a50b0e06fa32ac5b517ad095e32a82570faa10ca333cedf012909de31b818104ed0bc632982f089eb13d433342f1834e0bc24c0c0cf05d925e613c8d4d01d9257e32d81b104e11f9617281a104f63b3a32fc0450b6a3c8a311c65f0c4505267db81488f1b362c6808d3b198d07ae0f59110881f362c2078e32884b121433e84b0845303ec20d822880433a5c0108681084a1ad2386c41323cd1c0e28490528dab203c707431f9ce63d9418f45c19f92447420386a286d7197432d836a89f713ec864448381222dc220fce151ffd0eae1d78483090a38541a8841f0755145e283848118650eae1d183ab194e159436a85168a630ed435985311f9212bc2b283a30b821b56014836e8d77097c12d814c8cdb035c1828cc28cbf197c4d486d9134d197e37086dd1381188e4e289ab0dca270a165c04f075e1084165462183d61cf230ec4730d2a3b0230dc6470495185e051847907fa3a043cc879f19a21cc46718fa68c2719f46d845c58c563f8a2c9cf5f025a009c046459188e60f2c7ac456f86fa3c8a2a8c473061911b6270847317ad0fb61f6846c89b70834677448f8196380a18bc69523b231ba152cdb91e0102ae6e686431bad029e0278d9f073a123c1aa40218486013c01080c90e7a406405580a71c66)) (q (ReplayFast.packedGroup 6 0x8340d3819f1246249431481ba833f0cec19f809508ae18042b88193006a008c0cb820d034e066419c863101e22fa41c58fe711fd066619d833f012a115c30085710c0a0e6c0c98f75074e0ce401a80230dfe1c0437b82ad032e077426d820d095e066407888ad0cc628dc3888bef097632720ccc4570dae24644758929124623040b0827b05e6143c2f286c28327025422b833f06720cec5a480f10c0218142b885530b0e248a078c5810b1a0cfc19c833b0c0215c44e64095867e0cec44f81c1124e03c404a81931692160449685710c02067a0c9c09501e2070449381931262195c44f83a9074e0cfc19e8181116a235c1128641209a207431282c90dee1a3204ac0f10382249c0c98931113e19ac04a88f10332060445a88d7059e41320ccc193126216ac0788339067624046908b4081e307040c98931113e00d4011817d0332065c8ba828d0c82077412581c3016619ac04a88f1041603c419788c702a203ec0d081b910a1070e0c98931006a07040118199032e05f4493889f103a1b5c19f833b0c021bfc380820d0ae2247c47888c7034e24b417281610b0219fa0e0c19312620cfc19c863d0382070c411854f0c0a27220e1c1930b4624c20e0c193126218f419f83391995064e44f81c1033e064c46381a10dae0cfc19c833b0c02181430390270a9e154c496862702fa06ee2c281ba8327067c0e08339006a008c302820d0c0e192c0c985528383227c49381c1118e06842e241c1913e07040d281c312590706493889f0b16084c36b9063105e1d7414181c08427025410988f085f3011485940f185f203c216fc6f905bd157e147866c8aab18b4202451586fa197a145c33305150c46326831089ab00ec91544d18b120a120d6c1ad0a29131e27c8d1c88c7011c67943eb87a60faa22bc68f033d041e0378106886300ec9034303879645fa180c473200d0bd62fa899485db00ec9114245807647c2031c063048907de1be81f680070544001415d82ba3592175c33323690b9e07d91ba8553057470c426d8f2e2b2212bc1a51f11069e0d081a51185067e10b815e831b381c56c415f812a219a078c3a9074e09b417a8ce681ab23e422988f4812b0a7c18a8307012a1afc36e885d0efe117422985a9120224341a18926812b0c1c18a86e5126a03c44988095124e03542bd857d135626f206ac6e5126a0c540788307126209fc04a89270c5603540af87fb104e19a206ac6e5126a0c5407889bb060e24c413f8095124e06344c68449122a18ac327899b05fe223447082e7044203544318774831b24c414f83150b120d0c4868f7f104e20cc3fd8d1702be266c44682ff11c206342208914831b193c06a82ed062a0cfc19d819f0af226f40d3835d0ff210cc25a905882bf178c2f985ef0ff226f40d3881a812b025418a830701e21b9449a82eb137a26ec498827f02be063445782a9131a0c0c2f983010da6266c34384b5098e2234470891505ce08841ae80d504ad025618a830701e21b9449a82eb137a26ec498827f02be063445782a9131a163c01583a10ff2070422b85e31336223404a843088af1d7c41987590ff6157c305866888630a7c19d808910f50bae2ca89aa855306940d089bd03861fe20c6c315067e0cec6b589bd031a069c10887f8831b24c418a898d067e0cec6b589bd0b060aa4175818d12190bae2c1862d0cd2209c3fd8d17089a24541ae85630862178c17542a992620c544c6833f067635ac4de85830c9e21440c6890d0faa20cc235833b098e1344154888d130223820c6c5a7067e0ce419e864919fa347c2aa85db11c205f40c689af106a235a0afc339067616941c540f18b521b94493829f01e2247c22e89010686114c48640f18dca24d4436892d124e0a7c19f833d01e216b42d5889f12020d0c486845b0c7e214468f815f0dce2382078c6e5126a21b44968653103a235c10f82730be2240422b890d09aa357c22784630c1e24544288a2101a6057c46380f105ca069c66b44d591ae249c01a8023113e066426a45f1903a249c14f803500460dd41a1890d0c7e357c0cc85f090db166c4d546e7834a194c171822108b6214413e8445122a034c66b905e8dcb0c5437386e510e9216e48189290686243a2d4c9cf0b52168c44d46e58dca0a7c01a8023005600cc22e885b10da273c43b834308a621ba4e7c5db0559270e4448343110d238e59583771659220e19f833b11fa35ac449487b95ba0ddc56f46e5862a1b9443e4863833e0c5419f833b0af226f40d381a50ff20844457485d939e23cc47886db11d1215632388ba8edb1db46f7477f93861b9437089348c970cfc19c864a855b0cfc19c82ac8edb1db449086e112391db637486e312651bd644b86e911391a8644b86e3114118e637188e28bef169c2a942eb9336223216fc02b0742023c67785f313350ab631e85a30a9d0a7e10b85f7062a219c15682df10fa0a7c37386e31106221431d867b0d690a7e16f887d055a17dc18a8339067621d414f8861103a1174225886d05d6220c5c0859b0d2a21ec63e42eb853e218416f887d10ea1184019802308a6030c17582d510b50a7e43a82df10fa0ab410b88670bee0ea41cd833900460cf41d08033045a09cc35088430182215444186b90c760acc21386b50dea21bc6e48681110a18e405a8d7110c6306460b8c0b0eda) (ReplayFast.packedGroup 6 0xac0198869005e0b7c04a89fd198a0fd4078829f016a0334230844d019e070c19c833b0686270c46080ef82ae14046ab85ff17d1033e08980950c8622ec06780ef1205033e04a864302be16542d3826d02fa070c078831506761b8448988ff113a24ac1f3827b037e0d742ff87591722345c360842c819b02d40e180f1062a00bc0c0844b0332033c06680ed909e1b8442940cf87ea070c078829f062a03b4067885b06861b8447f419981e200bc04a833d067619ec13540cd8386044c0788315012a190c45d80cd032723fc3708902819b025432e8113067e0cf432186250d02057c2ca85a70af609b40be81c304fa03c418a802f067603bc32886e1113a24ac46f815b037e069411087591a521dcc066888b099210fa077c0950c86057c2ca85a7022622ec49988a1125e18b412b40cf838609f41fa811301e20a7c18a802f012a0ce419d892511f6056c3708be910b615ec66288bb1112033c0774181816a0fd40e1811301e20a7c0178095067e0ce419e833b08d6195c31d8d5d0b52189445d82190ce61a0442d827b0ca203b40ad818111f624445f4857b0b36069c0d2892283030d0c31a88db11ee08841f3905f0e6a1cec389875d0a3614840de40ed90920d0c42640b5838600bc22e844908be02d413e827f109d02d60e180f1062a00bc04a80b501da190c0778925109a244410f815b0dc2034c31b892912f21cd466289fd0af6222446089ab05e2248a076c1c301e20c5404a833f067203b437089250bb216942a740ed8226025445d80ed0b4a24a2077c6430c8e234a076c113012a22ec0af8928816b0ce419d80b50af60e2a05ac0ed01de02d442140ef8c6a21f40e1811301e20c5404a86e10cd220c4387818101de245c42a88ce81df03bc0e1418182260254423885510a503b631a81c3022602540c080ed0cd220c438781991176191c4678193108d0666078831503861b8448b88530327056c5e340ed838603c404a88d51226213c0ad80d301da1cdc3e58405092a22cc16a8d528303070c04a822d0302244c427815b01a608dc12588b3042a22720c0c635038603c418a8669105220c43b787cb0e1e08d4159830910e203c404a85550c6e12546a9884482bf025419f8c9681e3025437e802f842e219c0788217012a0e9c1cd818103260acc08984ab0c8a22ec3b68311005e0cfc1d480f1042e060415683a1073602540c98309022637c4159833d0c761adc31288d10d020ad431c815e8327044c04a80f1074e0e6c25586450326085c0c082ad067e0cf435188bb0eda116c0b68b26830303c404a833f067a0c54352869d0302044c45d86250326195c32e849510ea21f4430888510e209fc31784b909e9064e0b0887483030254078869d0d4a1ab419f833d044a1894130861b0302105c7e84181874e0e6c6aa40f18736008c03f8095067e0cec43a81810326189c321863b0c8e066418a86010c0e1bcc0784199836e085c04a86d70eda27f410d8d5305660b340cc816104f61ba44e588d5049641520ccc8ef11d63d6c4664193830221d40898217012a22ec0c983150eda16a40cc819f0af6180c2cd86b90566068416a88b90dc6070e10b88668343085c0d086e311da23340d2827504ed068610b80950d1e23cc497838111b1067e10b831506720cec0e1838b17d21b8c481419991d61b8c49441938226025445d833f06720cec30086050c0e1bec2a780f18ae2064c078821283270cec19f86010c0e15c419c8199032606941c58be911f9066626d81988327181c30286d7042e0ce419d879502a2070c1c58be9033e240c0be8aa48303044c10b8095030222ec0c988910d4206820c9c113012a22ec10b833f067200ac1d0833b042235746b58cef0eda0c5430286070a9e32ec19c833b07162fa40c98903110622f46b68c090bca2fc20c0c2170302224410a88a48303025431d81810dea068618a86070341060643a80950c7608540c083150dd222ca0c0c2150c0e06620afc21711d209cc0898095067e0cf445d892105d20b24312868111ba0ad418587910ee20b3c0af83150eda35742d488971232060411942cf8bba22aa0afc11311762484174833f06720cec36b86010c0e1bec2a78571123a24640af891a859323a419f83390cb6195c156891b123a0c5413f86050c0e0c4c2a78791123220ac164415f84fe057c164426d867e0ce413642c98c5615f433242ad8cae19643b6428d991a2adc0488b4a85070264567426d8bb2155a125c17d067e0ce446a8181124a22cc32184f084330a7c2d4845d11320d0c4494213924a161449141c386720cec1c588e4838314b459a41bb9096056c47341b9807e3aaa0d4cb35174a2eb45c08f2b1605064e44781a911fa1624495415f9aa20c4a04ac0950432057c3038095042a066204ac09508ae181c0c941a782b6034c69440ef81a6056c07741938326068619c833b17d227420c9c09508ae18140cc8339032605f42a9809508ae0e6c011833b09b62fa41c588fb01e201fc0cfc33906760e2c2a98be911f6068491c8b7e83330ce419d88a683270e6c0c98f75012a115c19f8339067618140cc864b19fa43140ee84db033e068451b81a717c231fc04c8c02834f0ce419d8be90f2e2b0a0d0c33906762e041bc826c833f0e9c1cd8ee28333066419d833f012a115c300857103261b5c01a8023032e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259436c89628ae315c45db45878cba43aa2c2c0650887110c36245819d1a04522becb6f06fa2d922bcc9b3159915c61be8b848ac740b4646455789d22cba2aac52908d9153e05880368887110c1b9444f889e0dca290c0a319a23b9228dc68b0555143e030809b15b913ee1ba882089eb04ec36584d689e313bc8ce44dd821e003404544db96222d4c0f981d516c9133e21484be8993027403044c59a262afa215c42b011d12e61df84b189c21fba255c7e306e5129e34c89768917026c030446d9c621f7c8e7446b87fa2622230cd83134911761fe80431f2d116e239834488af1acc386445582523e8a229c03f03a9113606c8270837314a40dc42f1955e2b5c5688ad515b22b3c0b8803d00f6335417842c980e20b22178c2991cc2263a164c04102e20a6416480a305e1112e0428c8c8893121c72b417f8e5e05fa21dc3b518a110be0918d22885b141c8fb847b01f6105c3548a4c884f04b4833442580ee02a401b441180ee3c54125440f81f601441d784211d2a36ec2838fd11c3a008c4cc440d8406164a200c4710a750e8607d83a0848701dc054811300a207741218401189214e47c24409a0ea2df20d7c0fb225d03ce0268adb14762c4403a812d0a7602a489783a3211a03cc07c81af0ccd0c4e21484450625100620084112195101634e8ee287e7101c4c343e79b5a445c0a082aa878f1084011840e875b1b2442043a998e2114473d43a788121b2417743a1883645621cdc2431f82031401883f5232618821c0c47919b50de602691f486cf0a9c08b435d881a39ea140c5c305010d4e1c48c70867f11e46f3433d8a1631ca19dc4fb096104d607b813508750ce607d9022865f2b9460f8baa862b3ed408e84d68627480c1b343119d7a2c72185c5b519910bd6762835285e71a3c6c28ae285e31c241ca901e85d3032c56c42e580820b2216fcb3f0a4a2e0216ac4ef00c10b3e5d285fb174d0b362ff8ba68593028c037817105321c1c3a28e26856b185c87a87b8855f0f6c80242ada39a3d3214fcadb15ae2b541318ad8850b20b457142818916092a13fcb61169a098c5b9427b86ee2b6a0a2c48d028908ae4da8eae844b098c5ad41c3876e01cc24083d9049506d63018ae4834b1abc512404b8b6a1a6c02583b31fda0d541fa85191bee41ea080c3f50c3903b65738001177102ae1be8e8280c32cac0e1809915a608940d28b3306f603b40e1806b0456040403a83db1d5e289c59a8027003601540308b250b6a104c1d783bd06660d6428c85cf100234dc3d287790f8a0d8c23883e50852092c26f83f30155018607683db0406024c08e81a51666089459a8eaf00c200a4513837b038601ac1de833302022cbc13d8b23164a16d42368b31028e050c0e28b0922be11e441b8b27036a2bba13dc225166a069459981c3164a09e62da8277807a3c0c664423380b608ca0d2c5ff01db03b40d28c8c84eb196c32b85ae8047008c21242738046184a06cc02301b106be01181ae81c3008c070426d80463a8a135c0230cf909860118f6284af008c17a424b80460eb201bc023006d08de2da91651b723322064c4cf019108ae11581c3140a2ca211ac1f303a908ce0fc85bb078d08960d282248457069459a8225991a17ec07641c3956a06965958cff038606920c0c5b50301088671e8db9232d087e3b28e611c4d070e594837703860edc7628f75164e2c8c10c8b3504c62c9210cc3b71d75070e1bb8b2f038607bc59a8b2503c6399410bcce11645070e1bb81c3166a2c9459382630427399459141c386ee07b478b8b23008e2bbc74087a10ed22c9471e85fb166d06960d28ad2837f043437841bb86ee47520d3cd09133906960768eaf003606947058b2e834b03b4757801b1e2e2cd43828b251656069480e8b26834b16d403883bd0666457c5848143166241d44008326834337d4085419f8d160aba0ccc47309c212820c9c39322bd06261ba842e8303453c254415f88e613847cb415b89ba37320abc69b0ba236d48e541378ba613140c340f1838a44d2077c1cb1bc103b664c8b3681bb008c054804f006d035e3268d4481ab008c05480471de204541fc814d0d76035c06e8eb503120302069c3b51ede1acc84940cf890e41fa066c343027903260118ded12a6092205ac0651d120f540f9822b06e502566a080c8806b1974462403385022cd2017cb9706ee2e2a015cb8f06ee2e6a011c1c301e20c540178217012a008c015845d08a2117c48586e1121e33144fe82df110e22fc0b181568057008c078802f09be085c04a8339067600ac22984611aba16a422580d50376212c44a8907120a2fa42c680d30b3634a40d289088057008c0e180f1062a00bc04a8339067600ac48588f50dc2243c66289fd05be221c07788be8057070c08980f1053e00bc04a839b06720cf419d8645094e115445d8427016600ac13e815b006a00cc075850119ea1cfc38788330f262fa42bd80b5019a24cc2ec826d04f21ae412188d8819b044c04a88bb0386056c13e857b016a24cc1428928816b0ce419d8d11038603c414f831505d202d45c58b8915520c2a05ac0f1062a0a7c1bb8b970d8204da01ac1c301e2064c18a403382b6238a015c1c301e203b418a402387ea070c078829f062a00bc05a80cd08c21134067802310b61b8447f83431249008e05a80350046) (ReplayFast.packedGroup 6 0x338c0cc4411864604b47d78c951eca43f4013908c84d312341348ed50899046e2dd8e4d1ff607cc14a808d0126009c08d43a79d5210421b3c3831fc10d861df84e1214100961e88501187210e4909801b004a1b442e3435f8646140463b40f387ae03cc1c1836a85bf0f4c1c1836b022e14e42a68e8d0b020d9c1af41178706014454f83550b2a0e7408b4185826212347538da5015b0d9c0578e3303ba123408b80ad1d4d008688481dd004103ce1c183eb07a6140421c8e4909ea15b47b283a708cd021e20e8cda803303cc00c83c1010e0b7c5a985bb06c2388c5888b53032606145b281f3203a078c00d8ff901050b7e079801905be2d4a0c2c479032606145b242df95b607e47328b3f1d7a2e0411082370d2a20f45bf408787822ca4277856700022d4c5bb85bb1926047416f8b11107e1ef40438fe10cff0dd4873440986ea10060438fe085bf159c0008b771d1207cc0328b2921a22df41b0847316a616ec1e082df1b2a032a16fcb53030b078c7328185167d06de23c85bb00e212643b483930ef506160b888591325021e1ea8065087a10e4215401981e610045c18adb0bf60f0c5c08185162200645b2819316a5006623c901d03c641bc33b8039167e2bdc5a980a30b6a05c442c8019010e264a0c2c0f308022e0c2b385fb170239945a9818516ca1a6c0db82df081106de7328b3f03022f2c57b829519ea0e74778418596a6399459f85fb17020c8c80e81e30bfe00e45bf8185046e06dc912456795b6143604d8b2889b70e1c1b5444fa0563c7220ec299083910062008b82881317fc5bf4401a05a17ec5c08eaf00362ddc19983bd08020b545a985b500e21c142ff8be907d210245eb440196a6388c80e8b1122be032a149ca6b04063f2a079cabd01e6044c04e809916522cfc56d84011702180c1498b83007a2dfc03d83c10e2a1c5c3db87bf183e2df42708473103e0dd481c8fc488030a4c5c1803d00be2dfc03d871d1a6e2fdc41e42938bf617fc5c08b7f04f22d4a079c11301e62af404e8099165228ec5b28adb16a6113c57b804d09b62e0c2008b8103c2180c5bf829317d20e2c5bb89a319a510061e0901303260c9c0048b111002100479c44db8bf640b43828f61170204b487981931621113e5b28b53007638d426d871516ee1e9419983bd089e2e0c8098efd17022df43018ed916fe0154834444f8bf61c147b08b81025a43ec79c440996fa11e40a18b10852707841ea80650e1644147448329039203e411f8ced0526113c362429d8076136a079c113053a2af40ee849500d6027404c8b2914762d4c0798adb22120c8c535810308f23a5c5c186810812415c1e085bb16ee431c286833316fa2fa450a450d83ba072c28692110c0e1ad2204cff120ae3a2214ec29d157a0774089809916522bdc51d8b5315b629ac5c185bb0812180c3038b81048a2e12204c11303ba28ec56d8a6b170616ec0358b7f08122e043028b8509da19fc5bb843f06663f941f487bd16fa1e942b38ed88cff3ddc7f8806507aa2df487d86c1134110262dd803b00d601ec70887150a322a7c3858b77183e10220aac0a3008611e42368e311c9e0554685467d8d3614b479d867d0f420e547fa467d9f423cea33dd1851f3519ce1bd83e88ce33ce47cd43b98e2e0ee2336c3c301161f1c1f244dd88fa04a426e4651877e1942335ce0f216a2692334ce8119f20c9a2c4ccd51c6913461bb877c8633162418c84d082af055c6da8395205e0f92333c1291f463e740cc466587860efc5e14663877a0ddc84790868cb33fdc71846578d2a38d4122871b072a4912129c2530c8a2fe22c6c36d205216321b2c3af06ca3ea221ac4351b99116e270845a8ca711e42398c2c8ca30f0c4a6464f99260cac6c6464b87320e8c38146498cb60dc2321c7d90701190634d862e8c7f0dd42ad86c48c7b2c2c8b48b4c86f302a41bc42c181761e0c160463b885202d231ccfa50fbe3a0231bc0710b6a44fa1f8c5b51eb10fbe1f783f1023110161c28f0f0826261420983af0a0a101401a841e8c6b2e4c5ba8b6316420ccc8af463197122c5c5ac8b6b066646322abc4e10aad18be40f8ddb033118b68e18bd68c573f8480784370d4d045e09782a3022d18a638a8e3481c300c4070462783e608da312c03b15fd18861c18e89135233b4362461b87ea1302309c6ad0e19182e9258aca8be7026417845f18d061b34342824a8bdf2cdc04d8ae88bcb027459445dd813a2b4a2edd1d323b9133e1ea806509ce0f2c36087c50f7a25b440b87b70ab6383c1b98395099d136e7f884db1d1114c6283853088c30df423080aa8bb300f454345d18b762ae22e2cf33215d170e1e785af82e216ec0fc89928b5b3bf459d45ab9426026450b45a786fa2b1a28dc51b1a0e01dc12544ff8da61b3412d860f0ce110d627f843481930e8c06443ad87ae0eb2242c06f0b4d038600f80e0844f0f441134405890a10120d2c3b50349037603b80dc8a630e1c29845a98086271228bc3870a2d169e1988e4a87570e141d5426780da099a2d2c0d9029d168e2628b86889b140473540e187e2038221fc37518e22fa20c8c96f03221b7c4f4419193f227dc36c89f481c3038421f418b8476062c0c8844c8b37010c01f8ab08b2b0f4c1f5836b0b1d15c62b88b9e8b1f3b2479a82708b1b036c01b458b92ce)) (q (ReplayFast.packedGroup 6 0x33fc01040b197720f0427f40218032008481680190042044c06e80b085bf2b240018ab483172c7423c8116816302c41c18400830f2ae45598573157503760898019004201940c590d10042044c0588d2b016213c406e83c105be0e0c0c38003156a2cc457784730076200c03d42df816213c41c186c51fc2156c21482310c0a3a2423989b903e60a9e360881481bb019487f824301ba1f8c2ce418b816234ac058818b05be41dc15342df80062c9c55a8c8f15dd0a9e0588187076202c427883d500ca43fc1ad8e890e3213d41c186c51fc20d441f78445088e11041d38975126e25a418c897285431d3c55d4231958a0274598418b80ca4344058818b00062c9c55a8b3100d6404c0048300831702c476881878f922b22058c4951eee1c2c7f88e891926097c08e8187031602c42148231160a2ebc25c8b1e84633ddc7f88c93023a1254385818703163a2412f80b108520f0411882370b6607cc87d83830d8a156c8ed880f10261fa41b08b5b1e5a2c6211bcbad163a12c45814231892a3ddc249859c8317106c1a64187992604747f88f77030e2b2c5d78b61163e2dcc1df81931afa2ee47688b04830f3fc4649811d06523ddc87d83c1025e061c08b85b30462062c55d8b0f106e2bd20c5c69b03161282118c495065631120c5c7e10fb234dc41f83271619061e24a8e8904be02c4744838301fe1b140b6844106a104be7448383089a1b1208bcac916be2dc458e810380d616ec14c839314b5008667f8020814f0f0c04d8b27164a064c5844089963e064c5b04021814e044c2e2860b0bfe15b4044809915ce2b9456b85b504ee2b54300809915ce323419185ab092a15e40108245159d02be30085788113323419185ff0b5612545578ac9158e02bc5598ab901122adc3008acd00421a545588667004a2b12044c5b507860c2c11b8801011220fa057c5ff158e2b24191849500ee2ae40818ab703ba02bc1c1811705be0fac2a6812f03160b8435a82a705ad040e2da81030786283450882b30a4a0c2c0b88237100220140448ceb0f6e1d440ed8295134e2b142708473061a130c0048337066a19e415081870f02365c3da82311561171e04d8b328b8b32342b6818d004a171404c8ae715c61a6c27084730c8206643d683750fc22b3c69b804f08363eec2ea45c595922b1434d81990fc2160e69b858081e700ec6cb8b02804b03cc01245818b8e2b222b6c5fb0c15029e67f80a68acf026c5938b23164a1a6c11044ff96e22c745a581b716bd12fe5b68bad1632064c5ad40f795ea2bfc57790091605029e0898c8d01ee029a187c2450af103de2f18024814f03dc08980990ace029c3018ae7061e2b543bb84c10c0e2b3c1fa86570af10c3e2d9803d199a044634a8370814f03dc0898099014e2b4457184e1191a159c572811115ce16cc13b8ad503ba0c3c5678245086215e428588a8861f16cc13b83a115a9044604c80a715a2159c7688acf01322b5c2dd81e515c611cc2708c8d0646027415985e30c0a15e436084311afa1eb445b88a3061e13fc45840a7813204441c2860315ce16cc04c8ae3014e2b3c12283718c0e15e2053c47309c216ac1e080a7023a181c2bc86c117ee130c3db8800822332342b3809915c616ac0358ae502222b9c2d9837115aa07741218acf007601ec38a885920d50dc62d98cc910161c7c104ce351b2e2b3a088c5670132079457185e30c0a15e480d8950820313845d640f78226178c6468025191a2abc0898567158a03dc559838302022ac476980fb15923e7c20e8acc820304a423984e11f461d0c3a587e708fe2b342858605159221cc13340118b66004207bcac5155e044c07b8603159216cc55c81f90c0e2b3434a8e0f0442203c55b87db02021302008c1f902e2264c0088cce81ef32342b38aaf1426178c563856d04122b2455c81f9046e2adc30480af83ba014403b83231f3e142c19580f702d232f413881c51c7205dc05781111c661a7c16e42098ace2b1423984e1155e01b450983c10bc607941c18c71157218142dd81f9159a406c3608e0f0b8a204c46487e918460bec25f8ec9041210a40d883708adb365c64645678bc6159c646856d013216040128ae28b0302640c68acf0076404c2f68ae68adb160c0c68c8d0bc615b456480250b022b122c1c18d0ace160c04c8acf0076404c5738099191a17b45248ae28bdb02640c6838318e22b542ec85958c0a15e22c1c18d191a165456485830d3606643f08d370b8f0c9c55c4595991a16042c1ca4915891606557818d0c062b1c770847309c20f0434c89bf20621b043f087d9102e1fb43db86eb0986160c04485ec8ae706dc55b4567991a159c0c6869b1b2e15b4035809920262b448cb800922f515b634d85b30782178c5578ab3004a2b1409490410331159e768855995ce0264564451b9ae60d82249ce891fe20f5403a86031f1606cc28d434d8e1603fc84240b187aa019403a8fe106e60e147c585590366187c249824b01620d3401b4351876214f467683508a37124c74c43a78762151c1d344f585561a2428d444d8706013c20d87cf06ad0096012844c88cf196c724444d87060f4461c84390a0239241b5801b00d239dc2b983550c320e7490984d302761b3c90f8f651b3900961c283d1187210e4280836b00d2009409d8bd90b1d107634a8bf7100e) (ReplayFast.packedGroup 6 0x2bfa0bbc333072601440ee83a1075206241c481cb0a8a36640bb8275153e0d540ff83991ce50626270806b06660dc41bd818917650ea65868aed1dfa18a21c9c4e100d60e4c1d48b3b16963bf438a8189007201ea1d4c03d072a0e9e6338b5e872b00f433d439396162c3401e8c6686e313842b08db307d109e65858b0d163609e458e432f815e044c60f806b077a0ccc0578085022643ec1b88603065e0dec5ad85bb17ae181487b43718646180c1b88c711cf60ea422c816c86e3138419983711dfa1c543de836121822d221b8c4e116ba2cec1b0803d1b01083e5658ab3041e2b241b88333159646143de84e106c22b1c20e89d8841f2acc1078371983e2b12107c06f0666180c563837b0ba20fa208bc113011a045c5318410822f044c08b87f506e2083c5298410841f04b4191816909be0ccc239820f1dfa1ef43ec8361093e0fd420884c114ad0dc63fa812d02260e9c096832302d20ccc1078efd0fb210442858a5f18de299a107ca330821045e096832302d2137c3fa83330822294c5198efd0f7a180c1b08a56811b284c208400d801202bc089808d001a01ac08b8b73041e307c5b6420f877a2d442dd8333161e11e41cb8ce313ca1efc270849f06c20fd45b7853d0c0e2dc420e8634822f00341de8333041e022460f8116811302245dc4117a1f601ac08b8301097d083e0068c1f092a0e4c1f783bd041e0dc21c9c1e118e239ec22c8451067a31144a4420f877a430438a839309c2083a1c9cb5b057a2c621b8cb0b02062cea107c333007a43042ec8c670e2e2d8c3df83610c0e2d72079c37b206100361de833315962aec55984791572064c7a589e5159200343d3860320d22b1a046c009066602bc24a837100d609a404680d707262dcc1928af51f7a18a206bc12d0a7638ec213408d815e09a4199808d16e62d445b68efd0e2a365c71a8af4811b02bc1348333011a2ee45d68b5f01e6319a046c0af04d204b41ca81e118e2152c73d87f708b211440b580d717fa3e14107808c872b0e541f7cb4d175e17641f5c60517790e5609683a71b2e0e521d3cb5b06262d1a1cac12d06660e541898c6700762bc21cacb3b0bb218145b143938d360e4c5d78b0508e613843d6439380d60c04312901286e32b2c55d8ab900e216ec1348ac509c241d43de87d906c22b1c1afc9bf13b100260578113157e002426483518bf62e3c5218eaf0e0a3d842ff85d7004e047409690f30ca62e345898b550b6a064c41b827716ce2be45a080f9208d002655f80af022643e45c88009162613240578113062a0d445c7835f168201440ee837109c2307c5c5437180d621640c4c5b308f246140c4856086bf16cc01e8277199a2e3434a860717250d4618a847916aa16ec1a88603087e39ec30283f5172613b41a2435183ca11e40358b41007a01ec38a88590ef10c565b38b55020711e40814009957e00242648a43082100265c88abf00d62d9c18a8b8f0006404c030800900760c0457c8f5717150c5655f8b9121f20274030812d16aa0c4c5a08603087e39ec1fa8c1f08b62e2a189d0c119aa046a170cb0d16a24614321418596ba2c6c0c98b6e815f33fc1708185098a0c4c27680ae862732341de83330bf60c54035809915a22b9c23c8313031a0c8c56b85b51e721eec38a87d9021a38d403d910d052a2b3c01e868f014a2b5219bc37b0ca90c565578ab300da17fc142c4790bf62b241de8333158e0dec3164209a3860fa20c2c2e1022606142628c8d0132082427684e1050a15e2104c5fb01322b9c64683bd066608245718f57105a2b3c2bc831506be063218ac313072a0bb2104c5fb01322b9c64683bd066611cc56b8f390e2a0822189ccdb05d71f6479c8ad6830b2afc646818509da13842bc882d158906166468aaf078601b42ff83330bf62b24563837b07ca1efc41d82eb157216042da8abb1e662b141eb818485d717ec5638ac9156e400c55c42e1a1f20b84189860b066e168c04c8ad115ce0d4426f84ed07c613842bc8ae305d6181c57242eb866611e403585b3072e1d1c175880f0f4e15744ad8ead0bce003421486bf06290d4619991850fb21ef404c8361221a04445724337862643e42d1809915a2180c5728351066d0a2e266828a866f11e41bd8361068a1efc1fa87171cf6430456a4313a1f22b2c5578abf156601b423c833715920bac3d38aa3158e0c4c276837086272abc036847905d61e9c5518ac7101e0ccc133876b0e4e16cc646805b0ac20dd455c81f922ca022c2f58ab7023a04a435f81cb0982151456283130a02135a19bcacb21f20cdc1a8c4ed0b290cde55f8aaf01ba0c3e3018ac685c30cdc64682e11eae182c2d18099159e00ec1a88ae70b66404c0c6832318ee140c187435181320d4438b87bf036a0dec7f2859486c30dec87343519eae38d4567433785c243e45658aaf157e323419a833709da15e43038ac907c62b1c2f48ab8866f03745638501066e2aec1918c76866f2ae456485810d36201c1108ce3156e186c2524335955e180c119cac70aba0dec1198ab885c3323487c860b0b460ccc170806b01322b8c2398d97159e00ec19a8ae71f7a3e6a19ac1b508e61384199837b17ae0c662dd8ad685c3182c5578ac500da138423980dd158e180c56485b305d6203c3038ab90af207e470740dd95460dec5df40218032))) (q (q (ReplayFast.packedGroup 6 0x28c164830300aa4712093c57b0b66290c55f8b5504d62be40938661168108565e487be824f06245b3833706462e2c7a98a41147a16cc5898e351afa10c438e812710b221943b4821522ca1f9442b4189825e062458942938d2e181c5904279991a182c08982790ab22f6c26290730466026456b8ad508ae06340978f5315a108ce1198aae84f3182c87c84c504f20da404c8ad701322b941d7805f15aa103c56782931c210da65578ac715720dec2f442798b5616cc1358f53066616cc1d7836901322b44567803b04f10da61998aaf15662ac455c805b01460da41b8c661156d0da603681711c7a010475f43138b6606341898099159e0bb43038aea86272abc5598ab903f247fc4008a0285e7026457342938a32104c4c8427988620bcc666426b9b1e0dd413c410d821a33fc11cc5fb174a2e241de8333149e044c561806b013202745708b2f0e0a175c2ff8f61023a04b41948ba317422c5c5ac837b08fa16d45eb883709be343457e410d99fe2e9c5c483bd0666293c0898ac300d6026404e8ae1165e04345d28b590b76180c5d1837b0472104458b8c1f174211f45eb8605188908e65c4809915c202745978603174615741bd8b590b7601ac19981ab168a1fdc57e8c1f1c6a12dc5d041ab96b22dac0978b17031304b4189412f85264302086cb8915860274597809915c201ac5d383bd0666293c08985b3021a2e8c1bd855d16b21ea40f990c7174212dc097832308222c5c71a847d15fa158426f8d0c825f2b0c3188e351b2e2bf2086cba70b662e24561809d165e026457083bd0666293c0898c1f174204342088b17086227ac57e8801132e2502086cac316d618c46cb8afd05da008e3038ba8803b33fc00e4021965e026c570401d8012044c00e902d191a04bc1d7802107063804787841313523d4c6fd801b021a0bc2010c12f01320f4c2fd83af07063804787841313521d042838f531bf62ac400d8039130a04345628ab3156e350c1b78abb014610f47178369045e03948b98824803b044c004812f06e20074010802300ea0f5487f826a8047177411c40218042007611c8e1f0356323431083d507063c3c00d81890826261400e83af0046107a0d5c3831bf606ac3108acf15d22b945738e9d15a906ae787801b075e104c4d48383021a06ac2028acf15d22b9c56c84d515d508e65098aaf00ea0f5411c826b159108e62e581ab158e08e455c8e890c4e2ada1b8c113001204bc0428371191a02640108ac886e30214004812f191a02641b88f53158e1d045628acb0b66387c5588ab301460e0c6fd8ab71992370441243718226284c1d58e2086ab0efc5d741d1955e0b7c565412f825e0d548168ae0825f2b0c0978afd06aa2b8404e81d0825f04bc7688ba4825f2e9c561812f15fa0264570800303a32cbc7bb8ff11742324c0e88b16825f0d540978ae086ab0264561420789f21bba064ceaf003608142ff84130a0e3ea469c8c2b040e1c141d7820307b601d47c085f90c0203221a2c421075e121c1658edc8677103c168428188823f820d2c3b507aa01d424081a5098e0cbc140824b1d52051c1f986ce866f0c8c27e8e5a865f13e481a429399aa1262142c4670a2d01a61c38f1b0a0210e472480691bc2165c2a183ed08c909e66c582790a66150469b8ca70f8a463c68042799b1614cc2a08ca709d509d61e08cb484d73c3c1c189a9082626142a389ec841f0ebc0f286b3067506ae1c286c50aca0f5403a90ff07563e047f083af0b9209ac0d54199826244a2010c4131e1e0e0c4d48507130a00820c4c65d0c91043628380350b8238743c340af9cf2406c35582dc810f17841d285871d51008629a854708260ec401a8dfd1e250066003807a801b11e404340098032008467f80af022600241de800d0bf60f6c1018093023a0434030809d15922ae42da8189156620fc3ec833f0c0226e20c4c5fb013a2b2455c85b500e2080c1ed8093028608c483a87bd0bfe05de04e8ac706f6457209cc061013a080c1ed80930bf62aec09c82310286029209cc5fb159211cc80487d91e722ae2086c20307b6024c2fd8f610bfe04b4079810d022e294c5d68bab16b616d413b8b4703ba29aa08bc06b0bfe080c1ed8093025a3d8487d811d0bf60ccc08b81dd052629ac2d8867314ad045e03583bd066609e409c81171e7216d438a839700f61d1c3d541179766045c5a5413996762d7408bc03d06f60ee403d410d95662b1403784e1050903ce10183db012604b47b085fb077a0294079860121ed03ce10183db012604b403585ff1ec243ec2fd83bd066604340798337030903ce10183db012604b47b090fb0bfe17ec30080f2821b2d445af8b5d0d360dec0ab40f3877a2dc45d980f31775029655d8ab31592064c55c400d801202bc00680011a55003600483bd066602bc089800d0646045c107817714c62c7c23c8189177202945d790c7027221e40ff8b611af23ce43148b04814b2c7c23c806b06460ef41998275169a2d8479c85b50e2a1f643dd810d1c6a066414a8b050d1e029213ac479077a0ccc01e807b0e2a3ce45b0418988f20ef424a8189169a180c21f8e7b0c0a0fd460f8c450689062601e83bd00f61c5c3df86050c062ef45da837b1ef905de0578113065e307c19990fb02ee2c645d69185072a200438a8b4716b6346471a868f2212) (ReplayFast.packedGroup 6 0x3fc42fd834102be2e9c5c481ab168a180c0f08ba3071615dc669415f81ae3fc42fd815f062a2db457a8c5d16cd057e5d7920b02bd0c567f883310c0a0c0c63382ef16c50c0e5c58aff09a22ec213cc2770bf63d5c134860b04f22b0c558877d1dc109e604c8ae11eae02648778ace84ef09dc13c8ac315762b1477082ef8d3218ba13cc2770bf609e416ecb6b174e2e8458b8cb108fa2d64156c06b053216ec0df427984ee09e45b685fb16e601ac1988b51055316ec1f4429d95c6319c56b427984ee17ec13c8baf15520faa13cd0fb07821814622903104e509de2fd827715862aec5658ab308f218148198acc84ef00fc13b8b6b162e262c86381f303aa2d6213bc5fb04ee307c30542778782026460f818d15a2040c56b42739642040c5b1426b87820c54589426198122b1a12ec1291cb9083e8c287d923a10356023807319ea01f41ce80d483ff0f4426d840a839b1a6490286ec83870edc7d8418985a2105c03290ff0e1643f407c825d055905de26789a482b70a641c641539d120f6454f87cf2335019e27c8481242617d4033832e82670edc6c289d50c8a13f4240807307ae09846d0843504e5049e4d286972095046e748922f185612248d086a2821b13f416e84ad1b0a0bfc158844707320bba06cc3d500ca43fc039804701b2043486a400d8b6a0032086c3d500ca011c054805d084a1f8c2c240d980ca0f54649842b01be12ac06c40c98d2a3df41c785cc811f07840e58f1b0a7e378200ec507192604cc03283d50e323a241db8073136e0e1c2b5856512be193c18f8f651f9219bc139846e802b0ebc1e34009801200545bd801d011e03241158b8281933b141db8f75167e03245be8cf715ee2d945a98fdf16221af4777800107aa2dda064cb5316ca33dc57b822f02e2369c0e183d9165216c47778b110532028c0a981da811f005456d801d00122dec04785fb170214341db8ec51c1633d45b28f7500722bdc35e8b3f16a62c440b8822f0532028c7c887650ece1cbc3a380bb104a0fd44ea8b7c811f005456d800916f600745c1850d076e3af467a8b811eea2bdc35e8b3f16222d4c0518e3d04421d9c34787471b0a20945be401d801200545bd8a3b02262af4047809d01322ca456d801d0e0a3d8420685d7023a2df458883291afa343c57b401d96ee00745f48b7f01322b6c04e8b29077a0ccc0358a3b170615745a985bb183e2df428382a9162211f44f28bd70f4e203c83e401d81322b6c04e8b29077a0ccc51d85ff170600743018b8116a616cc60f8b7d01922bdc2188b111ebe04b42c98487219e04ac00f8031192a07fc1cc82711b0e07740e640c98b6636ac588847d21c620048cb868f221240345b2401d93060274594809915b62cfc00e8b7d147616cc0648b11025a164c1548b53023607cc28487630daa2e12064c5b3013a2ca4199843105a22bda00eca3b09fa0cdc154801d16c9023e00a800916f6044c55e8d6f0bca1c2c19480ff0a0e343c811829d15ed00765a9812f16210056004801d021a37fc00a404196ba0b2458d4015801200740868113002a17ec0208061011e01d41ed85ff01920ccc1de809d1d5e284c5648ac7157201541bd80710b6a049c5588207046205dc27491310f7a400c5eb8ab30f4a2adc23883631a763e04214815a824f17ec020806101920274564808f157216d419985ff068a2acc103823102ee438c3de40c980820414030408f991a010606485fb0ab217fc19d804101322b3c5728ad70b6a09dc41c8ad50a321682020c5ff098a0cec2d583bd066617ec2ac8aaf158e2ac402d808f158a104c2838f53156611f40518ab90b6a3ce402088010605023e2408e208083010429289ac802b002400e810d04f2023c03080151a55023e00e8009021a09e4089812703122b2c5c88bb906662f6c60f8b4d175e180c5da833b06f62c145b08f53163e38d423e80a31afa3cdc38b898f023a01543df8299011e26945b9864b17790626004801d024e043413c90f902260624107836906760e145ed8c1f06c23d4c035826b06e216ec5ae860506f608565b1821513490dc6035833306e210c458d426b95e616ec302826a86c32d6c5d58aff168e16ec2ae881903e6164c58c8e35025e1c7438b8b6d102e1efc0f286b30c0a179c1b0894f0db62ec21c2c33b00d60ccc60f8b5f175a2ecc58185bb06e30dec2ae84b71c690da63018113183e2d7c5d6836916063d4c2dd833308622c721b4c1130675083e0c48ac915722f6c55b8c1f158a0da43018ac70aba284c3028acd1fd6203c3b184991576104c1074189957e2d545c78bdb1682062422b8b6684d70ccc5768b01160e11f41bd8c6a824f043413c8113183e049c5658b91175e2d842da8f5304d60cec582426b963e318c71a41278226043413c8c1f0b66049c19d826b07260dc47a98333067616cc1c285a10a32173c41c880115da27ac57f43938b66284c55c8ac5158e104c2838f53156627ac400830b06072a2455b426b957e2d545c68af904ee2d042d085191c21049e089810d04f2307c87c812706060dc47a9811304d60ccc33083858b662d1c585843115e109ae2d9840f145e09aa1b8c03d0b663334347870c8607044c08690f904f2049c2d98a13157209ac558837106060cdc56283690b6627ac40087eb19b10c0e1998abb06060da67a98ab28607)) (q (ReplayFast.packedGroup 6 0xe41fa868f04ca0dd41bb882116822d5415d8af884cb09fc1a38cf9232d06160048041012201a40898ab3030a2ae414c85b5183e0994137831304e717fc565426fa3ee11ec687868f045a0c1c8a582be84cb16d4130856f0a3a33a20c2c34106ea0df46888285158d010603480411d7a0edc70589d5062233dc7ba80391b0a0fd45818b4b16be1a3c051822f05320b02020c0690012044c0208b1d15922d7c01f81d503e6431c573879703f20df4139404189fa12041a085fb076a307c02081e1030a182c1378265066a168a137c60317d109961a08c09013215ec2578ad115ae0e2c684916c830b17ec1da8605065e131c1828d848083307c21d80410be62ada020c5fb183e10ec19882f10082182c05884c50132016c55982651571010627e848107a236842fd8c1f08760cc41788517030a0df427d8b0100aa01020c2c261037214a455c8acb03f22fb20afd249156d035e1bb85a281630a0c558406980120cc40af80d700d20ba45b883c301620c947328b3d0a5a3d0c5a840eb8f3238c2058c06916d6057c5b880d7001202c45878e651eae2cf44d38af50a5a0a5471887a10ed209bc5a840b181ae01a417483c316d611e4004806d0662057c5b88b510b6a1eec3b58f390f3220047328b3d199238f48438b6f16e615a45b3406981ae057c00480690162399471180eb174a2d14570852d16b214545d185ff174e0a9471e40eb9cca061434d82a705de0efc270847301d614b418640eb86622bc459d83fd01d50c3634d833108d62bcc2da8f3921450bbe5ad8aff168e0aee2968180854f388c732834119ea02a41ce8f6d1de20fe414a82ab14f609dc27082a705760df416e85ff24722d745e58b4885bb2d841048b4c857709fc2ff923913fe281c228845f08c50a9e23983310b66465c4008491061a2b5a13bcb5b168e08262968bca830b388c7328331175a2d2c573847316be170c5dc8e65169601145d685ff176611843008bba81630cc40588ba1162e2e941df847d00de2d6414c85b50f761dac73281db02e22d12075c07107e102c61a080b101d60df40c2869b21f60cc4732820916322c3458583bf0b6a3ce429690a2830b09041df818484131a6c13485ff01130d5404440eb9cca03ac0c3cb0d04c62c2a075c1871cca09fc1a080eb053e40b42ff81ff871648e42a9896a81d70f0c0c991c7167502c687d8bad163a0efc27080eb06fa2ecc73285ff016103ae0378a5914ba054430b8b031cca2d2c5af804505323e5c0df83fb07ee16fc2de80fb0e260cf439a86b9177603ac34c893880d3035c0348131134e422c00f807f1daa140426c406981ae057c004811300d22c5c5d281ff06fa0ddc60f8b8917462b84303856917522e9c5ac81f9097a47fc40041ff82be044c00480d700d22e945ac81cb84c603ce7328b4480d3307c079820906fa0ddc03481cb163e2c6c2b48b1283970ddc1be81cb07be36d20e5c089030a064c2b48b5480d30df434d83c1030a072c034826903be2c3456882211615072e1bb869b0662465c0ff8801230a2c4a034c37706fa0dd42d98269143e2bb458d8b130cb2392429685651616072c03442698b660cc423c918510021f648a942098d360d04732829f078646040e6cb3b03262c2a0c3c3c1030e0734586866915d907360c9861715e5061e1e08e6501f60cf4293818681e7307c1988ae7163a0f0c23c80f306fa07341398b0301463d2c5af40f3963a185c5818e510a0203ec6a540d782be00241988279031603cc13480d7053a2b245578ac50d3601b4270847304120df456385ff159616cc7de859110020d0c2e6420995920cc410440d7801209a40c583411fe209dc5648ac51a2218e406b8ab084ef04b43828009066200fc0488bad074e2ee2134c18b06823d5c1348277156229246888e810b061e8213bc0910f2e2924015418b89062aea079c00902be09e4089827701e6062c14ec09105e5062e33280a481e700240af811304f209dc0798ac5077e0292079c00902be044c13c82770122062c5dc902d01e60d420c5c00901222eb41df818a84f32b0c0488ba484ef307c280827706fa09ac35c83e3094e15e213bc797155e0f0c0524273977200ac2b48bb284d709ac0488607158d09ae3038bb2839b00ac0ff8bb282bf3af40af41b789c225ea0c3cb63164206dc5a7415f8012044c0af837d061e0024089815f06ee061c0e6826b13160024089815f06ee061c0e6826b0bf6182c0af837704d600fc1988099053909ae01f85fb06623fc45c4802f16aa319c5c841cd830e0024089815f04d20ddc52485a2830f0024089815f06fa17ec0c381cd15862aec5658ac5158e0d7c3ec8491157107362fd82dd02be073487d806b06ee0dd42fd833104d62dcc5b68b6716a20f0427090390b763ccc3f3426b807e0ddc2fd833104d62c7c5c88b61046b08d4744426ba1f601ac1ba83c104d63a243628fe107c607cc2ad84291c5618142dd8273054e2d6a0c3c0090226057c1be85fb0682307c13b8ac31596344415d8ac7011e061a13bc0090226057c60f81cd86fa06ae04c81b482bf17ec13c815f0ca206ac5618abb15962b14270847308ba2ac423984e101f60cf45668fe50d821f143de87ed0f6e46940e641ab9316063404c8ae305de16520afc27904ee3fc406b859b02be2b0c5628ab104b22afa0afc12d192a) (ReplayFast.packedGroup 6 0x26c56c8ad7159e1a6c19383fd18b103be2d98ad3164e018457785670d36010c32c81df0ade146459980ef1e3506160f68f17003606140c3c09b159e07dc0da418595a601845918b2515de38f43b2879d09f63a02076c0ed171d055e2468f4f1f2a3bc401985ef1cca0a542b38ad915ae2b5434d8208827317ec065902d0e0a01845aa8b8f028601c42da90f31d162e2a06cc4730922391a053c3bf1f1d029603290d11cca0362044c4912275008e00e8187001a00740048331191a008c816820307b604e4049814321e5008e6468085066234ac000802315762ae455a81d1157e019486882311d0a1a6430289b880470cc401f809d00c22c940328c670f11003600e8009068202940068b6b162e2d6414c80211d7a2e940118ba7205a1c145c48d7f06ee098c5a281df0bfe0e2c4ce4023974a00045c48e8903e647fc40091fd097a008c5d1400d814a0074004815709e23af404481270066029c006408989e20cc40658089205a01840d38b19161a2c7431b8b12811313c40c28089031a01c40cc8b1906022c720abc0a5003a00241988ebd02ae049c0198189014e13bc006cad9001a2b5a0abc0cb031640b416a81a7163a2c4c34d837702ad069e382811d205a11e40d3800d05322e3c015810b077a3f520d3d02d16be2d541c083bd06ee338c3e183e483170cc40c284ef031a066458f8b1d00021a6c589818b02ad0666277808500de11e40068299177203b41e085bb171e0e5c6498747101906365b082e116bd06265698b2716122c9459a83c322bd061659a8b3716122c941e08192814b007400480a5191a061c1988185046240b41df8138830b34ac0008184814b0074646801d001206242fd80a515862e940c68238814b002400e8189033217ec04e902d014a0ef455f41998bf62ad459a8061031b04f40c5c06509f506266958001030a061e597809d158506161e08331030a027455d8ab315722afc0378479053216ec6498397023a1d1c0854185956a2cdc5938b0901fa2c92093cb0901362b42034c3751f6e2e4202ccfb71919010609e87c8803b00240348041003a1af463080590316043c093837d053a2abc5648ab9158e17fc2da8acb03f2181c56684bd223e383a093c059021e062c630879715922ae42da8185024e2b320c2c05918c21e5c0c58ac91572098c55b8ab90b6a31841bc859b0ade181c1304059876a361c02c837d026706ac1874059876a361c243878f0bf601640f08133158a2abc5658ab9159a16ec0fc866a826702645718aeb09ce141c4a4410f958a02445d64059890e1e3c02b8d1b02be0114230857880af180c130401d808201a4004810f19ee00745878b6d05ea0ba457a8b5108fa0efc12e401d80d2043c705801b19ee399475e80410012044c00e805706ea0df41bb8059026606145858b0d15da2c6c2968293030106161df833108fa06140c3900d16ba326c5aa418588fa01bc1df83310fae14b456a8b3b053206120c3d00d16c104ce004837d1c16006c67b8e651d7a0c440158bb31e3a04ca02cc341175a0bbc12086970c0e2ec202bc113001201a4020810f003a382c01c8cf71cca3af40a8816700ae061c58e4057877e00241a0833108fa015c14f812900b2403459d405999be098c3cc852115e5015e004833116be2d2c5818ae7053205c417280a3045e389c02c805719ba1d243a285290eaa1cbc0c18d29016d059e5d68225168d0076705801b19ee399475e8eaf02ce0df41bb81890332063450f8b1b003a2c4a0c6ce0b00363abc67b8e651d7a01bc099847d031906665318bb5003a2e420c6ce65066216cc7de8801097a3c048918b4f0c0e48e20c4c34114a6090400e802e82cf059c58e8b0b23062c7a0b3c06f026609fc8c183c10b662cec5a3829908fa06fa099cbad16be2d2c5818fdf1771043e0208009021e062c1a081330c0615f2099c5fb16e62db4587833116a216ec8f087bd0c0a26945ba410f808201a4004811302662acc55c8ac500de0a641df847d02ce2abc0948185159617ec56485b50de21d2c3b5900b021d061623e83bf00de16ec0fc86f10e4e1d2c26e4167958a2acc1a0833102ce0dd41be8d11158e40b43628e890c062b2c2ad81f323da2b220b3cab3158a11f41df833102ce40345644167958a11f41df806f066217ec56585bb17ae139c7704133812204cc0c282f302660df40b3418586fa024401f8167163a2d7c11a802a82cf17ec3018bb503122c6a099c03f02661e5c2fd865100f61c5c3df860501320f9457184e715d504ce048803f00d604cc0b38185163a2eb45af83bf08fa075414c82ad037e01ec5dc81d3055e1c520c2c03f031a061458c807b0e2e18143df89a5164106362fd803f175e01ec38b87bf0c0a26945de41858c0607841da8341030a141c302818d16b60854579418d878200fc1a081d505320ab40f984711d1212bc1c581a683130f045d58b5d08fa0ab20c2c60303c206241c5894482cf2d2c5a38b0b167617ec1df847d055a2d32099c091037204cc58e8b5f1766309c2ff8bb8826717ec3018b5d176a309c58d404180d213f409980410262066476a84d909ae3da48538447058e059a099c0690226061475e82f5076e04cc1748f751b0a2dcc59e8b510d1e08820c2c113183e0632020c0690012044c02085cb030a0edc70589d5026633dc7ba8d850036)))) (q (q (q (ReplayFast.packedGroup 6 0xdd41918a490a0220846868055016200dc13c826b0af20a745648ac715661a542b482690c1500de198808f15862abc5638ab307fa47440368036811f0cc4035809915c22b9456883fd23a200de047847901461f643ee815f02fe11b2013c375064601d47bb8ff100ca3a24649870b004e3f8436281fb023a03fc21480db017e073c337856523d205ec0298036817f09045d18b010fde2c6a02bc32300ae02fc68785070b36408c0b4921d01fe1c2c2d587971592057408781670c0215e44d287bf0f3617fc7e9826082cf015c05f850720460c8c0b4921d01fe1c2c2d5815d021e1e5c55783c300da2b2468780b10c16059c5598ca11d9209c455c81f91ea20a340e28d990362060c36985790c121b04273838713f1060e786864b08b20dba0b3c5b3066211f487085610f32139c7e1921b0af1057607f832f087204ec90f827108b2327c7868d1523cd04e60878797156611f40a040bf80ae0cc413c8139021e0efc2708473017e1e5c5648aaf00da18b20a0c79715920cc4557806d077e18b205fc3231fe2009c05f413986463ddc52485010f2e343407c40bf80c6024407c405783ca015c1da86b3220e141c8f39023095e116405f83a321920dac2a440578bf604e47f8860b149218142bc8057188a439c3df879b22e2057c0d780b10efa267a09cc3230282057409c85fb0c1603ec3028057188a439c3df879b22e20e6c0af415d8bf60c8c744802703e6181403f8c45028605240abcba102ee2ea20a4d0fb08b9050e57f8177160d05061918f770a02343409cc0f90132041e5708ad10f722b3a07ccac315661ee455840f7a0ba430a079cb1f23ba2c12068cb1d174a09d45d68237023a04a46498ae68157161c1c381c706de0db410d856b184642f2052c3bf15c501fe58f8ba70f722c12031cb1d174a1ee4581405d81f208f47cc84410189009e38583231a1a0b9c140834c80470d045d18ae504822c6c0db8b00803b009c00d8f92801b00241a08113003a003406880a500c2026c03f848700ba0edc67b8e0b1eea020c00f81e7022a3d9c0e182fd055613d43078a7b0996093c031822b15ba09ec011406381da0f740c2834f020d017603f8061013a03441a08c8d157e344450980011a5617ec1018eaf07b6081456480931bf2050455c82630b6a2adc0e4805d0b3615bc2ff8ac680bb006c01383db222e0f9c031805d1daa18643448ecd19f901fe030809b01a20d0405583b719ee3dd403f812715ba2b5c56a8acf04f61d4c01185fb0bdd01fe1a080d101560edc0798eaf003601fa079c34101a202ac1db8f7519ee01840c2810701e603dc5c88bb906ee050a083cb4d00022d0207bc34101a202ac67b818500c208bc0798b9116c20ddc0b88cdd0a52180c5da40f380022c4c3a98b548157018404e8c8d15662afc68883bd000234ac2fd820307b62b24049811d157226c43df8601137213cc1f240a5803a0344006800901560292068cb27013a026c1748aba8157121c05583b719ee382c0798f750106007c0f381151ece00cc17e82ab09ea185430c83d302ba04e404d8ad5159e03dc57540ab890e01dc646808507aa01948168e8921a234ac0f98231015602740e883b50496180c56381b306fa16140bb8255137102ae646806521a208c474481f3205a34ac55a803f00f61c7438b88170f7e02ac59a813d0c7e476a055c6030c0a2ccc4dc837d13490296006801d0012044c083848f0226002400e800d020e0edc7ba8cf7068202ac04d80d10bf640b4011812706ea052405240d18136041c1db8f7519ee01cc19880d1169a2c2c56a8b3b15e20f042dd80651d1244c40fd8257168d034604d810719ee034409385ef15ae1d4c56740d1820e0edc7ba8cf7043203442048143a30609fa068cb1d16be2c0c3a98bb8815700241988b09164a2c8c577829902e20b24051822f01561d1410f40ab808a1cbc3a8879d016e060c05580d1034634a2083c2a1191a40b469583c11d1207cc87f83310286027455982df15720a642dd8107034a08c20a1cab51612114c5924139966e2b4c5928b2315de2cd471e9083014d03de296840281e70f5477740a78a5a12a2052cad715ce2b8c5f58ad480470a7c573400d803a0024089800d0046029c5b5802116b202945d382cf205a2e241bb81ca814b2d641e080010b762e240528e8915fa07cc02180f7174a15bc5d189b70ab6206407940f7808607b45a28e4d0eca1e7405580d98c062e8a053c023001a00740048113014e03642fd80331cca17fc077809b15ae2b5428a8ae481df2c9459185151665036605385fb0662032c8168eaf0e0a04e41028061004e006c0a183bd06ee03648e38e650662059c8788b3a81b3050c1a08a5f03522eb46fc805d1cca0fd45a580451e51029e19880ef09e2029c2f780d501ee00cc06c809b15b22b8c56b8071060103de27881ed030e2cc45778b2308e6155416140a789e2032c0ab85cb0d36062405383c1000203dc1fe8fb320f60dd43f087d91a6e1edc1938b5518ea2d6a053c33124162d845d780710b6a029a07bc0f715e62bfc24887d88313032c0ab869b066233d4732839d1db63bc443f829504ee0c0416e415789e2055c06c8ebd17722c0c5d6808916bd0616582800115f1036659b8b31164a03645774157810a011c0528f1701d903be0ab87f50bde061401980ef09de) (ReplayFast.packedGroup 6 0x44c013837500b100de59b8b09230a2cd2013c0270ac600be0208ab501360742013c0270bf610e41e88341191a01d487f80651f6e41e40178373035a3a247908e171f16054c30f80530a9d00be0f285fb08720f4487f806520f2038c1b98e891c2e3e2c18e823d0c32415c16b4027a3163232011c00d00120cc40898023003a078c75e8ec5203a19dc8378083004e43cc01b8377005600bc5c48af9168211cc1fe8f3b0f323ce45aa403783c63af4762901d0cee41bc041802721e600e401b806300de01fc04685ff08e60cc491c83490f32096479c8af2811b2d1c6708b5a80c7407401c906f0cee3b1475e85ff020100de879901d007241bc33b8ec51d7a078c01b8e2300c601bc03f808d011e2c1412c8bae811f0cc41f286630f7a16b45a3408d988a181c058407f968233845aa406386622b9c5d28bad16062ee45af806d08e63a847404037a1e641bc33b8ec51d7a078c1918063017e01fc01b806e80ff0cc41f286630f7a18f45a3403789c213b457f82b51631009e00f83230a0204d4753816d02d2368c07f811d004e0ddc0158b8915f22c4c5148b40804f03dc191834100c601bc013807f03fa180410d85ff006e17dc1c5923909da27ca013c0bf00c60cc40138663248e1582037cb4519c22d62013c063068213b401b860703fd0076011800d06460024089801d0a0e009c05283771a1e05b490e80ff011a043c03785ab0ab212ec0478acb0c0207f42bc84e70cc604e41468ca11b7d023e557805b0646141c0b4811d06ee2ae411981f90c0e19b4273857880df0c8c0b680e502d20cc4096808f14262b245598e750bae01bc23e864b159615842738acc811f024452f8b03163a39d48e08a2c811b00741918027014a343c2cd8377066e156425d808d0bfe46fc130408d803a009c052833709762abc02d8507064605a409d816d0b563d942ac8c77023a48741bb83bd0c16023430381c7011e086c0f981b101162ae408687231ea21a3c41d828d22fa146408d408f83ba460c146408d897608ca013c50706460d042fd81e51d260ed435990b70c0a1f3433a859b220e12bc05783f5045a4324301851917d20e2c40e834903221e7c5838b210e62414200ec323003a009c2ac8279014a02441bb808d021e13842398140811b14040464027803a009c04c80ab011d02662fd860b21f22b0c55f8aaf158a138406e8132811f009c00e85fb0c160cc4035809915c22b8c18c83e8804f007406b85010646009c046cd0d18ee03e2013c501003a0c8c04c8d0d18ee041a00ec3230662307c0468279014a043c239837709c2009c5098ac908222acc07c806f0ac22b2c757801d0bad009e2708473183e43cc1918091004e023c5dc80fb02c60cf408e8bbb213e3f92046c08d0157180c890408d983e17ec3028c4521e60c8c0558ac3158a2b2c0468acd21f63f9436080f90f7a03ec3db91a502c502ae2fd8605183e02ac06c80d10822298c5278a1b09a2299a068c5fb03ca0c8c0578c45068201fc01b8603071603445d086c112dd034687983e501a21ef206ccb8917222be43be8b9281a30524181849115e502fe5c48b130f722be2055c1e50bf6307c879832306820cc407d8d0d015e3ebc0b1833d09be047405580bf01a22e9c5de8603071625844b786dd0c5d034601f806b03ca0cc41f287bf0f7a1e6c3db8c9101a22d1417c80d881a343ec1f485bb09861b045b140bf80d617ec60f8ba1175e43ec5eb85bb16b502ae2fd8b8b17262e4430186c1071625ba052cabf01222e3a047c091160631745c74027822e0d42011c00d06460024089802703c63af4762901d0cee41bc00f801b01060e641ce80a506ea0df41f083e306da10f40118ff1211a04540558bb317462c045ae92390b6a3912011d01d0036078c0418399014a0dd41b7855b06da10a41be8323073a023c83786771d8a3af405f80db004502fe1be8341205a3a2464980d103e6047405f80f701e62d145ac8819059903ce19890fb23be03ca07bc06f00e22c32052c32303c640740418399073a023c01c801b003e41bc33b8ec51d7a02947f8908d022a04ac02b80ab016203dc080c33116062e945a58b5f175a2ecc74084610f322eec77e8601177102c61988c45016248e430083490f421e643ce8d370f8204045d18b4506162d62080c4e115c62ebc03684968157113c05540b182022e92052c32303c640740418399073a023c01c801b20de19dc7628ebd00c6029402b80b101b603de91c90b081b7161c191838706da0dbc2b580f705f6167c10d40b18646137c622816d02d24874126814f0436181c68140a5a05a3a24385807f03e60cac0ab81430efa00da047c01b0872140409a921306e6134c0b6813b01fe157c4af821a80af0f0c052403797522c843dc8b06804f0c8c198805706ea0df41f083e3004e141c8118169243a03fc38585ab191614c40ae810f053a2b243038579006e32847b28ec90ad63ae41b784471c3900de5578ab308fa023a013c05707c60f841be83410662009c01b8c8b026609e4087829d15922abc03680db01620ff42ff860b0b6604442c840db8682015c1be83e107c6009c01b8133053a2abc5648279021e11cc6458323066203ec0b1833d023a15e406d85ff035e182c55c80110519036e5578ab3011f09cc03685b31d3611fa01bc34100ae0df41f083e3004e)) (q (ReplayFast.packedGroup 6 0x1c8c3d387a282a71ecc79d414f8b1238f20a6c42f01f1052608d809101e9048e1db824f0c8e193484940af824602ba0a3c525003a03420a1c519003900260048de282830024872413b8012300209cc009195504d60048a4a826700245b4412d801229e2095c00914f9049e00484f6823700245cd41178012312a088c00918bd043e0048ca4821b0024656410780123102082c00918390406004837e81ff002465140f9801230f207bc009172d03d60048b7881e7002454c40f180123212077c00918fd03b60048c8081c7002464440dd801230ea06dc009182903660048c1081af002460d40d180122bea064c0091841031e0048c0c818700245ce40bf801230a205ac009184902c60048c30815f002461740a580122c5204fc009173102760048c3e813700245ab409980123152049c00918b5023e0048c36811b00245c3408180122e5203fc009173d01f60048b2c80df002462140698012311a031c009189901860048b4280b3002461a40578012303a029c009013d01360048bde8083002456f403980122b02019c17904d900be294801c805300ec0ea402787fa19f2011c3fd02a9008620a919e803b38f484184a8801b1cf42cc901880130034004401b80a61632006c01b0046122c006801d1d8a009a00ec01b010a008c010802906fa008c00d85c70bfe0072014c0230052006c1e1800d013619dc5778e810f3a1f04017804107c900be00d809b00460034014867715de3a043ce87c10f4234dc030801d005e00e4599852301922ce4363822700660e747ba40398036026c01180610ad20072019c023005e006c04d80ee803b008c00d8085003a17ba017c01b010a00bc0118032803700340148ec50072006c0148023001a00bc198804d15ce2b4c570805715c611cc33b8acf05d644aa026c1e320563aba01cc01b0052008c006801d005e0cc45d78b3717720efc33b8ec516c22c145d380710b6a44b200dc00d0052078c089802f0072013400d8ae715ba0ddc02c401b87ae3b1433b81e3005e0d043fa82031d5e1c142ff82050036051c1d6808105620e7c7e586011dee0c7410d8289051e0a4416c82530d6a18442ba80f50bf1013601c800d0052078c017902d15ce013402cce6500c500e600680291d8a19dc011801d15d200e45828ba70fea0d6c16a81bb163d01361be856915c900e65c88ae900d201943fa8f3f0cee3b1458f811d160a374c5d340298226008c006801d005e0d04198802700c234ac01490f3191a08c404e820507b6080c2748ac914262afc6888093157201c42da866317ae2adc23e81dd15660b146fc4029804600740138d2b00c2044c006802f07ae323404e8eaf040a3c841018ac91426006c0148093028e3bdc55c85ff158e145455b81dd01e100de2838d0f082e03ec168804d1ad2030c0b28cf300620bdc2d2401d803a003401181e3006e01f4041801f00360e641ce8119022a0a8c01c805906ea0df41bb806f029a037c1b6850e80df01bc04d882100c101be5728f1b15b9016601c8059003a003473281e30046018c04d82171649018e56b8ce115a900e602c85b3006e007400681e300fa007c041839d022a04741cc801b1cca3b1433b80230782178c19880010fea33bc02081f30072018c0308b89030a2e2c5aa84731e6244aa031c37507823f8436284290ab6476c40788130ec61fa403190a116b245945a2406396b645945a34039804600740068ec5006e1fd4020800100b2078c03e801f01060e7408a811d1cca0f041f2806f011a01fc3e28039102e18ea02cc01d001a00dc7628677004600bc1988b3500662c0c5d28b5f0fea2eb477e913a806f00740068ec50cee008c1e085e3005e0cc402c8085013600cc0108127006e2bbc2d98479090a1f641f191ce80b300740068ec50cee008c1e085e3066201642d9808f0002018c020809900c22c4c0c29131171502661e08c9307aa019421580df016a3f8440b83752171018e047806300b1023e02c801d001a3b1433b8023066200840938ad3159e13bc1074063803a003476286770046178c198800100c60dd41f18fb717122c4c107818480c7008c00085b3003a003476286770782178c04c85b3003a0034762867702260f04047843900c602d48448cde81332e2458984850309023e7448c9321fe054c0fd8ef680c72d14585848515e1016600e800d1d8a19dc01185e3005e2cd457380ed16062e9458e84ef0bb501062ab84f11741007600e802700b100be2fd8041005e008c6954041805e010400e805980c232340638104808300bc01340398a36207a017c1ef0019009e011800d0012044c013802f00720104646803f007243fc1ea8065013a08c48168e890e322c9459a83bf166e07cc0fd85b5027a15bc1ba8b331fc21b142c78565086e156c18e866f0d4620643038b23167241640ee8622807332342fd803915962b14744860503e626e40bb86030b4d00e664685fb013a08c46958e8903e6181459c81770c06446a017c0270046002401c802f00833234042902d03a100be0118c8d0012008c013803906620274118902d164a2cbc59a83bf09c211cc01784b306ea24fa01cc03915863234562847309e217ec5e68acb06622ae403885bb09223ccc3de87e70cfe40e201cc03906fa0274161403980d617ec1988d2b013a08c459282a9165d009e011800d0012) (ReplayFast.packedGroup 6 0x17c01b8025090213e4680818680bf002c69f4025810200dc0058079010a0344012802f9eae3232012c00b01a2044c048811b006e01b40528479012e01f40a48025011a1fcc400802f013e017c3ab80c181820182017c229128200bc03f40c1874204ca056c473213900de04883cf0bc6002c04280f701a2025c390803701f6020423980ad05660c8c8118f9f02c6137c4cd807f023a1b0426187e70e8603046cb81af01ea026c03083310b5d0306052810b12ce24ec13e82e30e7102b6042800b01a21c8401b808101220f3c09980ad014a040c04d40ad810203dc6cb80f5066200fc633809a8063148c32c400b8b72002c07a80310bf6030c0568c7106a60dd41c1809f011a38b45e487a6815b02b4018401d803a026a056c0610bf6030406140318016024408d80f5006202047a980a5075e104c2d98e351d6e1c7407b8d371e0d00c604880f10016046c07a80310712426430383f50cae01fa018c00b012200ec2f1811b01ea02b41c1835b202604cc1918151006221ac43281010c121ebc36b8250806300ec048811b015a00c41e78671013502b601d80910236002c04f9013026603d424a8135016602342ae80cf014a02b40c240cf86660f3c036847904ce477c3a587d081230084061402f8a3248f2005c091023600bc04280cf1812002c74087990f4a38b41e7833100da023401887790b76026a067c60306822fa40178031013e002c1e7833100da026c0fc85bb1c561de42bf80ea806311e423980a5149203da017c6030226002c0598135013e020428383b5013603f43e680cf089204cc00f8031025200bc913412983c215240ae40fd8016026c2dd81f9066202cc01480a5026625c485b80f681e30184060c14f0135002e1a0800b018502c609c81110162045c23c829903421262001c11b0006030a000c0c300020232014c0d1014a00a404d40a182f601ea01ac039014a03f404d40339e9e03da016c03302b900862fd811b001602840608035127a03c40998021005a0294040808d08f20ccc1e4818a806b00d40bb80f10266066438e8769005a1c54668808102b6026a078c00b018202840168177004204a40bf893d0102029423c8061011a026c01e80f082ff0284060800b010a05dc094821d004a00b40408021014a0184068808d1412026a094c0c100160e8401a80a1005a05dc089808101a2009423c803b011a03c404d40a1814204cc010802d0bf605fa050c0f7006a04a400580c1032e366c05080fb005a02047da8cd10fb23e7c637807e806b0084052402d8182002c1d784132136002c20980c10a0e0ebc01a8197009e03ec70084ad08f647d401684690df620720ccce351a7d065e0108177014a034475b80f6806b002c20983891ffe14cc2a080c10a0e00d40898ca71c4106160c2809a804305dc2fd87fd0c0205dc82d800b02ee03047a98d970102008406841858102023407b80d108e600ec0784177801603fe67f803881e30ccc1e486708043008403f40ef811a01b40bb913e8183002c67f844a809b0d0c793400b8bf6002c0a485b90017002c02680c10a0203ec0c28d4b1ca1038e2808338809b17ec00580c101f6065c078804d01da39940238cf500de382c80e833d073a0264077813301c603fc2da817108e6060427184631de20fd414a849d14da076a0cbc5fb001603040c280471c164074099819702ff03dc04080a5023605fc04d41978bf6011c705901d01f604cc732846307ea06260408199023506162fd8165018303d42fd80c082b7056c0c940c180720614060811b0bfe002c6b0833100fa020404f80a50a46180403f833f0fc21f6469b923b071e062209fc69b05322f2a060c185007217fc08d800b1b5204fc24683f90152011c6b08113032e04d4040808d0872327c765827108c603047c983f5047e04cc0ccc67d00c1065e1ad809f2242026c32f818d9cca01820c4c4791e72026a0c2c5fb030a00e4198800b023603dc04083cd031202940c681918cee04ca0c6c4730317403404d4189810a03520c2c00b19ee00e2005c5fb00150536295851f029905e62b486950bfa25f20a6c4a50946049c23b84750c1905160138068801703d408d81870072002c04d8e650bfe018404f8be90cbd01ce300807e80cf17fc89040218b6a0912005c0f50236002c03c808501223232005c145007203442ff811b01ea018429683310aa6002c0408e310f4234dc66c809a80170edc03983d3013616d400586bd1d8a0294099818505322572005c3b700e6021403e800b014a019c07b83cd2261002e1db8073022604d400584871b9e1054010913300fe1ac40bc40af815e05320a2c145030f05242dc4145830e046c07a80d1013616d40c480f70ad210e404f85231c621e8469b923b00fe0eec0a2811d1c9e02920c4c3fd066215443cc87d91c621874291807f0c0e027a0c3c081224e00e20c2d1b1033e092a07fc6970d3603fa0c1d23917cd06060768099017e05fe1e68192815b04c408980ac82f7339466d40d38766278478481e300b204cc292869b030233d40634077890e01dc125842301a505e6201813282ef16d404d40af823e02ba0b3c11d002105960a4803881c343fc3154011879e0042010c505004100b601680e082bf0ff42d4415d832e39fc0cd4157a21e0342056c48d015a3a9a0a9c331079e01b42d9815282ab))) (q (q (ReplayFast.packedGroup 6 0x1f42fd811b0c0201fc34a8809067d001e0038081003a33dc005401d800e0204012803700160edc068802101863dd4030852d1d8a007409940258016007e75e811a8027141c2e040118c3e184429b81ea801f16cc707400780163af4003805f021e11cc008800f066202442e1811080233af400387fe801f39940038ebd022d001e048806d0b66003c73280110682007c0998677000e004c034805720d60ff43cc87d91c62187455381828027001c00f81330cee0044048802508e6035c1fe801301250096008801f026619dc007809104ce054c3b583fd1c7a0362003c025000d007e00380250022399404885b3079e01b4013801f0d36035c02b8473012d007e34d80111cca003c04885b3000e0f3c03680fb067a007c239906b012e20045fb8062803f024c73180688023399400780070122004420c806f013200942e1847301d90046732800f000e0244008813303c633fc80e808300de036c00f839d004a03b4239826700561d2c22a80be802339940078007012233fc0378099004a170c23980b0801f39941988091000e33fc0128391010a01bc00781e3203a020c00f839d005602fc09d8011013100ae08a81670131003e048800719fe0cc40378025072204cc0078cf5073a02640c081671b3d003e67f833100de04cc34d80db045e2204408885e800f00c40038cff01b9001e048800f0062017c2d9802b000e2c240518479079e01b4198804307fa099c3bc81530e661e6402c80bb1c62077c11685190a46065404e40318056003c048803108f2028c08f81090e96017c1338331008900c600380a4801f0254068807d0062001c0578095028202442dd81f9079e1d243a387690e4a022c00781d68063023c07b800709ca33fc05a897b0131001e054813300f2001c015809b015603d407b84e51cfa046c0778383009500ae04a80d0800f0254068805f005602a409980910136001c01885cb092a03d41fe818880630dd404881f900be1a6c05980f500623dd47d9838709be055404640b390760c9a015c09101660e2401540b3813e017c04a83b3015204cc048809b1eea051c03040b181da051406b40318b66027c01880f4804f009c02d806880f301e406e8095018e02a409980911cfa041c04780b101a60272058c3890bbe33040a1805880f302a40998095018e02441e7806d00f203e402d8107016226fc4a540b18fb21244047405b88e60cc42d9805a80f3025406380a9026604b4095808f00be1a6c25a83fd0122001c03c83751d0102a604a80910d2202a406380dd011e0ff405880f900be004c10940b181220cc404a80c71dfa1e647188e6503de070402c40a9812a02a4058809b01a202ae048833107fa03dc77e8a448153025405880a900be0244055809a81631a4407a40a987fa034204ac0950321025e1988f41241d02567ca811b008e33d41ce8cff1cca0244042869b012e201c3c280b101520354015811904020252058c0911cca33fc34d8097100233ac1e7809b1c7a073204bc5b300c2483c07a405b9e223e92022ccff01e900ae04d8007812e00ac003872303f20f3c02f804500b6022c0ac80b101ea012c348813281630ff4055c0130319025e1e781f9000e1c8c0688da9023a016c045402b805601f203cc5b30f421e7c69b8ce317ee05342e940139e761d8471e400783f2017c2d9802b0ec6004c003807c80271234778829503b1001e068804500be20ec0fc876322ca01e439685b3079e025c099869b0ba63cbc0ec82230a32001c009801702de05cc0ba829b052e12cc23a8061016208b405540b1817602dc1fe83ff01ce03a4079819c815701240ef819a812f011402f81f90ec645942d9848d03b20a5408c801f03d2018203cc9971981017e08d8ebd0089016e02a805b10420232022c44b00570094005c00b007100962808021004a0294048850108f2017c01581331d7a0c8c837867702d2041402b811d00220362015c05f08f2140404883cf006e0cc40158d0d008a04140c980d8808b07b402b85c301b100ae159805f004214040128091079e00dc089849500da0ca4196802b07ea011407d8e651ca23e546f280c505a604740c7849b016214b40e6404580be0342015c32d08f20cc403c8097008a25f434c84a30fb21de415e85b300563e5406c409786360ca404b8375008b0d1c022818c80f31e643cf877919c616cc251869901923e54086405f88f202441e780370226140403683fd008600bc099861706ea017c194831b065a01e404bc3d106d6487a03cc3fd066244844be869909461f643bc85b30c0600aa02fc0370a020ff4021802f0266185c05180b308f202441988151096a017c0b580e501721cac397873319a21f741338e291f4647442518125056e0ae434c81270fe21f4c03c80ab005501e625a835b0872484c219839d13ae3dd481b405f806e14041fe8043005e04cc30b80a308f202441e783410662054425a806d023a47747d18e4f0e8a1d1c668874b0e5e0e5c3ec8267017616dc2518633045e1a6409387f10f1614bc2bd85710c0a046a017c0a3064605a40b6811d01ca07d2012c131005e269c01282ff09b100de07a800b01fd00be1968c76804b3eac753400b804a00dc005805f0102120427c841720fd002e0058d3f013600bc0528091079e00dc08180970266038c03e402f806e01e4042802e804b) (ReplayFast.packedGroup 6 0x3b1401c800b01ea04f40018417003203dc000811b001a04cc0028015014a432c88b809b00c20a542da81710a5a390c7c8401986ea3edc03340158002046c011800d026600147628003007200fc03d87150e3a34dc09e8375013616d44f58ce9011a405c04f400b804600040068133000a3b1400183db007201d409a81130826002c6c5804f0596005428c80a500c200f4103807b01ee1c7438a81210eaa33444ab8ee48017003409980051d8a00e4000811b01a238d438a8cd10e3a34dc0028413075e081c0a0909323d6026a000c00b004617ec0a8800100ca0f54006813303ca00141da86b300ea04d40898407082a09b404385110885002e0058005076a003409980230bf6054400083d503ca030c03a86d70a2603dc2f88950801b006407a8005004600340309127007200fc010811b0006026c2da922300e500860a8801901ea00340308023000a17ec1da80011eea026c1ea8065007200fc03d871d0e2a205c3b48cd10042029401185fb0186026c2dd8e89231607cc07b8e0f0015006609a8113000a00340308d3b00a20ebc011802508260d6429c8ca70bf6046c1598f750072026c2da802701a23dbc76b80a5001203dc00c90d8804f00141768e3500fe1c742828d3706c90096006806100a2001469d83af004601d409a8113056605447ba800100060f5473d835d1d86152c0f0802c801b054400280250226008c09a8027007200342fd83b5018600041ea8ed100ee03d40528c27013500360028025004e00e401e811b00f61c743b487551a6e00ac04f8525001900ae01e807b0e3a1da43aa8d370d2603d4296800d801a026a013c00519ee0096002802501a2008c1598151004e00ac1158eef07aa0002015c023013608bc15980a5001200ac3828eaf1afe015446582c88057029404d87530185009e011809b076e03440be82b30246204412389c1014a097c12d909501ee052c7ef870501850096068822f004600140be80251286009c4aa830900fe14140b08958804f05f4159815104163a2400085fb03e10096159904d1022091c12782871382096c30784ad09f2141403f82490612162a003c00700a5008e00380408043075477689c6802f34dc2968cd8801b16d40b88136800b001c006811b0082001407a80810136005c06883fd0042009471887a10f321e7c3b48cd119c6009c03e802322563c9c05280f700fe462c3008000804f001c02183fd0082388c052815b23a204cc26f802e804b001c020800501ea0034040809b002e034401080710236044c291852d013e018402485ff0186009460f901d01ee04cc1e5805a804b001c061804100fa0004044907901ed008600380f507fa046c020803902ca01f405e8003003b148c2ff809e802f001c006811b013616d40388041000a03d4040801d002e00e40b2813d007e01f41ba8003202e01ec046871d0e2a1c6c83a8d3719c603dc300817900fe01342e94017801a046c00280f50102005c296818c802f001c08d80410cee04cc34d85b5002e174c03e8801100e33446758ce302b6402401980a4803b046c07a809b003a0184010813d1cca00e2010c01d00c2046c07a809f0a46005c03e8be91cca008200ec11b01ea027c291801700fa00740998677007204f45f48021800e01048168002803b001c07a85b50082098c1ba8be91f6e365407b4017800e046c0208165008e399480e8e2300c204cc09f80a4801b001c0208113002e03dc60f80070082005c07b8081000a03d403e800d0bf600047db83751d021e643cf8cd10e62338c0af918b014900360038041002e03dc1ec85fb0186020400280f501a2000421c80651f6e41e47a7837306ea027c0d68ebd007200d409981e5001a06e40304017800a020404d800b000e01c407a83310bf6030c1e584730b761ec440783970fd201040568603023a3fac04f8c930aba0232005c60500fd0016003801d014a005c08d800501a2020400580f708e6010473e80390042324c08e88368043005c08d85fb001603dc06180810136180c04f8473011a27942ae8605101e3fac03f401d802e046c00280d1001603dc0408e7d007200ec04d8e7d007217ec061801d011a0ccc633401d800e17ec06185bb079601047448c9307060d9c7f881f3023a31c4214807d00c231a40b892290fcd005e0038081000a034400580f708e6010467f803900d600ec00b81331c6a028438e871509ca1da4668807d013616d40ad9075014a3fc40464017800a0204005800701a233fc01c803b00d603dc0208113013616d403d871d0e2a1c6c3b4907519c60234637806507aa3a24649838306ce01fc38c81f30d8a037c8b28f2f03b2257c0308017052a0c8411d8efd0186038416d40058016020404d800701ee106401c84730082044c0028d97014a0074046902d06ce1c2c061805d0796040c099401d803a046c6cb80a506660f14338900d007a030200ec5fb0fee3b44061806105160232002c0070082001408d85fb1da20002002c00700fa03dc20c80390836013c23980410b9616d4001801d02660014046838306ae146418b8072800b16d4035813506660f143388397000a00f43a38ee700c2090c052401d800e01ac020913f205a0232005c0070082044c0059077183e000200cc7490e8e1da438d80191f21002e003804107b2080c8aa809b000e020405280411ec2)) (q (ReplayFast.packedGroup 4 0x2c08e850702d1002e23e8e590015003601180090006005c3008039000203dc061807d0b6605241968f53014a0034744808d0666343c21880d0801b005c01c8003000201f40a48f530a121804061811303e6026c0068613026500360528135002e00e409780290f1a0182005cd0f01a1002600680148007005404d85fb018616ec00680f707960014001806100162f6c00b8039026601ac00680f7000a008c07a8c6106620294004847d14b5002e00283b5026a044c00180610022004a001c60300160014000813300fa115c000807d001604cc04f800501ea14a474980170072000403e80050d6600f406880031aea0d2a005c2b3004600140058c61003a03d401180750016027c2fd8005003205f400b81b906ea2fa421683d500ca006a00ec09b0016003407b85fb018600140be82d11ea603447ef80a4803300e400bc01f000a37fc002802319ee449c76280cb002e03d419880230186026c0688061001616cc053800d1c461d3407b91e10149005e011822b00090056000807c801b008c0898c1e8017003403e400387ea479a000c0230002003409980051d8a000c08d8039001603d400a80d11c6a1c7409980051d8a00e404d801700c2077400c83f5003a02f200cc00501363b1401c8947019a384200ac0010236003409980050046) (q (ReplayFast.packedGroup 2 0x25fc40780070ec61ca48b2875b0379004e00580230406003400186088023008c00582030185002e00a80230b263a2401180090006005c01c80f702920294046847d06660f1400580c30e0a026c08e8f43106e055a005c00901ee0f14199847d002e00e4035800d00fe16cc3f987bb10021d2c25e81330646) (ReplayFast.packedGroup 1 0x6046c00280230012003400581f304064164106821101360044009857b000203dc03f86c1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30301 : (runProg 6 (evenMask 217) (s30301,get4 s30301 0) p30301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h22 h38 h68 h78 h85 h88 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1183 88),Z5778,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2137,(R Z7129 u104 104),Z2137,Z2137⟩,(R u120 (R u88 Z2894 88) 120)⟩,⟨⟨(R Z296 u72 72),(R (R Z4183 u14 14) u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u27 Z1402 27),Z6358,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2304 101),(R Z7743 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z612 u68 68),Z4584,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1596 91),(R (R Z6760 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u108 Z2468 108),(R u120 Z3308 120)⟩,⟨⟨Z898,Z5334,Z898,Z898⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R Z6845 u4 4) u68 68),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,Z2651,Z3593⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5969 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2161,(R Z7271 u104 104),Z2161,Z2161⟩,(R u121 Z2943 121)⟩,⟨⟨Z406,Z4312,Z406,Z406⟩,⟨Z1470,Z6578,Z1470,Z1470⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z7806 u104 104),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3192⟩,⟨⟨Z728,Z4672,Z728,Z728⟩,⟨Z1645,(R (R Z6778 u4 4) u68 68),Z1645,Z1645⟩,Z2551,Z3382⟩,⟨⟨(R u27 Z941 27),(R Z5452 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1894 101),(R (R Z6869 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2681,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3891,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1349,(R (R Z5995 u4 4) u68 68),Z1349,Z1349⟩,⟨(R u108 Z2250 108),(R Z7465 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z506 u78 78),Z4400,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R (R Z6723 u4 4) u68 68) u104 104),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,Z2404,Z3219⟩,⟨⟨Z764,(R (R (R Z5088 u14 14) u22 22) u78 78),Z764,Z764⟩,⟨Z1712,(R (R Z6797 u4 4) u68 68),Z1712,Z1712⟩,Z2581,Z3441⟩,⟨⟨(R (R Z1014 u4 4) u24 24),(R Z5506 u22 22),(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u37 Z1961 37),Z6891,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u101 Z2732 101),Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4140 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1382 91),(R (R Z6022 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2268 108),(R (R Z7610 u85 85) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3063⟩,⟨⟨(R u91 Z558 91),Z4508,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1552 u78 78),(R (R Z6742 u4 4) u68 68),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2437,Z3271⟩,⟨⟨(R u8 Z797 8),(R (R Z5138 u14 14) u78 78),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1786,(R (R (R Z6816 u4 4) u68 68) u85 85),Z1786,Z1786⟩,Z2618,Z3517⟩,⟨⟨(R u88 Z1134 88),Z5662,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u8 Z2018 8),Z6995,(R u8 Z2018 8),(R u8 Z2018 8)⟩,Z2804,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3816,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1200 u85 85),Z5860,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2145 108),Z7165,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u120 (R Z2906 u104 104) 120)⟩,⟨⟨(R u8 Z308 8),Z4232,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1422 91),(R Z6372 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),(R Z7747 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z640 u14 14),Z4604,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1622,(R (R Z6764 u4 4) u68 68),Z1622,Z1622⟩,Z2477,Z3325⟩,⟨⟨Z914,Z5406,Z914,Z914⟩,⟨(R u108 Z1858 108),(R (R Z6850 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2661,Z3604⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5973 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,(R Z7354 u104 104),Z2170,Z2170⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z437 65),(R Z4343 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1494 u85 85),(R Z6624 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2376,(R Z7812 u104 104),Z2376,Z2376⟩,Z3198⟩,⟨⟨Z739,Z4692,Z739,Z739⟩,⟨(R u88 Z1649 88),(R (R Z6783 u4 4) u68 68),(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z2557,Z3394⟩,⟨⟨(R u91 Z971 91),(R Z5462 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),(R (R Z6873 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2688,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1355,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1355,Z1355⟩,⟨(R u108 Z2254 108),(R Z7542 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z510 u78 78),Z4419,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1531,(R (R Z6728 u4 4) u68 68),Z1531,Z1531⟩,Z2415,Z3251⟩,⟨⟨Z771,(R (R (R Z5095 u14 14) u22 22) u78 78),Z771,Z771⟩,⟨(R Z1735 u38 38),(R (R Z6802 u4 4) u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2585,Z3447⟩,⟨⟨(R u88 Z1026 88),Z5526,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1971 37),Z6935,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2748 u85 85),Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4150 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1387 91),Z6046,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2272 108),(R Z7631 u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3076 u44 44)⟩,⟨⟨Z577,Z4528,Z577,Z577⟩,⟨(R u27 Z1560 27),(R (R Z6746 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2444,Z3283⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z5150 u14 14) u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1799,(R (R (R Z6831 u4 4) u68 68) u104 104),Z1799,Z1799⟩,Z2626,Z3524⟩,⟨⟨Z1138,Z5714,Z1138,Z1138⟩,⟨(R u57 Z2070 57),Z7023,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z2829 u56 56),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3821,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z5955 u4 4) u68 68),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2152,(R (R Z7219 u85 85) u104 104),Z2152,Z2152⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z349 u72 72),Z4272,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1429 91),Z6494,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),(R Z7770 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3160⟩,⟨⟨Z656,Z4628,Z656,Z656⟩,⟨(R Z1630 u24 24),(R (R Z6769 u4 4) u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u121 Z2516 121),Z3339⟩,⟨⟨Z929,(R Z5432 u22 22),Z929,Z929⟩,⟨(R u37 Z1882 37),(R (R Z6854 u4 4) u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2668 u56 56),Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1327,(R (R (R Z5978 u4 4) u68 68) u85 85),Z1327,Z1327⟩,⟨(R Z2194 u44 44),(R Z7374 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z455,(R Z4359 u22 22),Z455,Z455⟩,⟨(R Z1499 u85 85),(R (R Z6714 u4 4) u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2380 u78 78),Z7835,(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3203⟩,⟨⟨Z754,Z4724,Z754,Z754⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6788 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2568,Z3417⟩,⟨⟨(R u91 Z980 91),(R Z5470 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1937 101),(R (R Z6877 u4 4) u68 68),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2700,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1363 27),(R (R Z6010 u4 4) u68 68),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2260 108),Z7563,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z520 27),Z4444,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1539,(R (R Z6732 u4 4) u68 68),Z1539,Z1539⟩,Z2427,Z3260⟩,⟨⟨Z777,(R (R (R Z5101 u14 14) u22 22) u78 78),Z777,Z777⟩,⟨Z1759,(R (R (R Z6807 u4 4) u68 68) u85 85),Z1759,Z1759⟩,Z2589,Z3491⟩,⟨⟨(R Z1039 u68 68),Z5546,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1995 101),(R Z6961 u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3718⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z4160 u14 14) u78 78),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1393 91),Z6198,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,Z7696,Z2276,Z2276⟩,Z3100⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4548,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1570 27),(R (R Z6750 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2451,Z3291⟩,⟨⟨(R u1 Z836 1),(R (R Z5159 u14 14) u78 78),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1815,(R (R Z6836 u4 4) u68 68),Z1815,Z1815⟩,Z2641,Z3566⟩,⟨⟨(R Z1146 u85 85),Z5763,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2106 121),Z7032,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u120 Z2839 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z5962 u4 4) u68 68),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u108 Z2157 108),Z7254,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u8 Z357 8),Z4292,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1455,(R Z6539 u104 104),Z1455,Z1455⟩,⟨Z2335,Z7783,Z2335,Z2335⟩,Z3174⟩,⟨⟨(R Z669 u78 78),Z4652,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1635,(R (R Z6774 u4 4) u68 68),Z1635,Z1635⟩,Z2541,Z3375⟩,⟨⟨Z933,(R Z5441 u22 22),Z933,Z933⟩,⟨(R u101 Z1889 101),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2677,Z3632⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1332,(R (R Z5990 u4 4) u68 68),Z1332,Z1332⟩,⟨(R u108 Z2201 108),Z7435,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z481 u14 14),(R Z4368 u22 22),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1507,(R (R (R Z6718 u4 4) u68 68) u85 85),Z1507,Z1507⟩,⟨Z2388,Z7851,Z2388,Z2388⟩,Z3208⟩,⟨⟨Z759,(R (R Z4919 u14 14) u78 78),Z759,Z759⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6792 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2577,Z3434⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R Z5493 u22 22),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u101 Z1941 101),(R (R Z6881 u4 4) u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u37 Z2714 37),Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4131 u14 14) u22 22) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1378 91),(R (R Z6017 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2264 108),(R Z7604 u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4468,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1548,(R (R Z6737 u4 4) u68 68),Z1548,Z1548⟩,Z2432,Z3265⟩,⟨⟨(R u8 Z786 8),(R (R Z5120 u14 14) u78 78),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1763,(R (R (R Z6812 u4 4) u68 68) u85 85),Z1763,Z1763⟩,Z2593,Z3508⟩,⟨⟨(R Z1066 u22 22),Z5603,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1999 101),Z6988,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u120 Z2790 120),Z3742⟩⟩,⟨⟨⟨Z247,(R (R Z4168 u14 14) u78 78),Z247,Z247⟩,⟨(R u27 Z1398 27),(R Z6317 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z7723,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z603,Z4564,Z603,Z603⟩,⟨(R u91 Z1586 91),(R (R Z6755 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u108 Z2462 108),(R u120 Z3298 120)⟩,⟨⟨(R u65 Z866 65),(R (R Z5178 u14 14) u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1821,(R (R (R Z6840 u4 4) u68 68) u104 104),Z1821,Z1821⟩,Z2646,Z3575⟩,⟨⟨Z1164,Z5773,Z1164,Z1164⟩,⟨Z2126,(R Z7105 u85 85),Z2126,Z2126⟩,Z2858,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1184 88),Z5780,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2138 u44 44),Z7131,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u120 (R u88 Z2898 88) 120)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4184 u14 14) u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u27 Z1403 27),Z6362,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),(R Z7744 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨(R u91 Z1597 91),(R (R Z6761 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2471,Z3313⟩,⟨⟨(R Z904 u22 22),Z5376,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u108 Z1846 108),(R (R Z6846 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2655,Z3601⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5970 u4 4) u68 68),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2162,(R Z7312 u104 104),Z2162,Z2162⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z411 1),(R Z4327 u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1476,Z6586,Z1476,Z1476⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z7807 u104 104),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3194⟩,⟨⟨Z733,Z4676,Z733,Z733⟩,⟨(R u88 Z1646 88),(R (R Z6779 u4 4) u68 68),(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2553,Z3384⟩,⟨⟨(R u27 Z944 27),(R Z5454 u22 22),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u101 Z1895 101),(R (R Z6870 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u120 Z2684 120),Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4052 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1350,(R (R Z5996 u4 4) u68 68),Z1350,Z1350⟩,⟨(R u108 Z2251 108),(R Z7523 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z507 u78 78),Z4404,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1526 u14 14) u22 22),(R (R Z6725 u4 4) u68 68),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,Z2406,Z3233⟩,⟨⟨Z765,(R (R (R Z5089 u14 14) u22 22) u78 78),Z765,Z765⟩,⟨Z1726,(R (R (R Z6798 u4 4) u68 68) u104 104),Z1726,Z1726⟩,Z2582,Z3443⟩,⟨⟨(R (R Z1015 u4 4) u24 24),(R Z5507 u22 22),(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨(R u37 Z1962 37),Z6896,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u101 Z2734 101),Z3692⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4144 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1383 91),(R (R Z6024 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2269 108),(R (R Z7611 u85 85) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3073 u44 44)⟩,⟨⟨Z560,Z4512,Z560,Z560⟩,⟨(R u27 Z1554 27),(R (R Z6743 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2438,Z3274⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z5145 u14 14) u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1787,(R (R (R Z6817 u4 4) u68 68) u85 85),Z1787,Z1787⟩,Z2619,Z3519⟩,⟨⟨(R u88 Z1135 88),Z5667,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u8 Z2029 8),Z6997,(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z2806,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1229 88),Z5861,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2147 108),Z7178,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z2916 57)⟩,⟨⟨Z326,Z4244,Z326,Z326⟩,⟨(R u91 Z1423 91),Z6398,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),Z7755,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z642 u14 14),Z4612,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R Z1627 u24 24),(R (R Z6765 u4 4) u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u108 Z2480 108),Z3326⟩,⟨⟨Z918,Z5407,Z918,Z918⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6851 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2662,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5974 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2188,(R Z7362 u104 104),Z2188,Z2188⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z441 65),(R Z4344 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1495 u85 85),Z6658,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2377 u78 78),(R Z7815 u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3199⟩,⟨⟨Z751,Z4700,Z751,Z751⟩,⟨Z1651,(R (R Z6784 u4 4) u68 68),Z1651,Z1651⟩,Z2558,Z3412⟩,⟨⟨(R u91 Z973 91),(R Z5463 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1901 101),(R (R Z6874 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 Z2690 120),Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1356,(R (R (R Z6000 u4 4) u68 68) u104 104),Z1356,Z1356⟩,⟨(R u108 Z2255 108),(R Z7543 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z511 u78 78),Z4423,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1533,(R (R Z6729 u4 4) u68 68),Z1533,Z1533⟩,Z2417,Z3257⟩,⟨⟨Z773,(R (R (R Z5097 u14 14) u22 22) u78 78),Z773,Z773⟩,⟨(R Z1737 u38 38),(R (R Z6803 u4 4) u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2586,Z3449⟩,⟨⟨(R u88 Z1028 88),Z5529,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1972 37),Z6941,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2753,Z3708⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4151 u14 14) u78 78),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1388 91),Z6058,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2273 108),Z7688,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u108 Z3095 108)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4532,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1564 27),(R (R Z6747 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2445,(R Z3285 u56 56)⟩,⟨⟨(R Z828 u72 72),(R (R Z5151 u14 14) u78 78),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1812,(R (R Z6833 u4 4) u68 68),Z1812,Z1812⟩,Z2630,Z3525⟩,⟨⟨Z1139,Z5736,Z1139,Z1139⟩,⟨(R u57 Z2076 57),Z7029,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z2830 u56 56),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3822,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z5956 u4 4) u68 68),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u108 Z2154 108),Z7238,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z350 u72 72),Z4276,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1446,Z6498,Z1446,Z1446⟩,⟨Z2325,(R Z7771 u104 104),Z2325,Z2325⟩,Z3169⟩,⟨⟨(R Z665 u78 78),Z4640,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1631 u24 24),(R (R Z6770 u4 4) u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u121 Z2525 121),Z3341⟩,⟨⟨Z930,(R Z5434 u22 22),Z930,Z930⟩,⟨(R u37 Z1883 37),(R (R Z6855 u4 4) u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2670 u56 56),Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1329,(R (R (R Z5980 u4 4) u68 68) u85 85),Z1329,Z1329⟩,⟨(R Z2195 u44 44),(R Z7375 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z459,(R Z4360 u22 22),Z459,Z459⟩,⟨Z1500,(R (R Z6715 u4 4) u68 68),Z1500,Z1500⟩,⟨(R Z2381 u78 78),Z7841,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3204⟩,⟨⟨Z755,Z4728,Z755,Z755⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6789 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2570,Z3420⟩,⟨⟨(R u91 Z982 91),(R Z5472 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1938 101),(R (R Z6878 u4 4) u68 68),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u37 Z2703 37),Z3663⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4120,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u27 Z1364 27),(R (R Z6012 u4 4) u68 68),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2261 108),Z7565,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z522 27),Z4448,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1541,(R (R Z6733 u4 4) u68 68),Z1541,Z1541⟩,Z2429,Z3262⟩,⟨⟨Z783,(R (R Z5115 u14 14) u78 78),Z783,Z783⟩,⟨Z1760,(R (R (R Z6808 u4 4) u68 68) u85 85),Z1760,Z1760⟩,Z2590,Z3493⟩,⟨⟨Z1055,Z5574,Z1055,Z1055⟩,⟨(R u101 Z1996 101),(R Z6970 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2778 u22 22) u38 38),Z3719⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4163 u14 14) u78 78),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1395 27),Z6238,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),Z7700,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3105⟩,⟨⟨Z592,Z4552,Z592,Z592⟩,⟨(R u27 Z1571 27),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2455,(R u120 Z3292 120)⟩,⟨⟨(R u1 Z842 1),(R (R Z5172 u14 14) u78 78),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1817,(R (R Z6837 u4 4) u68 68),Z1817,Z1817⟩,Z2642,Z3568⟩,⟨⟨Z1148,Z5768,Z1148,Z1148⟩,⟨Z2112,Z7043,Z2112,Z2112⟩,(R u120 Z2841 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5964 u4 4) u68 68),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u108 Z2158 108),(R Z7267 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u8 Z362 8),Z4296,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1456,Z6554,Z1456,Z1456⟩,⟨Z2341,Z7789,Z2341,Z2341⟩,Z3178⟩,⟨⟨Z670,Z4656,Z670,Z670⟩,⟨(R u88 Z1640 88),(R (R Z6775 u4 4) u68 68),(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2544,Z3376⟩,⟨⟨Z934,(R Z5443 u22 22),Z934,Z934⟩,⟨(R u101 Z1890 101),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u120 Z2678 120),Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1344,(R (R Z5992 u4 4) u68 68),Z1344,Z1344⟩,⟨(R u108 Z2203 108),(R Z7445 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z484 u14 14),Z4380,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1513,(R (R Z6720 u4 4) u68 68),Z1513,Z1513⟩,Z2394,Z3209⟩,⟨⟨Z760,(R (R Z4920 u14 14) u78 78),Z760,Z760⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6793 u4 4) u68 68) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2578,Z3436⟩,⟨⟨(R Z1011 u24 24),(R Z5497 u22 22),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1958,(R (R Z6882 u4 4) u68 68),Z1958,Z1958⟩,(R u37 Z2716 37),Z3670⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1379 91),(R (R Z6018 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),(R (R Z7607 u85 85) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z554 91),Z4476,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1549 u78 78),(R (R Z6738 u4 4) u68 68),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2433,Z3267⟩,⟨⟨(R u8 Z794 8),(R (R Z5121 u14 14) u78 78),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1765,(R (R (R Z6813 u4 4) u68 68) u85 85),Z1765,Z1765⟩,Z2594,Z3510⟩,⟨⟨(R Z1067 u22 22),Z5612,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z2000 101),Z6990,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u120 Z2792 120),Z3743⟩⟩,⟨⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R (R Z4172 u14 14) u78 78),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u27 Z1399 27),(R Z6318 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),(R Z7733 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z604 108),Z4568,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1590 91),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2464,(R u120 Z3301 120)⟩,⟨⟨(R Z878 u85 85),(R (R Z5181 u14 14) u78 78),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1824,(R (R Z6842 u4 4) u68 68),Z1824,Z1824⟩,Z2647,Z3578⟩,⟨⟨(R u88 Z1180 88),Z5774,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2134,Z7118,Z2134,Z2134⟩,(R u120 (R u88 Z2889 88) 120),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1193,Z5781,Z1193,Z1193⟩,⟨(R Z2140 u44 44),Z7133,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u120 (R u88 Z2900 88) 120)⟩,⟨⟨Z300,(R (R Z4188 u14 14) u78 78),Z300,Z300⟩,⟨(R u27 Z1404 27),Z6366,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),(R Z7745 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z637,Z4592,Z637,Z637⟩,⟨(R u91 Z1598 91),(R (R Z6762 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u108 Z2473 108),Z3317⟩,⟨⟨(R Z906 u22 22),Z5377,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1847,(R (R Z6847 u4 4) u68 68),Z1847,Z1847⟩,Z2656,Z3602⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5971 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2163,(R (R Z7324 u85 85) u104 104),Z2163,Z2163⟩,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z415 1),(R Z4328 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1477,(R Z6614 u104 104),Z1477,Z1477⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z7809 u104 104),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3196⟩,⟨⟨Z735,Z4684,Z735,Z735⟩,⟨(R u88 Z1647 88),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2554,Z3386⟩,⟨⟨(R u27 Z945 27),(R Z5459 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),(R (R Z6871 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u120 Z2685 120),Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4064 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1351,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1351,Z1351⟩,⟨(R u108 Z2252 108),(R Z7540 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z508 u78 78),Z4412,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1527,(R (R Z6726 u4 4) u68 68),Z1527,Z1527⟩,Z2407,Z3234⟩,⟨⟨Z768,(R (R (R Z5092 u14 14) u22 22) u78 78),Z768,Z768⟩,⟨(R Z1733 u38 38),(R (R Z6800 u4 4) u68 68),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2583,Z3445⟩,⟨⟨(R u88 Z1016 88),(R Z5508 u22 22),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1969 37),Z6899,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u101 Z2738 101),Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4147 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1384 91),(R (R Z6026 u4 4) u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2270 108),(R Z7622 u85 85),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3074⟩,⟨⟨Z565,Z4516,Z565,Z565⟩,⟨(R u27 Z1558 27),(R (R Z6744 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2439,Z3277⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z5146 u14 14) u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1788,(R (R Z6829 u4 4) u68 68),Z1788,Z1788⟩,Z2623,Z3521⟩,⟨⟨(R u88 Z1136 88),Z5711,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6999,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,Z2824,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z5953 u4 4) u68 68),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2148,(R Z7194 u104 104),Z2148,Z2148⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z347 u72 72),Z4248,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1424 91),(R Z6406 u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),Z7756,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3155⟩,⟨⟨(R Z643 u14 14),Z4616,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R Z1628 u24 24),(R (R (R Z6766 u4 4) u68 68) u85 85),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2485 u104 104),Z3327⟩,⟨⟨Z924,(R Z5421 u22 22),Z924,Z924⟩,⟨(R u37 Z1879 37),(R (R Z6852 u4 4) u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2663,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,(R (R Z5975 u4 4) u68 68),Z1307,Z1307⟩,⟨(R Z2191 u44 44),Z7365,(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z443 65),(R Z4348 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1496,Z6674,Z1496,Z1496⟩,⟨(R Z2378 u78 78),(R Z7816 u104 104),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3200⟩,⟨⟨Z752,Z4704,Z752,Z752⟩,⟨(R u88 Z1652 88),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u88 Z1652 88),(R u88 Z1652 88)⟩,Z2560,Z3413⟩,⟨⟨(R u91 Z977 91),(R Z5467 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1904 101),(R (R Z6875 u4 4) u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u120 Z2691 120),Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1357,(R (R Z6006 u4 4) u68 68),Z1357,Z1357⟩,⟨(R u108 Z2256 108),(R Z7545 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z512,Z4428,Z512,Z512⟩,⟨Z1535,(R (R Z6730 u4 4) u68 68),Z1535,Z1535⟩,Z2418,Z3258⟩,⟨⟨Z775,(R (R (R Z5099 u14 14) u22 22) u78 78),Z775,Z775⟩,⟨Z1751,(R (R Z6804 u4 4) u68 68),Z1751,Z1751⟩,Z2587,Z3488⟩,⟨⟨Z1030,Z5536,Z1030,Z1030⟩,⟨(R u37 Z1973 37),Z6945,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z2774 u38 38) u56 56),Z3713⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4152 u14 14) u78 78),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1389 91),Z6060,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2274 108),Z7691,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z588 u44 44),Z4536,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1565 27),(R (R Z6748 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2449,(R Z3288 u56 56)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z5152 u14 14) u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1813,(R (R Z6834 u4 4) u68 68),Z1813,Z1813⟩,Z2632,Z3563⟩,⟨⟨Z1140,Z5741,Z1140,Z1140⟩,⟨(R u121 Z2096 121),Z7030,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2831 u56 56),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z5958 u4 4) u68 68),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u108 Z2155 108),(R Z7249 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z352,Z4280,Z352,Z352⟩,⟨Z1447,Z6534,Z1447,Z1447⟩,⟨Z2329,(R Z7773 u104 104),Z2329,Z2329⟩,Z3172⟩,⟨⟨(R Z666 u78 78),Z4644,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1632 u24 24),(R (R (R Z6771 u4 4) u68 68) u104 104),(R Z1632 u24 24),(R Z1632 u24 24)⟩,(R u121 Z2529 121),Z3372⟩,⟨⟨Z931,(R Z5437 u22 22),Z931,Z931⟩,⟨(R u37 Z1885 37),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u120 Z2674 120),Z3619⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1330,(R (R Z5986 u4 4) u68 68),Z1330,Z1330⟩,⟨(R u108 Z2197 108),(R Z7403 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z475,(R Z4364 u22 22),Z475,Z475⟩,⟨Z1501,(R (R Z6716 u4 4) u68 68),Z1501,Z1501⟩,⟨Z2382,Z7846,Z2382,Z2382⟩,Z3205⟩,⟨⟨Z757,Z4732,Z757,Z757⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6790 u4 4) u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2573,Z3432⟩,⟨⟨Z985,(R Z5475 u22 22),Z985,Z985⟩,⟨(R u101 Z1939 101),(R (R Z6879 u4 4) u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u37 Z2710 37),Z3665⟩⟩,⟨⟨⟨Z88,(R (R Z4124 u14 14) u78 78),Z88,Z88⟩,⟨(R u27 Z1365 27),(R (R Z6014 u4 4) u68 68),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2262 108),(R (R Z7589 u85 85) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 Z531 27),Z4460,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1544,(R (R Z6734 u4 4) u68 68),Z1544,Z1544⟩,Z2430,Z3263⟩,⟨⟨Z784,(R (R Z5116 u14 14) u78 78),Z784,Z784⟩,⟨Z1761,(R (R (R Z6809 u4 4) u68 68) u85 85),Z1761,Z1761⟩,Z2591,Z3495⟩,⟨⟨(R Z1063 u22 22),Z5592,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1997 101),Z6983,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3722⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4164 u14 14) u78 78),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1396 27),Z6258,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2281 37),Z7701,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z595 108),Z4556,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1580 91),(R (R Z6753 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2458 u44 44),Z3293⟩,⟨⟨(R u1 Z849 1),(R (R Z5175 u14 14) u78 78),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1818,(R (R Z6838 u4 4) u68 68),Z1818,Z1818⟩,Z2644,Z3572⟩,⟨⟨Z1161,Z5771,Z1161,Z1161⟩,⟨Z2117,Z7058,Z2117,Z2117⟩,Z2843,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,(R (R Z5966 u4 4) u68 68),Z1254,Z1254⟩,⟨(R u108 Z2159 108),(R Z7269 u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u8 Z368 8),Z4304,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1461,(R Z6570 u104 104),Z1461,Z1461⟩,⟨(R Z2350 u38 38),Z7791,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3187⟩,⟨⟨Z724,Z4664,Z724,Z724⟩,⟨(R u88 Z1643 88),(R (R Z6776 u4 4) u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2545,Z3378⟩,⟨⟨Z935,(R Z5444 u22 22),Z935,Z935⟩,⟨(R u101 Z1891 101),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u120 Z2679 120),Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1345,(R (R Z5993 u4 4) u68 68),Z1345,Z1345⟩,⟨(R u108 Z2205 108),(R Z7463 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z485 u14 14),Z4384,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R (R Z1521 u14 14) u22 22),(R (R Z6721 u4 4) u68 68),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,Z2402,Z3210⟩,⟨⟨Z761,(R Z4960 u22 22),Z761,Z761⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6795 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2579,Z3437⟩,⟨⟨(R (R Z1012 u4 4) u24 24),(R Z5500 u22 22),(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,⟨(R u37 Z1959 37),(R (R Z6883 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u37 Z2719 37),Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4136 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1380 91),(R (R Z6019 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2266 108),(R (R Z7608 u85 85) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z555 91),Z4488,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1550 u78 78),(R (R Z6739 u4 4) u68 68),(R Z1550 u78 78),(R Z1550 u78 78)⟩,Z2434,Z3268⟩,⟨⟨(R u8 Z795 8),(R (R Z5132 u14 14) u78 78),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1773,(R (R (R Z6814 u4 4) u68 68) u85 85),Z1773,Z1773⟩,Z2600,Z3512⟩,⟨⟨(R u88 Z1132 88),Z5641,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2009 u104 104),Z6992,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u120 Z2794 120),Z3745⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4180 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u27 Z1400 27),(R Z6319 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),Z7735,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z607 108),Z4572,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1591 91),(R (R Z6758 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2465,(R u120 Z3304 120)⟩,⟨⟨Z883,(R Z5317 u22 22),Z883,Z883⟩,⟨Z1830,(R (R Z6843 u4 4) u68 68),Z1830,Z1830⟩,Z2649,Z3579⟩,⟨⟨(R u88 Z1181 88),Z5776,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2135,Z7119,Z2135,Z2135⟩,(R u120 Z2890 120),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3814,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1194,Z5841,Z1194,Z1194⟩,⟨(R u108 Z2144 108),Z7135,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u120 (R u88 Z2903 88) 120)⟩,⟨⟨(R u8 Z306 8),Z4220,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u91 Z1421 91),(R Z6370 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),(R Z7746 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z639 u14 14),Z4600,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1606,(R (R Z6763 u4 4) u68 68),Z1606,Z1606⟩,(R u108 Z2474 108),Z3321⟩,⟨⟨(R Z908 u22 22),Z5379,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u108 Z1852 108),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2657,Z3603⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5972 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2168,Z7349,Z2168,Z2168⟩,Z2946⟩,⟨⟨(R u65 Z434 65),(R Z4332 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1483,(R Z6616 u104 104),Z1483,Z1483⟩,⟨Z2367,(R Z7810 u104 104),Z2367,Z2367⟩,Z3197⟩,⟨⟨Z737,Z4688,Z737,Z737⟩,⟨Z1648,(R (R Z6782 u4 4) u68 68),Z1648,Z1648⟩,Z2556,Z3390⟩,⟨⟨(R u27 Z954 27),(R Z5461 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1898 101),(R (R Z6872 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2686 120),Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1354,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1354,Z1354⟩,⟨(R u108 Z2253 108),(R Z7541 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z509,Z4416,Z509,Z509⟩,⟨Z1530,(R (R Z6727 u4 4) u68 68),Z1530,Z1530⟩,Z2414,Z3245⟩,⟨⟨Z770,(R (R (R Z5093 u14 14) u22 22) u78 78),Z770,Z770⟩,⟨(R Z1734 u38 38),(R (R Z6801 u4 4) u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2584,Z3446⟩,⟨⟨(R u88 Z1022 88),Z5515,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1970 37),Z6921,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u101 Z2740 101),Z3696⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4148 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1385 91),(R (R Z6028 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2271 108),(R Z7625 u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z566,Z4520,Z566,Z566⟩,⟨(R u27 Z1559 27),(R (R Z6745 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2443,Z3280⟩,⟨⟨(R Z826 u78 78),(R (R Z5147 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1791,(R (R Z6830 u4 4) u68 68),Z1791,Z1791⟩,Z2624,Z3522⟩,⟨⟨(R u88 Z1137 88),Z5712,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u57 Z2067 57),Z7022,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2827 u56 56),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3820,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1232 88),(R (R Z5954 u4 4) u68 68),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2150,(R Z7207 u104 104),Z2150,Z2150⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z348 u72 72),(R Z4256 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1428 91),(R Z6414 u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),Z7765,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3158⟩,⟨⟨Z644,Z4620,Z644,Z644⟩,⟨Z1629,(R (R Z6768 u4 4) u68 68),Z1629,Z1629⟩,(R u57 Z2490 57),Z3337⟩,⟨⟨Z927,(R Z5431 u22 22),Z927,Z927⟩,⟨(R u37 Z1880 37),(R (R Z6853 u4 4) u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2667,Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1324,(R (R Z5976 u4 4) u68 68),Z1324,Z1324⟩,⟨(R Z2193 u44 44),(R Z7372 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z450 65),(R Z4352 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1498 u85 85),(R (R Z6713 u4 4) u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2379 u78 78),(R Z7817 u104 104),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3201⟩,⟨⟨Z753,Z4708,Z753,Z753⟩,⟨Z1655,(R (R Z6787 u4 4) u68 68),Z1655,Z1655⟩,Z2563,Z3415⟩,⟨⟨(R u91 Z979 91),(R Z5468 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1936 101),(R (R Z6876 u4 4) u68 68),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2697,Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,(R (R Z6008 u4 4) u68 68),Z1358,Z1358⟩,⟨(R u108 Z2257 108),Z7556,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z518 27),Z4440,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1537,(R (R Z6731 u4 4) u68 68),Z1537,Z1537⟩,Z2424,Z3259⟩,⟨⟨Z776,(R (R (R Z5100 u14 14) u22 22) u78 78),Z776,Z776⟩,⟨Z1752,(R (R Z6805 u4 4) u68 68),Z1752,Z1752⟩,Z2588,Z3489⟩,⟨⟨(R u88 Z1033 88),Z5545,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1974 37),Z6958,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3716⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4156 u14 14) u78 78),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1390 91),Z6086,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2275 108),Z7693,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3098 108)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4544,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1566 27),(R (R Z6749 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2450,(R Z3289 u56 56)⟩,⟨⟨Z830,(R (R Z5156 u14 14) u78 78),Z830,Z830⟩,⟨Z1814,(R (R Z6835 u4 4) u68 68),Z1814,Z1814⟩,Z2639,Z3564⟩,⟨⟨Z1141,Z5742,Z1141,Z1141⟩,⟨(R u121 Z2102 121),Z7031,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u120 Z2837 120),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5960 u4 4) u68 68),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u108 Z2156 108),Z7251,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u8 Z355 8),Z4288,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1449,(R Z6538 u104 104),Z1449,Z1449⟩,⟨Z2332,(R Z7774 u104 104),Z2332,Z2332⟩,Z3173⟩,⟨⟨(R Z668 u78 78),Z4648,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u88 Z1634 88),(R (R Z6773 u4 4) u68 68),(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2537,Z3373⟩,⟨⟨Z932,(R Z5438 u22 22),Z932,Z932⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6858 u4 4) u68 68) u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2675,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1331,(R (R Z5988 u4 4) u68 68),Z1331,Z1331⟩,⟨(R u108 Z2198 108),(R (R Z7415 u85 85) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z480 u14 14),(R Z4367 u22 22),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1504,(R (R Z6717 u4 4) u68 68),Z1504,Z1504⟩,⟨Z2385,Z7850,Z2385,Z2385⟩,Z3206⟩,⟨⟨Z758,(R (R Z4914 u14 14) u78 78),Z758,Z758⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6791 u4 4) u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2574,Z3433⟩,⟨⟨Z989,(R Z5476 u22 22),Z989,Z989⟩,⟨(R u101 Z1940 101),(R (R Z6880 u4 4) u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u37 Z2712 37),Z3666⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4127 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1377 27),(R (R Z6016 u4 4) u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2263 108),(R Z7596 u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z544 91),Z4464,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1547 u78 78),(R (R (R Z6735 u4 4) u68 68) u85 85),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2431,Z3264⟩,⟨⟨(R u8 Z785 8),(R (R Z5117 u14 14) u78 78),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1762,(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),Z1762,Z1762⟩,Z2592,Z3496⟩,⟨⟨(R Z1065 u22 22),Z5600,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1998 101),Z6987,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2784,Z3724⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4166 u14 14) u78 78),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1397 27),Z6278,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2284 37),Z7703,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 Z598 108),Z4560,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1585 91),(R (R Z6754 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2460 u44 44),(R u120 Z3295 120)⟩,⟨⟨(R u65 Z859 65),(R (R Z5176 u14 14) u78 78),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1819,(R (R Z6839 u4 4) u68 68),Z1819,Z1819⟩,Z2645,Z3574⟩,⟨⟨Z1163,Z5772,Z1163,Z1163⟩,⟨Z2122,(R (R Z7099 u85 85) u104 104),Z2122,Z2122⟩,Z2845,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5968 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2160,(R Z7270 u104 104),Z2160,Z2160⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u24 24),Z4308,(R (R u8 (R Z378 u4 4) 8) u24 24),(R (R u8 (R Z378 u4 4) 8) u24 24)⟩,⟨Z1469,(R Z6572 u104 104),Z1469,Z1469⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z7804 u104 104),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3188⟩,⟨⟨Z726,Z4668,Z726,Z726⟩,⟨Z1644,(R (R Z6777 u4 4) u68 68),Z1644,Z1644⟩,Z2547,Z3380⟩,⟨⟨Z936,(R Z5449 u22 22),Z936,Z936⟩,⟨(R u101 Z1892 101),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u120 Z2680 120),Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,(R (R Z5994 u4 4) u68 68),Z1347,Z1347⟩,⟨Z2222,(R Z7464 u104 104),Z2222,Z2222⟩,(R u121 Z2975 121)⟩,⟨⟨Z501,Z4388,Z501,Z501⟩,⟨(R Z1522 u22 22),(R (R Z6722 u4 4) u68 68),(R Z1522 u22 22),(R Z1522 u22 22)⟩,Z2403,Z3211⟩,⟨⟨Z763,(R (R (R Z5073 u14 14) u22 22) u78 78),Z763,Z763⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6796 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2580,Z3439⟩,⟨⟨(R Z1013 u4 4),(R Z5502 u22 22),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1960 37),Z6890,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u37 Z2720 37),Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4139 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1381 91),(R (R Z6020 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2267 108),(R (R Z7609 u85 85) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3052⟩,⟨⟨(R u91 Z557 91),Z4504,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1551 u78 78),(R (R (R Z6740 u4 4) u68 68) u104 104),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2435,Z3270⟩,⟨⟨Z796,(R (R Z5136 u14 14) u78 78),Z796,Z796⟩,⟨Z1775,(R (R (R Z6815 u4 4) u68 68) u85 85),Z1775,Z1775⟩,Z2616,Z3515⟩,⟨⟨(R u88 Z1133 88),Z5642,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2016,(R Z6993 u104 104),Z2016,Z2016⟩,Z2797,Z3746⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4181 u14 14) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u27 Z1401 27),(R Z6350 u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2296 37),(R Z7742 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z610 108),Z4580,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1592 91),(R (R Z6759 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u108 Z2467 108),(R u120 Z3307 120)⟩,⟨⟨Z892,(R Z5326 u22 22),Z892,Z892⟩,⟨(R (R Z1840 u4 4) u44 44),(R (R Z6844 u4 4) u68 68),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,Z2650,Z3589⟩,⟨⟨(R u88 Z1182 88),Z5777,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2136,Z7128,Z2136,Z2136⟩,(R u120 (R u88 Z2892 88) 120),Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30301 ok30301)
