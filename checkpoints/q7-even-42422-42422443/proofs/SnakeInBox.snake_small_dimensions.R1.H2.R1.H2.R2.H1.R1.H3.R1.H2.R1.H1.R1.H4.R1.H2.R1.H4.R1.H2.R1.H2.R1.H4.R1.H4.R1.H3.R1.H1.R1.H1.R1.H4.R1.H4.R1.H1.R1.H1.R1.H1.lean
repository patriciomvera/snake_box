import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s27592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 8855193846986918133790) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 7305793443383040573466) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 134706081079461)) (node (node (lf 900812294652502148) (lf 3359103) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906218149) (lf 90169080578056) (lf 15906218149) (lf 15906218149)) (node (lf 1053962173398220994) (lf 8707746005082144538672) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 202317723697232)) (node (node (lf 85231410240267290920763402) (lf 125357412778084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134152768102564) (lf 107761535320076) (lf 134152768102564) (lf 134152768102564)) (lf 1540278906820018198) (lf 14020088513050138345532)) (node (node (lf 7010483411371519295630) (lf 131954281152576) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399665325) (lf 129752707727386) (lf 103916399665325) (lf 103916399665325)) (lf 53332690001951) (lf 3375385))) (node (node (node (lf 1597587) (lf 3293533) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 9371954890327439704108) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 8117360113933724549152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369576617)) (node (node (lf 9961448981879698046982) (lf 14362894422) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189316623) (lf 114358336749576) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989319) (lf 108864805060676) (lf 6375989319) (lf 6375989319)) (lf 1666398940121808978)) (node (node (lf 51129237069837) (lf 125354795368476) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 96766553096206) (lf 3825639465) (lf 3825639465)) (lf 123159665344712) (lf 2089087)) (node (node (lf 10625756967207516225564) (lf 131955757547606) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808193998979228) (lf 120957285662756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1843297) (lf 3309861))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 11342749833) (lf 8117206978352254140424) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 6936768495413189017636) (lf 40136939708425) (lf 40136939708425)) (lf 2056427)) (node (node (lf 2080579607) (lf 1026927928699289640) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 107761535320076) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906966728) (lf 129755660517446) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 7852433461)) (node (node (lf 121508719730829) (lf 109962437656616) (lf 121508719730829) (lf 121508719730829)) (node (lf 1531963) (lf 7231862345302922264590) (lf 1531963) (lf 1531963)) (lf 16846135515) (lf 16980385985)) (node (node (lf 11208532131) (lf 6420241642551826022428) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 1540156) (lf 12819325103) (lf 12819325103)) (lf 1843409) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3506547) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 6493947543058389352456) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399305) (lf 8707755005684329529380) (lf 14027399305) (lf 14027399305)) (lf 13429788193594314358828)) (node (node (lf 31338296188937) (lf 1080971125033140276) (lf 31338296188937) (lf 31338296188937)) (node (lf 864788446912544936) (lf 6936714439023520940044) (lf 864788446912544936) (lf 864788446912544936)) (lf 1744981) (lf 8523833403)) (node (node (lf 52228882882575) (lf 105564793733166) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860077) (lf 8117459183229922230286) (lf 68723570860077) (lf 68723570860077)) (lf 12839492374438441861204) (lf 3227913)) (node (node (lf 88255274414894044227608580) (lf 8855274910680699322396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11806208974138999439392) (lf 129757136912476) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 64328208785445) (lf 3195205)))) (node (node (node (node (lf 286727) (lf 3473749) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 9371720695450234617886) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 8707755000186771390490) (lf 1630403) (lf 1630403)) (lf 1892455)) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 96766150443016) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432077) (lf 8707800048277673082928) (lf 14027432077) (lf 14027432077)) (lf 1974509)) (node (node (lf 102815008776339) (lf 138551552344184) (lf 102815008776339) (lf 102815008776339)) (node (lf 466967) (lf 108861046964236) (lf 466967) (lf 466967)) (lf 14430134423) (lf 16980599005)) (node (node (lf 8191210140627843072142) (lf 125357748158536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021021) (lf 103364830920736) (lf 139100906021021) (lf 139100906021021)) (lf 105784551419033653416149022) (lf 3162395))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218145800) (lf 8855464092651374805076) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98530627489893313900199942) (lf 8117414157129253093408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1080990369708572840)) (node (node (lf 95668115988614) (lf 16107044875) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879702695) (lf 122054918258696) (lf 11879702695) (lf 11879702695)) (node (lf 14027448463) (lf 8707854102468317904964) (lf 14027448463) (lf 14027448463)) (lf 2056419)) (node (node (lf 51131384602653) (lf 139648446742556) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543129) (lf 114358739402766) (lf 4362543129) (lf 4362543129)) (lf 123159665246360) (lf 17114816735)) (node (node (lf 106113677910173) (lf 131956428636256) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592287) (lf 103365904662576) (lf 4362592287) (lf 4362592287)) (lf 53332555735073) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3391851) (lf 2617368583) (lf 2617368583)) (node (lf 12416524425) (lf 87970057289736) (lf 12416524425) (lf 12416524425)) (node (lf 13490512069) (lf 8707655926492527198244) (lf 13490512069) (lf 13490512069)) (lf 62129722712109)) (node (node (lf 5838725143) (lf 954870334929666092) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446957) (lf 122055186694156) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670280) (lf 129757136912476) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16443547861)) (node (node (lf 990895282853224588) (lf 11275272232) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819341499) (lf 8191093037137563779086) (lf 12819341499) (lf 12819341499)) (lf 14967070875) (lf 139654889996480)) (node (node (lf 1859747) (lf 8412490002516081475612) (lf 1859747) (lf 1859747)) (node (lf 17114325167) (lf 122058944790596) (lf 17114325167) (lf 17114325167)) (lf 6913040483) (lf 3440955))) (node (node (node (lf 9740061028098481635332) (lf 3424633) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477755949) (lf 84671522357256) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 8191345250811324891172) (lf 876635) (lf 876635)) (lf 139104396091621)) (node (node (lf 1261038684137005064) (lf 954870335869190202) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1080969475564880040) (lf 8707601870102859120652) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1531287651155091538) (lf 16980599003)) (node (node (lf 105014166282395) (lf 131953073193006) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311925) (lf 8191345238716696985614) (lf 68723839311925) (lf 68723839311925)) (lf 12839492374438441811996) (lf 3195149)) (node (node (lf 125905692598437) (lf 8412670146501176623132) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575601) (lf 1933420) (lf 12953575601) (lf 12953575601)) (lf 15369789637) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 7379472340983537303592) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 120956614574106) (lf 55531042054213) (lf 55531042054213)) (lf 127008761233574)) (node (node (lf 9887652997285959254020) (lf 13087604776) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130304812916909) (lf 7305793433487435923464) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906611405) (lf 8707863098672456384560) (lf 15906611405) (lf 15906611405)) (lf 1974481)) (node (node (lf 981886983952629915) (lf 86871887822876) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515687) (lf 8707854071681992327180) (lf 1515687) (lf 1515687)) (lf 15101255893) (lf 16980549853)) (node (node (lf 35736342749213) (lf 138551887888456) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557073053) (lf 120957017227296) (lf 106115557073053) (lf 106115557073053)) (lf 140202699579599) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 11342766245) (lf 7674476113383164837896) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 7674737335355692335136) (lf 127008023060679) (lf 127008023060679)) (lf 1925227)) (node (node (lf 927837191354310790) (lf 16913031292) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015240155279) (lf 8117206980551277395980) (lf 105015240155279) (lf 105015240155279)) (node (lf 999913480378695822) (lf 129755526299716) (lf 999913480378695822) (lf 999913480378695822)) (lf 8389599349)) (node (node (lf 103914654638235) (lf 123155906297886) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 1163278) (lf 8120639513) (lf 8120639513)) (lf 6241869907) (lf 17114833137)) (node (node (lf 123708011454617) (lf 15301804132) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341883) (lf 129754184122416) (lf 8523341883) (lf 8523341883)) (lf 15101321437) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 12550774947) (lf 107761266884616) (lf 12550774947) (lf 12550774947)) (node (lf 114912455614601) (lf 8707709969688055742500) (lf 114912455614601) (lf 114912455614601)) (lf 68727060930661)) (node (node (lf 14429659287) (lf 107213927415852) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333678124) (lf 6936669403027247153164) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6107603027) (lf 206716307144760)) (node (node (lf 18144022421519) (lf 109962706092076) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325083) (lf 8191147080333092323342) (lf 12819325083) (lf 12819325083)) (lf 53332555817045) (lf 3195139)) (node (node (lf 55528357404707) (lf 9371720694350722990108) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738222010417) (lf 120959567364166) (lf 35738222010417) (lf 35738222010417)) (lf 15369789603) (lf 3309885))) (node (node (node (lf 9740205152083657170948) (lf 3539321) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403915789) (lf 8117288043145546956808) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794253) (lf 122056797306916) (lf 1794253) (lf 1794253)) (lf 9298240007368016167116)) (node (node (lf 101715631349897) (lf 1135014320964337722) (lf 101715631349897) (lf 101715631349897)) (node (lf 1387172460931514421) (lf 7305703363693911605260) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 16443482325) (lf 17114816699)) (node (node (lf 122606352326799) (lf 116560715481146) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570745373) (lf 129751902421006) (lf 68723570745373) (lf 68723570745373)) (lf 8265136760400524181660) (lf 3326221)) (node (node (lf 6641602578041397330052) (lf 8855464061865049227292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 7305649328194964455450) (lf 12953559225) (lf 12953559225)) (lf 125909316706469) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 9298113870836938735660) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 8117306070738196004896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175128777)) (node (node (lf 112161730035853) (lf 13087752250) (lf 112161730035853) (lf 112161730035853)) (node (lf 130303739076749) (lf 8117459179931387346952) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 107764756545596) (lf 1695823) (lf 1695823)) (lf 958547)) (node (node (lf 18143888236557) (lf 109961632350236) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 129751768203276) (lf 1368215) (lf 1368215)) (lf 15101239497) (lf 16980353213)) (node (node (lf 53328528777241) (lf 14228062292) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905906333) (lf 103365099356196) (lf 139100905906333) (lf 139100905906333)) (lf 9371954918371161194654) (lf 3326241))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 97318121808009) (lf 5903597689503081414664) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466154191170060422) (lf 8707854082677108604960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726115)) (node (node (lf 10403111059) (lf 878296495940796446) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 87970325725196) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076936) (lf 8191345269503022563398) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389566565)) (node (node (lf 121508719730843) (lf 94569274638376) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526441) (lf 7305604285601620901902) (lf 12953526441) (lf 12953526441)) (lf 8255135771) (lf 17114734785)) (node (node (lf 1008911880453079192) (lf 900803496411463704) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575611) (lf 114361826410556) (lf 12953575611) (lf 12953575611)) (lf 15101321377) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3457393) (lf 10134610055) (lf 10134610055)) (node (lf 128655344124076) (lf 122054918258696) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646789) (lf 8707745998485074772004) (lf 1646789) (lf 1646789)) (lf 13429788193594314408036)) (node (node (lf 14429708439) (lf 878304193998700596) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783081) (lf 8117288045344570212364) (lf 106114751783081) (lf 106114751783081)) (lf 14698586323) (lf 8389615723)) (node (node (lf 52231030448159) (lf 131952938975276) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738222026805) (lf 103363622961166) (lf 35738222026805) (lf 35738222026805)) (lf 68725987057749) (lf 3547567)) (node (node (lf 55528894341157) (lf 7379508363183486566428) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 120960238452816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 59930162520133) (lf 3440961))) (node (node (node (lf 900803497552822404) (lf 3391869) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879686285) (lf 7674584199774221926408) (lf 11879686285) (lf 11879686285)) (node (lf 1925327) (lf 7305793455477668479024) (lf 1925327) (lf 1925327)) (lf 9298226494919463764140)) (node (node (lf 828750302635278472) (lf 1026943873429831776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702859460773) (lf 96766418878476) (lf 134702859460773) (lf 134702859460773)) (lf 1761367) (lf 68726792364093)) (node (node (lf 105014032031887) (lf 131953878499386) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 103364428267546) (lf 106115557187765) (lf 106115557187765)) (lf 9298167940976408625308) (lf 3260687)) (node (node (lf 8412526040113556504708) (lf 9298239962830412316700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 96767358402586) (lf 106115288670369) (lf 106115288670369)) (lf 16443547845) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 7895981169550786134046) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 8191237158922709663770) (lf 565315) (lf 565315)) (lf 130307497435301)) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 12684992653) (lf 7231916385199915925512) (lf 12684992653) (lf 12684992653)) (node (lf 14027432133) (lf 107763951239216) (lf 14027432133) (lf 14027432133)) (lf 202317723697200)) (node (node (lf 85232590831888008332066826) (lf 1135032463510175844) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134153036538020) (lf 7674737324360576057356) (lf 134153036538020) (lf 134153036538020)) (lf 1540282755446259734) (lf 114852565098911132447113276)) (node (node (lf 8191075032088930599054) (lf 116561655005256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399665309) (lf 1261594) (lf 103916399665309) (lf 103916399665309)) (lf 69825498701855) (lf 3408153))) (node (node (node (lf 1597603) (lf 3342685) (lf 1597603) (lf 1597603)) (node (lf 31339370061833) (lf 1080958476622889004) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 8191147090228696973344) (lf 1630279) (lf 1630279)) (lf 16174882985)) (node (node (lf 9961593097067773902854) (lf 15033983072) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 34637904994319) (lf 8707854069482969071624) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302181903) (lf 8117504248913009967172) (lf 5302181903) (lf 5302181903)) (lf 2056437)) (node (node (lf 51131384569883) (lf 131951865233436) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639449) (lf 103363622961166) (lf 3825639449) (lf 3825639449)) (lf 1008923978503880856) (lf 210015244730430)) (node (node (lf 10625756967207516225560) (lf 138552827412566) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564735) (lf 122056797306916) (lf 1564735) (lf 1564735)) (lf 53332690051153) (lf 3375401))) (node (node (node (lf 1006706695) (lf 3457383) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222793) (lf 8707502788712033533960) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453641) (lf 7231916400593078714404) (lf 44535120453641) (lf 44535120453641)) (lf 1941613)) (node (node (lf 5838675991) (lf 878300894926897196) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446959) (lf 108861046964236) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322191048) (lf 129756331606096) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980549861)) (node (node (lf 846764701413228684) (lf 116559507521576) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414197357364871227) (lf 7305649321597894688782) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 14832853147) (lf 16175079617)) (node (node (lf 1351843) (lf 6862963500321660567580) (lf 1351843) (lf 1351843)) (node (lf 12819325087) (lf 108864805060676) (lf 12819325087) (lf 12819325087)) (lf 15101206689) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 8117261021547782684680) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646729) (lf 108862657576996) (lf 1646729) (lf 1646729)) (lf 139104396091627)) (node (node (lf 1261025489527685128) (lf 107214464286772) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8855301943827497320616) (lf 7231862344203410636812) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 51132995625029) (lf 8255266875)) (node (node (lf 52231030431759) (lf 109962840309806) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860061) (lf 108861181181966) (lf 68723570860061) (lf 68723570860061)) (lf 12839366271999406669852) (lf 3260681)) (node (node (lf 99517145063587) (lf 837755300651417628) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691421873) (lf 1802332) (lf 106115691421873) (lf 106115691421873)) (lf 13134604257418382426148) (lf 3227973)))) (node (node (node (node (lf 548871) (lf 3490133) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 8855301933377975222302) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 108861986488346) (lf 1728707) (lf 1728707)) (lf 196819494387750)) (node (node (lf 1206980094170578948) (lf 13087473688) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318390243469) (lf 7305757404690416893960) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738501) (lf 8191345257408394657840) (lf 14832738501) (lf 14832738501)) (lf 16175177937)) (node (node (lf 120409073901723) (lf 139651063988344) (lf 120409073901723) (lf 120409073901723)) (node (lf 516135) (lf 8707800028486463782924) (lf 516135) (lf 516135)) (lf 14967038151) (lf 16980598973)) (node (node (lf 8191210140077751713934) (lf 126457259802696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 107762877497376) (lf 106115557138605) (lf 106115557138605)) (lf 105785658228184424664121374) (lf 3195163))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218129416) (lf 76974940848136) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 98531217785703672605851654) (lf 103364830920736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 126459139653800)) (node (node (lf 113260302033030) (lf 16107044931) (lf 113260302033030) (lf 113260302033030)) (node (lf 12819243183) (lf 129751499767816) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 120959433146436) (lf 14966972615) (lf 14966972615)) (lf 2056403)) (node (node (lf 51131384569869) (lf 92369580261406) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120705081) (lf 120955809267726) (lf 8120705081) (lf 8120705081)) (lf 123159531028632) (lf 17114816703)) (node (node (lf 106113677910169) (lf 15033368672) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 107763951239216) (lf 8523358271) (lf 8523358271)) (lf 1585320401457348688) (lf 3506473))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 6789194545579406164104) (lf 90169080578056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 96768029491236) (lf 110514274869385) (lf 110514274869385)) (lf 68726792478821)) (node (node (lf 10268893331) (lf 963877534184423468) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446953) (lf 129751768203276) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898653896) (lf 129757271130206) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16443547829)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 8707601871202370748430) (lf 105016045559963) (lf 105016045559963)) (lf 14698569883) (lf 139654084690112)) (node (node (lf 1351717) (lf 8855211860285916020764) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 129755526299716) (lf 17114325151) (lf 17114325151)) (lf 7181475939) (lf 3522875))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 6051252706886319079432) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328519692063621130) (lf 8707854084876131860516) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 139104396091565)) (node (node (lf 88520954929289) (lf 1008913531397734458) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564863656) (lf 90169349013516) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14832804051) (lf 16980598971)) (node (node (lf 122606352326811) (lf 11677925422) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311917) (lf 8707854072781503954958) (lf 68723839311917) (lf 68723839311917)) (lf 139103322218709) (lf 3244301)) (node (node (lf 125906229469349) (lf 9298113862040845713436) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575585) (lf 6936696432321592819738) (lf 12953575585) (lf 12953575585)) (lf 15369789605) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 7822257249148155150376) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 122056126218266) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16175128805)) (node (node (lf 94568470126724) (lf 13087637548) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304007577741) (lf 8117450172732132589576) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 122057602613296) (lf 14832738445) (lf 14832738445)) (lf 1974449)) (node (node (lf 981886983818403986) (lf 94568469331996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515671) (lf 120955675049996) (lf 1515671) (lf 1515671)) (lf 14430150809) (lf 16980549821)) (node (node (lf 53328528793629) (lf 123159530176596) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472877) (lf 129753110380576) (lf 139101174472877) (lf 139101174472877)) (lf 140202699579551) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 11879653543) (lf 8117197971152999383048) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093634) (lf 108862389141536) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7315742819)) (node (node (lf 1812127763) (lf 17047249022) (lf 1812127763) (lf 1812127763)) (node (lf 11745419407) (lf 8707502790911056789516) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 8117504250012521594950) (lf 1712209) (lf 1712209)) (lf 8121131109)) (node (node (lf 121506840682651) (lf 131951999451166) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526453) (lf 6051225688587089690638) (lf 12953526453) (lf 12953526453)) (lf 8255152219) (lf 17114833121)) (node (node (lf 1008894837821505688) (lf 138553766936676) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228243487) (lf 1441840) (lf 4228243487) (lf 4228243487)) (lf 15101321437) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 15772115117) (lf 108860778528776) (lf 15772115117) (lf 15772115117)) (node (lf 1646791) (lf 103365099356196) (lf 1646791) (lf 1646791)) (lf 62129722662957)) (node (node (lf 10671546515) (lf 1144021519279570988) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333661736) (lf 8117261023746805940236) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 5704933395) (lf 25233924152)) (node (node (lf 52229017165847) (lf 116559775957036) (lf 52229017165847) (lf 52229017165847)) (node (lf 16845856923) (lf 8707655914397899292686) (lf 16845856923) (lf 16845856923)) (lf 68725987057755) (lf 3252619)) (node (node (lf 29140078370853) (lf 6862972507520915324956) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222010401) (lf 122059079008326) (lf 35738222010401) (lf 35738222010401)) (lf 15504007331) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723149) (lf 87970057289736) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925325) (lf 129753378816036) (lf 1925325) (lf 1925325)) (lf 9298240007368016167084)) (node (node (lf 10805780617) (lf 1144021520219095098) (lf 10805780617) (lf 10805780617)) (node (lf 1387172460663054372) (lf 8117360102938608271372) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 16443416773) (lf 16846119099)) (node (node (lf 122608365609119) (lf 123157785346106) (lf 122608365609119) (lf 122608365609119)) (node (lf 95507501207548606221221916) (lf 87971265249306) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9298167940976811344028) (lf 3162383)) (node (node (lf 8412526040113757855906) (lf 1026906485001322524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557105825) (lf 8117306067439661121562) (lf 106115557105825) (lf 106115557105825)) (lf 16443613413) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 8265105209906579554348) (lf 26940786663433) (lf 26940786663433)) (node (lf 7822338331541218279556) (lf 90170691190816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175128745)) (node (node (lf 918828892453707908) (lf 13087801408) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304812884109) (lf 8707754990291166740488) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 8117459208518689669180) (lf 5436465223) (lf 5436465223)) (lf 1007715)) (node (node (lf 33537319477275) (lf 116558702215196) (lf 33537319477275) (lf 33537319477275)) (node (lf 104465954029718) (lf 84671925010446) (lf 104465954029718) (lf 104465954029718)) (lf 15101239449) (lf 139104664527069)) (node (node (lf 53330676293661) (lf 138552693194836) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084401006900703232156) (lf 107763145932836) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9371954918371161129118) (lf 3359011))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 11879653541) (lf 6051171642093026263048) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 120957017227296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846266603)) (node (node (lf 14161207443) (lf 1135014319085289502) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 90169349013516) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513271052884099144) (lf 120959567364166) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8389566549)) (node (node (lf 103914654638221) (lf 95668786282536) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526425) (lf 87970459942926) (lf 12953526425) (lf 12953526425)) (lf 104576584825608357357961242) (lf 17114603713)) (node (node (lf 1008911880453062808) (lf 6346391615862070296604) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575599) (lf 120958896275516) (lf 12953575599) (lf 12953575599)) (lf 1843421) (lf 3506485))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 128655344107682) (lf 129751499767816) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490495625) (lf 107763145932836) (lf 13490495625) (lf 13490495625)) (lf 13429734148749317144620)) (node (node (lf 14429642887) (lf 878307492533633076) (lf 14429642887) (lf 14429642887)) (node (lf 132503030849705) (lf 8191075021639542636556) (lf 132503030849705) (lf 132503030849705)) (lf 14698602707) (lf 8389615707)) (node (node (lf 17044242358287) (lf 11543707692) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738222026797) (lf 7305793436785970806798) (lf 35738222026797) (lf 35738222026797)) (lf 53332555767837) (lf 3383707)) (node (node (lf 88255274414894044227608610) (lf 7822257242551085383708) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806208975238779568160) (lf 122059750096976) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 55531981545509) (lf 3522881))) (node (node (node (lf 900812293645844612) (lf 3416479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906250925) (lf 8117306057544056471560) (lf 15906250925) (lf 15906250925)) (node (lf 1794243) (lf 7674728336952530599984) (lf 1794243) (lf 1794243)) (lf 9298240007367613317292)) (node (node (lf 1269787) (lf 1035951072684589152) (lf 1269787) (lf 1269787)) (node (lf 103366442524836) (lf 8117414146134136815628) (lf 103366442524836) (lf 103366442524836)) (lf 52232641470535) (lf 14020088513050675347548)) (node (node (lf 122606218076303) (lf 12483231802) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 107762474844186) (lf 106115557187757) (lf 106115557187757)) (lf 1826911) (lf 3326223)) (node (node (lf 8412526040113757855876) (lf 1134992876326813724) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953526449) (lf 7231970438291049119770) (lf 12953526449) (lf 12953526449)) (lf 16443547813) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 11342766243) (lf 8264916051025648255006) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 107762474844186) (lf 581699) (lf 581699)) (lf 134705543946405)) (node (node (lf 122891) (lf 3441023) (lf 122891) (lf 122891)) (node (lf 15906349229) (lf 8117360100739585015816) (lf 15906349229) (lf 15906349229)) (node (lf 14832771277) (lf 8707755012281399296048) (lf 14832771277) (lf 14832771277)) (lf 202317723467824)) (node (node (lf 85232590957989897477251082) (lf 1144039662764933220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516153) (lf 8117459182130410602508) (lf 516153) (lf 516153)) (lf 14967038163) (lf 14020088509751603462204)) (node (node (lf 8191210140627843104918) (lf 117661166649416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 90170691190816) (lf 139100906021045) (lf 139100906021045)) (lf 69825364418591) (lf 3490073))) (node (node (node (lf 873787397950718084) (lf 3162463) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724719606218145828) (lf 954865383637680186) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 56630687899719) (lf 8707655924293503942688) (lf 56630687899719) (lf 56630687899719)) (lf 131956832239816)) (node (node (lf 9961593105863866925062) (lf 15302418532) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11142112670088899641358) (lf 120955406614536) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989263) (lf 114362363281476) (lf 6375989263) (lf 6375989263)) (lf 2007267)) (node (node (lf 33537319477261) (lf 10469965852) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639541) (lf 107761669537806) (lf 8120639541) (lf 8120639541)) (lf 123159665344664) (lf 210015244501054)) (node (node (lf 10625756967207516209176) (lf 125359358771296) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 129753378816036) (lf 4362592315) (lf 4362592315)) (lf 53332690051105) (lf 3408169))) (node (node (node (lf 4764803079) (lf 3506535) (lf 4764803079) (lf 4764803079)) (node (lf 12416589993) (lf 78074452492296) (lf 12416589993) (lf 12416589993)) (node (lf 44535120437257) (lf 7305703376888051138596) (lf 44535120437257) (lf 44535120437257)) (lf 62129722712165)) (node (node (lf 2080563219) (lf 878304193461829676) (lf 2080563219) (lf 2080563219)) (node (lf 35737416605737) (lf 114358605185036) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080978823360118984) (lf 8707863122861712195676) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980549845)) (node (node (lf 990895282853224602) (lf 123156577386536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11585104751533025091610) (lf 7674584203072756809742) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14967070931) (lf 139654890127584)) (node (node (lf 15235063971) (lf 7822194192156302082076) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 114362363281476) (lf 17114325179) (lf 17114325179)) (lf 1843361) (lf 3522871))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 8191047997842755108872) (lf 59926672416805) (lf 59926672416805)) (node (lf 745551) (lf 8707800041680603316260) (lf 745551) (lf 745551)) (lf 139104127639781)) (node (node (lf 1261038684137005078) (lf 1144021519816441908) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1080961229026328744) (lf 7674584201973245181964) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 64327672045637) (lf 17114833147)) (node (node (lf 86441664369572614550798358) (lf 116559910174766) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221977645) (lf 8117504219226196017166) (lf 35738221977645) (lf 35738221977645)) (lf 12839492374438441861148) (lf 3326217)) (node (node (lf 125906229436579) (lf 9297996768450533867548) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421857) (lf 129757271130206) (lf 106115691421857) (lf 106115691421857)) (lf 13134604253569890156580) (lf 3260741)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 954849990474891294) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 8191345245313766752282) (lf 1859779) (lf 1859779)) (lf 15504007367)) (node (node (lf 1206988890263601156) (lf 13087506460) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304007577765) (lf 8117414143935113560072) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 8707854091473201627184) (lf 15906480325) (lf 15906480325)) (lf 16175177905)) (node (node (lf 837756402579759250) (lf 85772107743256) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396149973103722518) (lf 114358605185036) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14430036119) (lf 139105067180253)) (node (node (lf 1318945) (lf 131954818023496) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 108862389141536) (lf 106115557138589) (lf 106115557138589)) (lf 123710025195679) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 7231754255613330292744) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217821732469624815622) (lf 8707745996286051516448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131956832010408)) (node (node (lf 113261375774854) (lf 16107724912) (lf 113261375774854) (lf 113261375774854)) (node (lf 11879702671) (lf 78074720927756) (lf 11879702671) (lf 11879702671)) (node (lf 13893165199) (lf 8707863109667572662340) (lf 13893165199) (lf 13893165199)) (lf 137455329886418)) (node (node (lf 10478164998020239958042) (lf 102265185058846) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 3825541145) (lf 122055320911886) (lf 3825541145) (lf 3825541145)) (lf 1794139) (lf 17114587327)) (node (node (lf 106113677893785) (lf 138553498501216) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341807) (lf 108863462883376) (lf 4228341807) (lf 4228341807)) (lf 1585320401457348640) (lf 3359023))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 12550791341) (lf 96766150443016) (lf 12550791341) (lf 12550791341)) (node (lf 14027399367) (lf 7305757420083579682852) (lf 14027399367) (lf 14027399367)) (lf 59930565189677)) (node (node (lf 10671562903) (lf 1008913530458210348) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 1146892) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1728595) (lf 16443416757)) (node (node (lf 18144022454287) (lf 98967589650476) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107355) (lf 90169483231246) (lf 12685107355) (lf 12685107355)) (lf 16846119067) (lf 138554573062336)) (node (node (lf 24741763391523) (lf 774704905868115996) (lf 24741763391523) (lf 24741763391523)) (node (lf 1581121) (lf 1605700) (lf 1581121) (lf 1581121)) (lf 7181492323) (lf 3195197))) (node (node (node (lf 9740205152082650513412) (lf 3473785) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538124849165) (lf 6936696422425988169736) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695949) (lf 120957285662756) (lf 1695949) (lf 1695949)) (lf 139104127590605)) (node (node (lf 10805780631) (lf 1026927929907249210) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 6936768482219049484300) (lf 1482805) (lf 1482805)) (lf 14295916741) (lf 17114816747)) (node (node (lf 88521357582479) (lf 138550143057966) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 120955809267726) (lf 68723570810925) (lf 68723570810925)) (lf 139103053717661) (lf 3260685)) (node (node (lf 125906229502117) (lf 8855446047466539712540) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 8117288053041151606810) (lf 106115557171377) (lf 106115557171377)) (lf 130307497681093) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 8855337969871575646252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 129752707727386) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15504023753)) (node (node (lf 112160656171140) (lf 13087653934) (lf 112160656171140) (lf 112160656171140)) (node (lf 103915460010125) (lf 8707745983091911983112) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 129754184122416) (lf 15906480269) (lf 15906480269)) (lf 16174948529)) (node (node (lf 981886983952621714) (lf 95667980976156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 8707863078881247084556) (lf 1564839) (lf 1564839)) (lf 15101255833) (lf 16980484317)) (node (node (lf 53328528793625) (lf 125358553464916) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971885) (lf 1310752) (lf 139100905971885) (lf 139100905971885)) (lf 9371954918371161194702) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 76974940848136) (lf 11342766217) (lf 11342766217)) (node (lf 7896134315035445444742) (lf 8117504229121800667168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8255283307)) (node (node (lf 5570256915) (lf 878304192119652376) (lf 5570256915) (lf 5570256915)) (node (lf 12819226767) (lf 78074720927756) (lf 12819226767) (lf 12819226767)) (node (lf 62128917192777) (lf 8707800060372300988486) (lf 62128917192777) (lf 62128917192777)) (lf 8121131093)) (node (node (lf 103914386186381) (lf 10604183582) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 6493947546356924235790) (lf 12416622761) (lf 12416622761)) (lf 6241869851) (lf 17114833089)) (node (node (lf 8265006124671624773784) (lf 16107110512) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341871) (lf 107764756545596) (lf 8523341871) (lf 8523341871)) (lf 15101321425) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 102266259734690) (lf 114358336749576) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490512009) (lf 7305793448880598712356) (lf 13490512009) (lf 13490512009)) (lf 68727060930605)) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 84671790792716) (lf 97318524526761) (lf 97318524526761)) (lf 5839151123) (lf 2056315)) (node (node (lf 34636831121423) (lf 123156845821996) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126004373065261210) (lf 96766553096206) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 53332555816989) (lf 3326211)) (node (node (lf 55528357437477) (lf 7379481341585722294300) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221944865) (lf 129755660517446) (lf 35738221944865) (lf 35738221944865)) (lf 8634112179769926238370) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686309) (lf 6936714436824497684488) (lf 11879686309) (lf 11879686309)) (node (lf 1695939) (lf 8707709976285125509168) (lf 1695939) (lf 1695939)) (lf 8855504637150434525356)) (node (node (lf 12416458905) (lf 1026937276360065108) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 8191147079233580695564) (lf 103916265447589) (lf 103916265447589)) (lf 134705007206597) (lf 9372081034554964132026)) (node (node (lf 87421577519247) (lf 125356808634426) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899919687724) (lf 90170288537626) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 9298167940976811278492) (lf 3211535)) (node (node (lf 8412490009117514285188) (lf 9298185919634883772444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559217) (lf 90170288537626) (lf 12953559217) (lf 12953559217)) (lf 15906676933) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 9371909854331165917228) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 7231916398394055458848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175112393)) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 108860778528776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 108864268189756) (lf 6376005711) (lf 6376005711)) (lf 1007699)) (node (node (lf 51129505521691) (lf 117658213859356) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 87970459942926) (lf 1515577) (lf 1515577)) (lf 14295834777) (lf 139104127525053)) (node (node (lf 10625756950164884652056) (lf 123159664394326) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 108862657576996) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9371954918370892693662) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 6493893499862860808200) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 122056528871456) (lf 1646665) (lf 1646665)) (lf 1941739)) (node (node (lf 14161240211) (lf 878296496611885096) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 96766418878476) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756686) (lf 8707863110767084290118) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389566517)) (node (node (lf 121506840682637) (lf 102265856147496) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416524441) (lf 6493992582353198022670) (lf 12416524441) (lf 12416524441)) (lf 14967087323) (lf 16980517089)) (node (node (lf 1335331) (lf 9297870667660967264284) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 122058407919676) (lf 12953575583) (lf 12953575583)) (lf 15101304993) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (node (lf 128655344124066) (lf 1114120) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490495625) (lf 7674737337554715590692) (lf 13490495625) (lf 13490495625)) (lf 13429788193594314407980)) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 87970325725196) (lf 106114751766697) (lf 106114751766697)) (lf 14430134419) (lf 8389615675)) (node (node (lf 34636696870927) (lf 138550008840236) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311931) (lf 8707745986390446866446) (lf 68723839311931) (lf 68723839311931)) (lf 68725987057693) (lf 3178761)) (node (node (lf 88255274378863047984037892) (lf 8264979100320919928860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779502624) (lf 129756331606096) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 64328745918533) (lf 3547567))) (node (node (node (lf 7379454317793297612932) (lf 3441021) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992677) (lf 8191093033839028895752) (lf 12684992677) (lf 12684992677)) (node (lf 1925315) (lf 8117450194722365145136) (lf 1925315) (lf 1925315)) (lf 1974385)) (node (node (lf 17044376608787) (lf 123158389522528) (lf 17044376608787) (lf 17044376608787)) (node (lf 1098981675520925860) (lf 8707709956493916209164) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 52232641372183) (lf 14020088513050675347516)) (node (node (lf 122606218043535) (lf 138550948364346) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 114359544709146) (lf 106115557187741) (lf 106115557187741)) (lf 53332690034719) (lf 3391763)) (node (node (lf 1368103) (lf 9372080982320913285148) (lf 1368103) (lf 1368103)) (node (lf 12953526433) (lf 8117414153830718210074) (lf 12953526433) (lf 12953526433)) (lf 15369543845) (lf 3244369))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 8855211861385427648542) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 8191246166121964421146) (lf 1614019) (lf 1614019)) (lf 9003074083391570215076)) (node (node (lf 221195) (lf 3473791) (lf 221195) (lf 221195)) (node (lf 15906218125) (lf 8707655911099364409352) (lf 15906218125) (lf 15906218125)) (node (lf 15906513101) (lf 108863462883376) (lf 15906513101) (lf 15906513101)) (lf 1657386792527724592)) (node (node (lf 102815008792731) (lf 1135033563021803622) (lf 102815008792731) (lf 102815008792731)) (node (lf 466983) (lf 8707754992490189996044) (lf 466983) (lf 466983)) (lf 14430134471) (lf 16980599021)) (node (node (lf 8191210140627843104910) (lf 123158724870216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399599773) (lf 96767761055776) (lf 103916399599773) (lf 103916399599773)) (lf 105785658228184424664186958) (lf 3522841))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (node (lf 10920688686960707141640) (lf 900825486644019264) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 98531217821735768226848834) (lf 96767761055776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 131956832239784)) (node (node (lf 9961593105864873598986) (lf 15436636262) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1360121175547961382) (lf 8707863076682223829000) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14027448519) (lf 8191345268403510935620) (lf 14027448519) (lf 14027448519)) (lf 2007251)) (node (node (lf 51129505521677) (lf 138548935098396) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543145) (lf 108861181181966) (lf 4362543145) (lf 4362543145)) (lf 117661972889752) (lf 1720444884831944766)) (node (node (lf 88521357631641) (lf 126458870415456) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 1343524) (lf 4362592303) (lf 4362592303)) (lf 53332689952801) (lf 3424553))) (node (node (node (lf 1543626759) (lf 3539303) (lf 1543626759) (lf 1543626759)) (node (lf 11879653513) (lf 84671522357256) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 8117360116132747804708) (lf 13490512069) (lf 13490512069)) (lf 68727060930667)) (node (node (lf 5838659603) (lf 878307491996762156) (lf 5838659603) (lf 5838659603)) (node (lf 62125695672361) (lf 120955675049996) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670284) (lf 122060555403356) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16980549813)) (node (node (lf 990895282651873420) (lf 131952670539816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1414197357230645274) (lf 8117306060842591354894) (lf 1414197357230645274) (lf 1414197357230645274)) (lf 16846151899) (lf 139654890127552)) (node (node (lf 1368227) (lf 8264916049926136627228) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 120959433146436) (lf 12819226783) (lf 12819226783)) (lf 15101206689) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350157) (lf 8707556831907562078216) (lf 33538393350157) (lf 33538393350157)) (node (lf 876623) (lf 114360215797796) (lf 876623) (lf 876623)) (lf 130307900350637)) (node (node (lf 1261038683667218440) (lf 878307492936286266) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1080969475564880044) (lf 8117306059743079727116) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12544308438262509879364) (lf 16980599019)) (node (node (lf 88521357615247) (lf 123156980039726) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977629) (lf 114358739402766) (lf 35738221977629) (lf 35738221977629)) (lf 12839492372788973043740) (lf 3178765)) (node (node (lf 99517413531813) (lf 9371846795140289593372) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575613) (lf 1818718) (lf 12953575613) (lf 12953575613)) (lf 15906676963) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 8855446048566051340318) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 8707854079378573721626) (lf 1613893) (lf 1613893)) (lf 15503777959)) (node (node (lf 1206988891270258698) (lf 13087522846) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511117) (lf 103363220307976) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 120958090969136) (lf 13758931085) (lf 13758931085)) (lf 132507057660081)) (node (node (lf 981871590655615122) (lf 123155503644696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 8191345237617185357836) (lf 1564857) (lf 1564857)) (lf 999917328870719638) (lf 16980549869)) (node (node (lf 18144022470681) (lf 13422755912) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472885) (lf 114359947362336) (lf 139101174472885) (lf 139101174472885)) (lf 140202699612319) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 7305541231908302716936) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768159698950) (lf 107762877497376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131956697792680)) (node (node (lf 113261375897743) (lf 1597560) (lf 113261375897743) (lf 113261375897743)) (node (lf 97318524477583) (lf 7305550241306580729868) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 122058944790596) (lf 14966972559) (lf 14966972559)) (lf 2007157)) (node (node (lf 88521223397517) (lf 109961766567966) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 129751902421006) (lf 8120639529) (lf 8120639529)) (lf 6376104027) (lf 140204511576254)) (node (node (lf 123708011454621) (lf 139653010145376) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341791) (lf 120958090969136) (lf 4228341791) (lf 4228341791)) (lf 1585320401323032608) (lf 3440943))) (node (node (node (lf 4765048839) (lf 3260781) (lf 4765048839) (lf 4765048839)) (node (lf 15772016813) (lf 103363220307976) (lf 15772016813) (lf 15772016813)) (node (lf 14027399367) (lf 8117414159328276348964) (lf 14027399367) (lf 14027399367)) (lf 68726792478765)) (node (node (lf 10268893319) (lf 1026927928967725100) (lf 10268893319) (lf 10268893319)) (node (lf 11216124826914795126824) (lf 5903651734897633214476) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 5839167571) (lf 25233924212)) (node (node (lf 52229017165851) (lf 102266124582956) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845873339) (lf 8117360104038119899150) (lf 16845873339) (lf 16845873339)) (lf 1810525) (lf 3162371)) (node (node (lf 55528088969251) (lf 9297933718055750565916) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356162593) (lf 114362497499206) (lf 35738356162593) (lf 35738356162593)) (lf 15504023779) (lf 3277117))) (node (node (node (lf 9740205152083657170950) (lf 3506553) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59927477723173) (lf 7305631303900850290696) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679555) (lf 8707863092075386617892) (lf 1679555) (lf 1679555)) (lf 139104127590573)) (node (node (lf 10268893321) (lf 107214866939962) (lf 10268893321) (lf 10268893321)) (node (lf 11363716799950966136868) (lf 7231916387398939181068) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14832804037) (lf 17114816731)) (node (node (lf 105014166282383) (lf 109963645616186) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 122055320911886) (lf 68723570810909) (lf 68723570810909)) (lf 9298167940976811344076) (lf 3293453)) (node (node (lf 125906229436549) (lf 9298167905236374257692) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171361) (lf 7231862351899992031258) (lf 106115557171361) (lf 106115557171361)) (lf 130307497681061) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 8265096202707324796972) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 6936714450018637217824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15504023721)) (node (node (lf 112161729912964) (lf 13087703092) (lf 112161729912964) (lf 112161729912964)) (node (lf 130304812884133) (lf 107761266884616) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 7305793462074738245692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007733)) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 122055186694156) (lf 1564823) (lf 1564823)) (lf 14430052505) (lf 16980484285)) (node (node (lf 53330676293663) (lf 131955623329876) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971869) (lf 96768029491236) (lf 139100905971869) (lf 139100905971869)) (lf 8265145767599913156766) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 78074452492296) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 8191345248612301635616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1630370142566047842)) (node (node (lf 1234031379621265427) (lf 878296495806578716) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 855780697969049742) (lf 84671790792716) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12396716473473078771784) (lf 114362497499206) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8121131061)) (node (node (lf 121506572230797) (lf 138549069316126) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 7231817309306648477710) (lf 12416622745) (lf 12416622745)) (lf 6376087579) (lf 17114734817)) (node (node (lf 1008911880453079196) (lf 16912449656) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341855) (lf 108864268189756) (lf 8523341855) (lf 8523341855)) (lf 1843423) (lf 3309873))) (node (node (node (lf 13355786375) (lf 3441009) (lf 13355786375) (lf 13355786375)) (node (lf 128654538801314) (lf 120955406614536) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490512009) (lf 8117450188125295378468) (lf 13490512009) (lf 13490512009)) (lf 68726792429613)) (node (node (lf 10671546503) (lf 1135014320159031342) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783085) (lf 6936696424625011425292) (lf 106114751783085) (lf 106114751783085)) (lf 14430150867) (lf 8523849851)) (node (node (lf 52229017165839) (lf 125355869110316) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 7231970431693979353102) (lf 1548349) (lf 1548349)) (lf 51133398294557) (lf 3514795)) (node (node (lf 55528894308389) (lf 9297942725255005323292) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953509409) (lf 1622086) (lf 35737953509409) (lf 35737953509409)) (lf 1876069) (lf 3408193))) (node (node (node (lf 756688309476966532) (lf 3375485) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12685025453) (lf 7305649318299359805448) (lf 12685025453) (lf 12685025453)) (node (lf 1794255) (lf 103365904662576) (lf 1794255) (lf 1794255)) (lf 9298240007368015970476)) (node (node (lf 12416393353) (lf 1135024766928781398) (lf 12416393353) (lf 12416393353)) (node (lf 134702859493557) (lf 8707655913298387664908) (lf 134702859493557) (lf 134702859493557)) (lf 1098999269653364932) (lf 2072701)) (node (node (lf 122606218076311) (lf 126456320278586) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714816837451367415836) (lf 96767358402586) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 9298154428528259072156) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 9371972895929856196636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559201) (lf 8707655920994969059354) (lf 12953559201) (lf 12953559201)) (lf 15906676901) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 9298167914032467279916) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 7674638256163890004000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175112361)) (node (node (lf 25840603750407) (lf 14228676692) (lf 25840603750407) (lf 25840603750407)) (node (lf 1433647) (lf 8707800026287440527368) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 120958896275516) (lf 5436465167) (lf 5436465167)) (lf 811091)) (node (node (lf 33537051025421) (lf 123155772080156) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 90169483231246) (lf 4362543157) (lf 4362543157)) (lf 15101141145) (lf 9335178535360133824700)) (node (node (lf 87046201075363972919820312) (lf 125358687682646) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298023808194401632412) (lf 114360215797796) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9371950412022486253726) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 12416524453) (lf 7305550239107557474312) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 129753110380576) (lf 44535120453701) (lf 44535120453701)) (lf 1925347)) (node (node (lf 115459056910483) (lf 878300894658461736) (lf 115459056910483) (lf 115459056910483)) (node (lf 35737416622121) (lf 103363488743436) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271053890756680) (lf 122059079008326) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 7852564565)) (node (node (lf 121508719763613) (lf 105564391079976) (lf 121508719763613) (lf 121508719763613)) (node (lf 864792845361676440) (lf 6936714440123032567822) (lf 864792845361676440) (lf 864792845361676440)) (lf 14832853203) (lf 16980517057)) (node (node (lf 1306097770557636643) (lf 7379454319987958022172) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 17114341567) (lf 129754989428796) (lf 17114341567) (lf 17114341567)) (lf 15101304993) (lf 3408183))) (node (node (node (lf 13355901063) (lf 3391859) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 5903651732698609958920) (lf 1417261) (lf 1417261)) (node (lf 1712329) (lf 8117459195324550135844) (lf 1712329) (lf 1712329)) (lf 13429788191944845590572)) (node (node (lf 18143619768329) (lf 1026927929504596020) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 6493992581253686394892) (lf 132503030833321) (lf 132503030833321)) (lf 8043744303020015894674) (lf 8523833451)) (node (node (lf 52228882915343) (lf 102266258800686) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860085) (lf 107761669537806) (lf 68723570860085) (lf 68723570860085)) (lf 68725718556701) (lf 3211529)) (node (node (lf 88255274414894044026257412) (lf 8412553052910864777244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238511067168) (lf 1704016) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 59930162274341) (lf 3178821))) (node (node (node (lf 900812294652502150) (lf 3539325) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611185293) (lf 8707601867903835865096) (lf 11611185293) (lf 11611185293)) (node (lf 1925339) (lf 8191237171017337569328) (lf 1925339) (lf 1925339)) (lf 62129722499121)) (node (node (lf 32437673631771) (lf 1135030264486920288) (lf 32437673631771) (lf 32437673631771)) (node (lf 134153036562613) (lf 103363488743436) (lf 134153036562613) (lf 134153036562613)) (lf 1540282755446358038) (lf 14020088513050675216444)) (node (node (lf 122608365592719) (lf 139650460008506) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 120956614574106) (lf 139101174472891) (lf 139101174472891)) (lf 69825498701911) (lf 3522835)) (node (node (lf 3154452519) (lf 7822176178857304195102) (lf 3154452519) (lf 3154452519)) (node (lf 12953460897) (lf 103364428267546) (lf 12953460897) (lf 12953460897)) (lf 134706081079493) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p27592 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x122c22e80391afd2b465f58ad715a2047457d4beb97d604640938bfc97d730a40908bea9c732bfc64f8127185538de3af876990ea1da271ac40b090138ce203803f083938c637c865c9c5b0ad418d4bed877a38b40c44ad387860d52567cacf024a046c0948ad2959f2fb40958123159d2fb656c811f17d938be09281291625213e23384650df2213a716c313080138ae1ea82d09c5319043564e2784fe38960e1825a908321ac4204e2389422f6a710c4d70d59387e2d88574909f213c32e485f90be1a82429c85317ad387600d81f49c371d0c4e5485389362f7a3b1c8530ec538662b1884b903a1fea038c84b10ea1fea037c071000201ba70bc0dd0371385622f84c89c270c5c2004d6f8d2235ba708c7970349383e434882e902321ac4084e0d838607da705c40d0c7e1202704c6410c7e1ab2703c05101593816028803500f5380e2dd85748f331f4c3cc4e0187aa068222dc4070072116c20e4dff803609726a4cddd196d20166a488049bfb15240884dfb83920972352c6a50d521c7a6f2c03b1bc937e620686ac9bef09fc6984df5838609526f9c1c303e137b60978ded01291f3643a87cc9be30cec2004def9b6206e26f6c471021d37ae00981129bd311fc12e4dd98076070c6ec47cf90a61f3a3b8c7d30ee1379e27785709bcb09fc04d4de383421e5e42987969b5709746d58258903b21d440e4de18f820c326efc84110d622126eec49d197d213e4278ddb9a2615926ecc27f03e1375e02880aa9bab04a42b24dd3880e123c01e85fd08393746249813d0129373e014808c9b9b1edc4004dcb88ce36ba6e4c4730566071c12b4dc784d609cc63b4dc5838600926dec02900d936ee1a681109b5336a424d8bd68f1b214c3c64dab83860a726d4cdab1b5136d60e1825c9b5336a42458493160136a66da850b1b6a127c2d0847108de11b42cb8da9091e2ad4223805d086936a624f8da89b5736d46d5849f1b7636f26e1c03900f9370638587130d5936fe02b844b086d36f6237846d1b7a01742298d229b7b2d7c2458b6c9b77022424f85a1096611c4237846d0a9e16a424b850b088e165421984350e5a084c02e805f16760c6c07a85289b7309f46dbc1c303e936be6d7808c9b6b12745f34db38df209cc095865d0f3e023a410c851104136c61f583fd063536be3cf865c9b57123424e8dab195d1ede41487b69b5712346d5849b0a1632826d6c49d179136ae248848d093e1684238846d0b2e36a66558b5f0b5205c46174d7b806235ea6d3c0131b4b125404d4d0d892234326d1c16d02de0c6a6d0c2011999367e2d484be90a320a44284d9d891e026a2cec03f083d16662ce84770b31366e23c847f0b2d366601c845b083d365e36b87229b2b0cdc17f47738ee621cc3ae47f78fee11aa6c9c7e10ff536460188d8f811a12e46c6c7710fa6200a6aec08d0ed601b43b0c8630ec122066ae88809b1721d44254d8981fe0d126c3c8831101361629b815f0205360e6bc808c9b031dd43f0c8750fc135fe277841a9afb1e243b34d7b8116104c6bcc7710fa61fa26bbc31903011f6e3ed87dd10fd1f1e44187c69aeb04845bd4a5f8242297a6b9c119170535c62f386ac9a9b35341784d6f88be13026b6c0f300f135ae28585969ad303cc0da4d6789d61ab26a7c3251a9d203635a8ce50da235744064cf5844a0c3467a87a29acb1b1c1804d6390f620126b0c38f0666357e36382fe9abb220c4324d59865e35623d4c85b0f51356e3ec886990d621a26acc2291aaf1b446aac7a910b621b26a9c33305fd354619786b703a6353e36882ef1a9b1ee44334187879606020c1c183062e061a5bccb7902422eea3acc7590fb5352e409884390b6210a6a4c87b0f051f5e51787808f7b1f5c3dcc87b0f711d6e3ad87bd06191e9e43587a6907b220c41e4d4781ca0c3467a878090b3216c42c4d45824e2dca6a1c6e50d59350636583009a7f03cc03e4785824204645c847578eae1e1269ec6f10d590eb61d68d3b8dba0d0a69cc46300f534de41e88830f0134d60ea8224946320f444187a2945f220c4064a2d946228b421f8a2e9a6718f4698c1c304ad34be0e082149a5b150c0874d2b8d8a1c7a694c13d1a4f00f404a4d2587f60fa418d4d238a1610d2690c299092a00ec04b484d909a1f8e43187e299bb00f466e4437881210da68fc03d091e025a68ec28b012d346e0178263011a0b3c68cc76910ea1ed268bc0ab015a01ec03c80d9078e0cf46714753811a1dac3a987e3082934563b68d1390a6207a688c4030bbe1052687c4030bbe00cc20a4d0d8c7a1202685c2870ce91e8641487a09a130d2c0b4810c899700bc265808d81060232683c033043e1104682c04500d9340e04280a49a0309ec4a84cff855a02b267ec01b002a33ee123807a99f313fc350880f10f6217a3f5c8730fd533de3ce88750ebd33d644187bc99e70a7c33e82e499e308e403d4cef80960292676c24100f533ae3b38ce990e61dca075c0eb06351e2643987888f3f2144414876e899707743b588630f3d1326264846d0995339e2ac86bb0dfd20c6419883099cb133c27f4ce384160c6a670c3c50de20d5266fc6bf0ca6334a66ec48f0839336e1d4819707bd3366108861099af080c1534cd58a1e03442954cd38b92178a668c24504660c6a667c31f06b20f62666c5c90c15) (q (ReplayFast.packedGroup 6 0x141628284de9e5b012c251814d023233ae0518ceb011518ae27c842f0c1218aa737c1c31cdd3cae021806a9e533c2c0454f2784ae096c1038f2587820ada78fc4951e3d3c8e01e82871b393c8624a82990076026a78fc28701353c7624a829301313c6e30784389e33098c0464f178392175278ac5bd0e2a15d2789cf0919dd3c4612f8db69e1f1bac5694f0d811a3c2e6bc84149e131dd43b4808c8c7318ec31c86ac9e0f1c5433b4f058c7618e47574f039a921ab431d84809e03175c20a4eff880e12342404efd8a9a0d4c0894efb894a348a77cc21700d93bde13d86749de712347794edb894a3b6a0e2c1c50c1a175277ac01f03e93bce3018e329dbf098c10f8edf1bf53bc62fb823b0c5d3bbe2a0854306a93bb66e78e371b793bae31e827b04ad3ba600484ca9dcf152c3564ee58b92080430586bf1dc720fc3e885e29c6b1c6c3868d491c6a1ab2770c4910be6179c6a485750ae21c346b34edf9c6e373a76ec7e10ec23aae7558dce9db7057c0514ed9892a00d476bc287012d3b5626c85470d593b4e13d82470d1a0b92754c281038609047544ed1891a17d473e4ecf99d633ba766c63d04f63a8a74fc0391d3d3b2e2488ec98e2a19c2763c5c50e993b162e28ec38e9a1d2c760c6e50e5d3afe1e286f10e5d35c62f98d709d7b11b423c86749d771a2433a4eb98156016418d4eb786aa1bac34686769d6b03cc03b4eb3855a34ca758c33505fd3abe27684f30d5903c6297856281d703c40754ead8ee2022a755c031088237ec0ea84149d5300dc2fb81f49d4f1a342fb86749d4b0f041aa4ea3891a1a342fa86749d4300ec14580929d3f112c02b80789d3b171429546f38de62b4a74dc31b01af034c06b80249d3333a4051478d8f1a1de40514e97883a106c27686c90bd21ab274ac35517d53a4e14f8d029d23144c21a44338a1610ca70bc3cd1c2d3a3e73884149d1b00ec13f80929a4f123c6934e8b84f2347a744c5c50a513a1e07984630a553a1627c85209d071fcc41f4e818c1213e42174e7f895a017414f80b09cf30a7c7394e558a6a0412721c7cb1111197632e8e3d88d21592302c01504ad17c62f886050d5937163c485351b8a040a6f0c8191109377627085629b8b00343bf4d858052022a6bdc2ad05d135be02180a29a9f09ac6e74d238086340a68bc47904ad33d6256805d0161333e07985289853090403e488382be20cc003c007014521ee229843690f312b402e80aa90eb010c3b38ce91a0521ce02b84091b8921ae0148cf490c7014468b4861810635ea3a9c0310ea5217e24d8e4290b7126c71e48498d6e353a41cc2751cf120de2018e54906b17046b74833810e3612414c4ab1a45104e2018412882f100c20b441588061052217c405085d04060438100820b021c0824427880a109a216c405085910ae202842a8207021c08140a7810a029a050c0850141028e04280a2885310142144825874a333a045c0830115023e041808e8123020c04847dd9852126c6ee40b78fba02da3e5c7dd0f951ec63ee87b08f0f1f743c3481990d63782403c86b106d1f4e43588068eab1f4c3aa477b8fa61dea235c87508d5003e43a800e8f3b21d43ce481590662052405c83310151e3e419878e8feb216c41c47f390f6217a31bc87b0c6d1d4643d87508fdf21ec43c47d190f620d229dc8830a7506fe44181be8f5b220c3d647c390521f423dfc8630fdd1dfe439877e8e9f21cc3a7479b90e62092350c8610d4118de42486368a77206429d446b8fea11aa3bfc7f308d50c363e1830c8efb1efc18641bf8f3606fa05bc77f016d1d463be80b6801f1d4400747558eaa003a3a7c74f001d33be251808519dd39f601c841c9b33101c6cc4d97876a365a2cec4070b3910ee204843a8867102421944df8816137a20dc407083510e62048438886b102421a45d5881a175220cc407083110862038420883f101c20f441d880e107273dc4a91bad34ce1408d3299bb101c66e4e79855a059c05784791a6139de27085709ceb01742568cfe84a3007c12881129ce709d46984e718fc21d7a737c27503e939b6349874a9cd707c43658d529cd308ec0fa4e678b7a379a6a4c5411a91371601b8dc49ccb091c03b4de78916379a731c5d1004935ae2558d6a9cc311b423b85709cbf0abc18d4e5d81ba149272dc5e90bf21ab272cc275055a070c12a8d3108f2190456980ae9caf124c726408188c60202052c04b010a10143af87750fda01ac03680a3014a10a406183b303fe33d272ac03104e2177c3a94e538dd6096a0d9c0850ebe1dd403580a301ba052c0d94e4b80a6392a728c6090c51393e249813d1c9b09e404c4e438106390a725c055063533d66de806b065a33d23e0c6f70bae1982153c30d0f8221ac3d782a6946328c41124e49909a196a723c493027a391601a80949c7f10fc0188e3f0975390e0148e428ecb1f4c3b24e439c7e38f2694c48b1a51148e27c80dd0a4539060998d2c9c7f1fec3b4808a9c7b110c25d408181e6091c03fc07f0022020271dc407091613bc01f841a9c471be42b24dfb808a36f20fdc23f063507ce0fd801503e535fe361871e82eb05d418d4d498a7e1ab2614ce231a912ff6124831a8f8b0c343ee87c48f1721d43c54beb8c7e37ea40fc31b00b60acc05847638ec6207a57dc62f0c5a173c3084ad7880e) (ReplayFast.packedGroup 6 0x3f7e09b8fde9cbb13e472e50ad8cfa41b2855c50b08a61482854c53d09561652853c4450086127c3b3876b19d21d8468180a300da41dc06083b303fe42961968d46884300f42104fd19fa201aa4d3c44d134d428e022844100d5355e6ab8224a143133c274509f80ba12b421a509d8fa2219a84dc4470831426622284b89e7f004479f50978d2a18ba84ac4530c5d424e251902aa123127c25c508f82be35ba846c27f012d422e2458418a113246448d8411124126964c3899308222692843c493027a0262842c6b50da1420e2498141013542064aa84b512a141fe0e0847b006e015401245f18be200fc210506f80863f2c0364afda0de2bf283ecc5115ed41ee388874ca0f304fc1cf47b1805a3a3c83b40cf8f62211a065c0cf0196009283bc445005a01aa83ac031011941ce24f8d02a0e304fc38c8572a0df09ac62848838f1233a42528882a0db1da43fd84baa0d7179c6a44f2980623ca2834c0d50049419e3668d3d0e9131d63668300988309cc1388c4098a3314463a826d18913146133826318a12bf65708afd20cb098457450639a921c442788572a0c31c443648572a0bf010c050505d89e2352282dc49f014d416624f84ba95c309ac132826915c13dfe35b8f7ea0af1f1c43b505588c614a2829c0311b06104a828c49b0975413e015904d808601b27d5c47f08e2026c00a825a8ea7100c3a9485385a2214c3db8faaa09733a467750499c9601f2823c50f086310c429550458cfe12f274cc0431d321d9a821c4bf0cb610f42eb841ea08319243bf503f8296165a81ec05d105140ee0038102a07300d403c50378a5e127423550358ed61da43f187fb082612e427085a10ae51eb63d687a28af3012c21545738ae611c42bc503380623f4a818c07900f6081c7ae502f806a3dd2816c2ad07e60b9a815c04b085140a66c684bca04f00a40218d23014636f403583b301820aec0ff886aa04b10fc7da502388e611c41a690218226407e00f825aa03b0114214501b9b26104a80cc121202f00c40455015802200642a181370902044c129809a9eeb12547ba467b8d661b3a339c67308e619ea374c0671ab11b9e37386e90901404e1da8722a02310fc25c500f880e122c240500d880611143a9500b87720d52804c05d095a02b2803c6bb06520da4178500580ae10d428a8078a0070eac1ed5001872e36527ffc10715a53ff66ad83da9ff717142924ff988ce1ff425d4ff78cfe216a7f2c49f09763ef4681468b8d16121c2604fa1810a057c29b8fa1014534463b587690fc634447f284149cd300fc0e185fd1cd13fb601782710119396625c821901863fb241cc8391cb13fd67d6885a9fe70f2c3974faf8b763eba7f8c6f70add3fbe31886f70ced3fb62d18fea9a3b00ec68e4feb8d06215c7f4c84110223f9e305869f09fd3f267e481f49fcb01143af87ed00d601b4215832d1e8d1e9611287a50bc53f8e022802d08061d7c3f687fb00d610a425c80df0b4e066404588610ed63d143f186bf08293f7634685bd1fb93f8623f86749fbf150c2b84fdd87fe1c543a647a58fa21e927edc6d11ab60f627ecc4eb09e218e27ebcfd51b1a3ed27eac0291fa7049c0454fd19f6612e27e7c54302253f3607a80ed06353f2e74c875c9f9306f40074fc7895e05c40554fc582e206da7e1c7150b7e15d423f867083770ffc0dd4fc187fe0baa7dfce990ff13ef63bd88029f771dfc3fc4fb98ff233a46b74fb7829a028a7dac5a909713ece3b288029f63003c3bec7510ef93ebe38a856e9f5b1efc3fe4fab900212ea3cfc79f01193ea66c6808c9f4f14d423547b399d21eca7d2c01900f93e8e2a481889f431dec3fb4f9f805a128c2208d6f1b03360420a4f898d963e223d0c4150fce1fa43d0876503ba00240364f9d8dd60d5267bccf703b93e6e2fa845919b93b5e24a8ed69f33085c1724f9784f20ab404b80ad08e6006c12b4f6d8a8e3db27cac54709013e4e01985df082d3e4602584a301453e3e28684349f1b16dc2944f8b88c601fa7c4c1ed05f93b4622e8ed09f0f375c1e38e069f0b1154431c4ad00ae10dc43184349f07015c204845510513d9e01a8f669f03124c09b80949eff0c943684f7d8aea15c436286e70d593dee02e8f798812114c41449a78a161482212c987133a10944d34f778fde1bf27bac293012d3dce3208eae8bff055c2d287788bdb17b42ff86ac9ee303c47998f6f8ef6208a7b6c64109013dae0a68d6e9ed313bc223841a9ecf09e404b4f65807a123c277845908353d8e2d8856e9ec3124433a4f5f80a233fa5fec23517f93d7607b80ef06353b4e1568ed29eb714f46864e5f8156397c0564e2d856638b27acc17d02fe0c6a72fc3c71cbd33c601b805119e103c62d280f09eaf1d7c3b48d8483cb07940124f558bfa16727a9c2170c5d3d460a7853702053d3e2dd856e9e9b016402d831a9e970d4408a4179807e11c42a6854b0be210820bac17902e91a8640586a09e93133c2e484e90bc620263fa88089e8f08045188da09e8b133c27f84e91ac6203a7a0c50b095615247a04f438f8a205c27f8ce50a62158a7a0c5b70b2d1e3629a814d0f1a040a79fc01b03ed3cf63ad87a304513cee27088609e7303843e288168ef33ccc0ce87970ef13cde2fa84189e6b018418d4f33894a055c0514f318c7a09ec797c68d0ce9))) (q (q (ReplayFast.packedGroup 6 0xbaa7e1c4911f8545e66c98414a2ef12448bac68d22e718f4783517188c618ba8b7c4ab08123d6a8b6c543026615d28b5c3bb056d45a6120807ea2cf14bc2c4501f869a407c0864829881220a2886c037221911364d3844d202d21862018860a2cb1a2433b4d9d807a36728b1c44b1cf9458601f8f68a2bf011483b515d8936110c2424f638a7a3d8a8adcd93096d34260988d08a2b309dc1a482ab04a91a3e243868f0989455e7ae807ca2ab43946c690f89adb01446b6515382de2ff28a8c03908ba33ea8a7c6450efd45362558480a29710fc6875149806a09e40495147821e11dc0555145850e421a8a1ce430b15450614f8d228367010c0d9486b876607fc060886aa27f12742d184b89ec318f47b05129893a44a289ec0431e6544ee29785649bf3102c6fc513988b2374a89bc81d1b16158c234865a9ee7017485c4e0b880e12047058f729f330a7c7cc44a1880a14bc250877ea26b150c0998e66a26717d4431513189c244be24684471e6d44b631e8256a25700e4225841a9ed3122c7b44fb9893e3ee47da4fdf8fbe1fa43f18ce90eca1ff4681806d058212ea379c4931fbd042e08586f2a253169c25c502b888240aa893c03d09de42ba3bdc157094a1694297877a8b87127c7da44c98b8613223bcc1570ef1390e1d886e10686390c39151258dba1bfa568c6b90dba194437e4acf959e2b42891c58101d144863668d94a23f080c666511d8d66446e19786d0a2330cc484251018762440269dc7c71a75445e5bb81211579445619391138d6e3f6a888c6b10da10bbe35b82eea21f1b1c17e510d847207d2885c6d70e4d3a6624f8e991b09442638c8574a20f1b843934f578052010c7ab806ca20b0cd436581eb0601440e2eb8f28a2031b842c187268f9f1f3c3b650ff8d9a354a87ec71d0ced43ee45180249bdb059c0978ded012a006423680aa8ef71dec2c450f9824e023a080c14d0232029c3ba87690f16022c0018100847b00dc17a823d03e138ae1308e2aa1c7050487150f7826e026a87ac2670256023a311c0790c4601da78cc02f1e3143ce3078d2e9b77150c09c8dbaa1e30c6c716834904a943be10f826305a543b610f82cea1d707e430f81f0a1d30bd411f81f0a11f129484747b38f660b3a873c2830131438e01d90e2a1cb16a425e50e3852a026a867c0450886433a870c4ad00ba21e421a814b09f21622867d0cf10b5437e19b82fa886712ac21950dd80ae01ea86dc47304b5212e4258564a14b348c0ff8043014600a403580c1076642927ddcfbb096d181613c8604a07b102481e4047808e05440514fcb9f9601aa70ec0111c3939be01b8e6e9057015c21b477b90561dec05150d984aa435e00f8112a1ab05bc66850d3829603742d081b8a1a3127c02184bb219f3ecc03650cd8886216c7d98dfaa197045400f8254a193368c05450c78506431609d8092a18704a470050c184fa34c2117c22f038207c2300c2970c7a130a2f7c6010bde1ab285fc4af015542ce2d1908b893a12f26d4c4bb1b5212fa7f1c49b1fc53f862388fe0a07f00e420f5031875e1f127cbc1551add3e1e1a682588cc7128c3314d1785023892302c2ad0c0a025c00880151a2e02b2302c2ad08da11cc3028f969d6f09e424a863d012e005412b825b05563ada756c49505360262741c3d505a5040e29a811d0205388e09485a50a5e388a038c0710cb539ee0168445082539de7038dcb9f0e40c24d3c0310825218e22c84ef211520d62e486351d063332331c7eb19d2012c81580a309f240fa2dac043204e07546de44c383860d3412d44c1892211fc3318576890b0114215445184d60232226c1171ced0cf61358dca848712648598bdf0486121441a424384862f5c2508be721662f7c2da845f217d090e5f190b317be1264233833d17ce1294598805d089a114473d8437086a218c056821101b2009c01c8035006e0a7c1e3831b179a2b345d389a70486121c5f482710bbe02443b788510cb619f4244c5c10991090e24c90b317be131433e80f700fe085c1218d1b1765113619e8be7094a2cc402e90b317be126475684c1159a122422684350a22130a260cead14ba0cf45f384a516622f8c01489a7098213845f190b317be11942b185a1089a42fe34884c8a17b17dc3394ead867a2f9c2528b3100ba12648598bdf089a10dc7568bcd0906106430984c49d5b0cf45f384a5166221e424c805d015a0f1c8598bdf089a10d428684370422052c2838be31d5a122456689a717ce42cc5ef90bd172a170c7e69046a17b42cc5ef85a520661db43cb819d01ba17042954eada1662f7c24c85c10985269e0938121172a2e0c0b388788d171594260cead10450cf63458be917c642cc5ef84990b6a11344d384e1067a42f4260433da1662f7c22684091052018400d80110932142c7c18a5d0b6a11c424484830b2e16545668bcd079600c479a85291f9a0cf419b8b951faa1dac3f184171f26175c0fb8ba6a17b42cc3488bde934f16d44d3468ba1662f7c24c85b5089a1a2a85dc17110f142e62048447105135f66be808aa16f0fb417150b58e2e19ca11bc3ed046e0baa859c49b17ae127c598805d093a3de45f350b18a7a3ebe2488fae9c6711247194bcf85860682184cf83179d03a60648ce481c703a418480e29e37018478d4f3580be3cd2857c48f0835) (ReplayFast.packedGroup 6 0x127415790bb1551431614a90c4a423484452e5215812e11b48638ded02e216e47e3801b012e11c4239859b04b61bc4752521384d21be43305211806a118c6b6520f97fa03ac03f520d8df2048c2b24da19b4234de69b80e4a4173dec58b5209902e481e3c380e4a40b01148f9c02d23e601b272ec7610fd639728f2d0a123ca368243dc4ad10f547ce80e842b22be030c8f95203a2420bfc3638572a4031c643a651ff846a118c8c48528832306445ef484d882a213432f4cf98c2a10ea4c4c4e509c633e232dc45321c106464c48191159a196c5d951fd8ff6367a8fdc02d0ff61f8420a87fd0ec21fe43f58045090a457c0368a319b4208040708a30a3f3053c29b858aa3e33ecc84c4e83808a126c01687fb0ff21ff43f087eb0ec239ec20a84851dca01b232dce8323f2392432d8b84971b3de461e465b94ba3a0c8fc8b8d00ba12b47bc8453086a10dc28685070c1a196a5c6cb8d1fee30ca5c6cb8d005a1fec3f084150bae19fc8f851f99d062e4a8f6c5d723d947de6f58bf0a3e733946a58da09d073a0c5f48e49174d479e10f8c729d0729745f4867f23e63a0c7fb91291b3e32ec7bd8cc6a1e311cc6fb4e83805a1fec3f084150bae20043db91f71d0600ec02e84ad052a070c6db91e7046243c42868453086947de01687fb0fc210542eb867f23e22f5a8f9cbe90cfe47cc8fac243097547ce5f48a5d005a1fec3f084150bae20043db90e31d0719fc7418bc09cbb407472e915ea3e347b48674e7f9cfe430a70fc53d1c3d1a8626786a1214147be2eb8db69d0709a474191ed842e36de01d827f1b6d47ae13486f90cbb04a432e4ee38b923b8c3054e498cfe39228f4c23f05ea43a40f980271e01479e0e1827d05ea07e28f2c80b108926264c48bde985300dc2318c2893130644566898917d1478e1de8391080147861b488489313118c5d98e05006a19fc8df849908da025c12f89889917147c28e856e931716a46454989842e12ec4c688010c3e186c3db8989131e262c167867b0b92080c432883d0c15477e23191be9b9b12ec6e682cea3bb205467251db819a0c6a8abc46322ad0426056847508f212bc012825d0152034e06981089ff3053c8ec4e499a1e00cc2ef82650fc63fe472451c388ae470a73fc2d1029639fa8ecc11b1c01475e8ea8cf5077a0f2c3a451d587920eec3a44e3184d238c20c8c19117bd474629a91d08b3f167c28a859a83f707ec77a47b58f6a19828e9c493026e37928e8c11d0ac543de24990f69607110458151c1838647028e7c493211b00ec84641fb846207ea8e6c43f2397111452951c989c2037429341918322471621f8bd6a3830d3413e8254832306445ef4fab829e14dc2c447b58f6a0b4a6f5c283069a04d48118fab1bd6026a3dacd8b0f6946ae09b8543022141762dd905c9c57021c8d54191888a471451a81911511196e02e840904fe00ec0e1865b004a38b411f81f50bf61ab405f864123910646222843d155601747bc805d095a10d421b860d0321196e02e840904fe00ec0e191c10049064633f84f9095a01745398aa90a1a141c24e85a721161fec40087f91b161edc3cd865b08d218c42c485870296053c0588a69053e38b48e48a8104ca38ac1688a8f03220a0c09a834d1c86270a8e4c27f0076070c713823f06a607d42fd86ac8cb7017420491c7150209fc01d81c3004a4704716823f03ea07c42eb82f50cb609a454751c78bbe099432d51c5887a470e25691bf159905d602e84ad086a141c28684370c1e00dc120887300fa02fc07b81751c5a02ba8e0ccf504aa04261e18109030946fe02880351ced01c6038908aa0bb15d482e85729a8b04945c741ef8f0a35145bf41e583de079277ac0131de93be60208ef91c3946f629a81210ac946ee0928c2a851b11c423f867680b30a3434685f700b113062488673098219e2615cc2b025630ea6bcc0911af2104a158c2b102de02a2532c5350a5e299286ac49d198d0abe24d8a9c80b33af402c82af05623ae41fcc3f9048a0baa02cc0ad015e0b9402c90d4a3730a448dbc71d0ce546d601891b39f5212ea77bc63d1ded4666248871d233246c614890fc9e07124478140f1824e03c28d7c4910ce211fc2b7517f88da45fa8d6d179225146ae29b877e80df037410b806ea3531a3485e51a78a6e053c08251a58c7a0ab412c51a38aca15a423284110971468621f84baa33f10fc828519d81221f3c1b9519b8d963652773c54d1dcd466623f8574a32f124431e87150cf13a9612d8ea504ad422e2d3908aa03f18f480f5195803e04328c9c7fb21654646814808aa31f12bc0b880aea31b1b2c17e4eb99b463ae28c5c4eb0aed462606c831a895312a47af5187806210fc8bc90509cbf033472f518589421fe28c1c4151b2644fa7d0c4a51f413a5e22c8e968f1b04743c64dc5810e371288ac2cb222940562499014a04b126c81247b1888a1ec2802c455200936ce0418db299f7118467d502b894640aa8c0c6b30da131061358c409d4f0a3475342ef864a0bba117c037045d15e62518578a20f0ec488344c384fa130a838c5bf20e139a613a8e688a0b15142824e499c921052871c49321c543fe1c690fe9a2f18f468b50af807a42ba210c48f08413c5e31f8f1698eb0cdc63a50018d8e40028bfc4790ced45f68bc84baa1fb124487e517b87e6)) (q (ReplayFast.packedGroup 6 0x453c34991cd087a132455051cd8d26480426491cca40320dc22f8a78a29f3854216869307fe453c900922104e2292a910c49f087e10f4018808d0ede1d9c3b588510f361f8c2e2874b0e9a1c8437b8a81153a177c7c986610cbe138425a84690a4213e42858587155148062168a44a29f38542168837150143762838520a0f73b9c08a501b89c2317680d84ba90d7115c86e459381022912216c5c70b2610b42228c5d10d641ec1388b9ea0f721ac021843d0d260ffc3218031081e373c3b587610b8a1d3473c821700d203742958e890d8a3fee26b84f69cf3487c361862e90d710f434983ff0c8608ec73c825f05c618bc31685cf042221ac3084e7987fe373c3b7876710a233a42e28e7898bb10b422285c7165121ae34983ff0b8a1d343a586e5047618bc31685cf0bf6183c356871f0a0e0a2474482e307923f32216c5930b8e1a4c1ff842d20f620dc4358e8f173d21ae41b80430062100c6e7875320a61d9c3b587690fd61d843fd806b01ba3174848886b0aa231b262ec4e10b8a14ac7fd845309f2424c62e507b885a360641b8b4c90d7020c24f914f20b110b62e3869307fe2cc42168e8f17bd10b659880430396171c34982b90062373c3a990530ed6175c270876100d601b42e2842c8b27171c34983ff0b7e164c139886b088a3602435c59304e616fc2e3869307fe21ac6c08e8f8086097c0188b67053e0b8c10b90d100da194c7474d81a4022ee25b3c0430062127c7f28d230ca63602435c59304e616fc34983ff0e9a1c645ac45938b8e21ac2228b67008610f4018808d0ed61d843b38ce90ede21442df869307fe41ec321840f1cf21d2c3a686e5243e085c03480dd0a563a242b681b50b263fca90fc62f0c5a173c3034e79887a1a4c11d874d0c5e1bdc2eb865f08ce18c473c8d2290d700c4046875320a6175c90f876b0ec200c4021806b00da138441b85bf0b8e1a4c15c842c8863052c0da442d842e037402187670fd63fec31384f90c1210b421880430ed61d843b38ce9196e127c051886b1a4534460188d10a43f20dc5a68e158d260ffc90f444d8ed21f8422645c78d26171c70a521f8476487a263c47508de131a90fc27505d5359e2788d669af300c42b7857509c2045c6bc44898d22122290ec543027215d290cc6910c5d47fe396874aa3af1a442e0806e9c5309745f58e28a39b20dc53c513b8b4a44ea4d7ce43135d47160958bb8a28f118c67650c98b8a1d2a823c3f7026206d27d4c4411bf535f641b8b9e9a6f04646be8d369ea304645be417182e22f7a6f6c11917b605ec5be4d3782323d420b8cbb302e2318633f8be890172204391417589ae143a0b8c1711bda10fc222843d02ea202c52e4a65893a486a405c05114ca03cc03f880b095a10d48a388789017085c07980510062202c13584510ede1da43db87fb059e0a7c05680a9093205bc25e85a1049247fa405c21700a2318468d823504920a7c864417582e237b42228031101611443b487fb02ea34dc539908b243534de0ba91cd1bd905d60b88031101611443b487fb0ed61f8c3b7885104d637b421e80511a6e12b47c18435086e05d48e28c3d093a12f42d0860f0a0e14347c18c1b0bbe3e4c33084e11f52411a8e2cf83006211443b487fb0ede214484591c508ce471c63851c5806211443b487fb211610f43b587e30ede214413584bd0b4212b402884370c1e3e0c63885df1f261984270852b1f531bdc8eb8f5c82eb34dc6f6843d02e934de8e28dec901737b42228aab02e237b421f843d1016098c5ea81751749202e0b88031011a1da43fd8d3710153b762d38b929a6f30fc8459218901737b421f8bd480df14ac037862e8c9b20dc0418403093601148c390511a6e177476e864d0ff61fe43fe84a1134e11ac3f5876109a2202a7a3cfa920a13976018808d20a61d9c3b584e11cb93b763ef87e90fd61d948ae8dfb22be0cb40ea8f469d071fec3fe8edd1d05202e866915d22be0cb4100822509d2202c3d54d118936344290dcf7b155148667bd8ccaa42f190412b52158186039440290a0a423059c0c8520d9f9a06d28a9c3330635451e286915282db05bc0b68bfca18b175c31750bb893a332a6f6cded1765385e2eb87529bdb05c40188be90cfe11443b487fb23e933b601b8cec9ba3138474e4dc980764312532c0371ad9196e8a38dec82e305c45ef419189860d34098847f022105c60c88acd02e2111432d803514b920862228a5a8cb710fc222843d1bda35b46e892170cb62084529805d095a21e421a814b09f2431c5548aa514ca168c2c4882714d220749068a8e904335b485d8a9c8cb7111421e8d6d155513f6410866082e30644566921117662fa4724817100762e9a0b8cbe91c9219fc0168171093a12ec3fd87fd0fc21d8420a85d70bb2385c24e84bb0ff61f8429785a3005a10542eb87fd0ec21fe43cd818d09fa372432d8c629c2f37446368dc984fe36dc04b8dc91df208fc2368da3015505c633f91f50cfe2f9c3fe876110021edc0b885b91f8e463c90a8041053e097c83b8e1705a147ce27c814b22cd451e008801302ce04bc8a34d37805a47ca27ed13f0ff21fac24e901d227e1ff43b087f90fd600b4867915d22be13f4111821b1a6e182a8f9c85b0ff61fe43fe87e10fd61d8473d91f3082937be2e28deea42306449088acca42f) (ReplayFast.packedGroup 6 0xd240c280cd1cc908de12f804d0c8a21d411c80370d2a33ec175823700aa014c1f1831a90eb01343228643081e1a5423082471cf2263432a89908c8b19144b68b31009a097c0188e6f0bae105479487df0232049c6748a6504862df443a8bd894cb00c479481270232045c8d68b8317ce2f8c38c90231c3d21d68e08dbb02960a7c053480f86fe0962322c271174d16d62e1857d9b1a40ca2a8ce5f015501360268a5c8993049c52b44c5869a3e1c12a847f21ad02860218f2b031e0282253ccd10c5d122622f8488889f113c25384c4870b030c7a240b9824e2e82026c04d017200c4046876b0ec2414c27087530bae117c8eb40b9809a154412f8695047648f401880b901163ca43b3876b19d21d8459882430b6902e64b6827304be045c08c812701722f0412f896d0476049c08c811704862f8c5c1803123820d342a1829f0226348c77a83778afa1dd205cc1c316462c6c595915901710be634a845f098905f622f9218817347041a685430552044c00980b921d20c6a069c08d0ed21fec3b38ce9093e47346b7819521210136069804d14a9034e01884c902fa0be43a985d7011a1dac3b08385009a034c1568e7308f209d41568ef90161034e322823b006202343b787c320a613843a985d7085a09d41568e73038609540f9847308fe19041a082ed01a62ee47ff812506ee1bdc37c857717b1034e13a823b01a5191611d8031011a1d9c3c4905309c21d4c2eb817b0af6052c13a82ad1ce6070c12a81f308fe19041a08ad31bda0e0c5be91dd1caa2f621c2c04d1af90be641b804d05f208ec5cf42f98992013432240d39ce6070c8e0847308fe18fc320915904aa061406980d905f207cc2eb8f511e510be620182f907060e14356918b09be07bc79d464584e62ee412f82ad0a7117663f587668a731a4c43a44bf8d26189a0bec04d02f90abe1568cf482fb10b45c7404d899205f45328a73097e00c404687690ff644a43b387eb0ea617642ee85d720a620dc0418403055e2a0454e8aa91b2246cc7da823b0d2612bc2d08645154a1dfc29e862709a21824213842b09f201342cb8ce502f6203c53485390fe512fe25f827304e200c41578a4b055a29e43b587690fc61fec20a8653097529960be84c914e600c4532808d0ed21fec894921a94cb20dc018827314960ab453c876b0ed21f8c3fd84150ca6299425d4a798116046452791c1148d29ce0be84bf885a29220bec17d097e00c404682b91a222f5a25fc17d099212fc4b6464d8d2618ba25fc031011a1da43fd91291ef62f9a0bec2b902fa25b43268bd682fb1544264896d04e62f041568cf500ba08ec879825f006239cc0e191c1246211cc23f825522b229cc3b587690fc61fec20a841323d2175c32984e1063646240f98ef5097e12ec6cf817d09be0e0c2d08f7d21a929ce6b98d8492db10b45ca464d906e126c02291fb1a22193484c8d850ca606643d8487587ea0b8a2a8c837174d13262a8896d099220dc53c823b10e925b62a884c91652490c6be80310086373c3b5876100da085c43ac693244515f63f08f008aa313240188551106e15f443a8753011a453c2eb87670cfa1fac540823b05d225b431386090af22a724b6c42d093e364453985a707f60fa45548f351ef121d641b82b90062097c525823b05ca0b8433e90590ff61f8420a85d70bba195c0f98d6112da252c0ff8d59136d15f65228551857200c40418403106e2a8424f804310ea305c80691cd1b9e414c8a78d911aba0cb43b387710c8a07fc1128ce90fee1eac0518551106215f40ca85ac982f2a8424f88370992097c60b823b05ca19f482c90278ff21ff4747cce9204d305e139825f093e20dc21680310d263a3c17283f5042e305c7ab906f1b02064c8484d81893e1fec3fc87fd0ed233a43b08d851ade063c7954aa189920ae40188aa1011a34445b18031154202343b487fb085a360411d869305d20fec1f48b3b22523cd47bc8b6e9543097c550825f245e1a4c1fa82e6954308ec34982e4899313245508a55053e2ca49218dcf0ece33a46778cb69543132414f8031154228dc91f808d0ece33a46778a9c9543132414f82b9006221d4550808d1a222d8a550c837053e21d412f8273169a49041fa8b228993463c550918f0d2600c42648043248a373c3a9876b0bae1d840368217212949168c79243a48a35f2264c693099208ec921924584be09cc92083f51771463e349918f106e2a0411d923f24871d4c2eb9094a47f20dc540825f04e649041fa8a8ea31f0a7c43a8b3096cf033407c48758062127c5b38875011910b6216923f0d2617141ff874b0e9a1b948c78ec31d7e3fcc15880af003611e412e524184761a4c175523f855a10b26abc32f1aad48f615682e4909b177c426523b855a463a91cc83907e60ab4170479f8f3e198291bc081150148d600d801500f148ce02b8438a46317ac78bc60d1e2d39be11c8e6e9f97010c7e545618a5e1582917c27104e62cfa813c761204d48b67e68528a4571f843fc87fd082a33a43b085b4a4531d7c3ba9026a3bb070c698825508e60e142bb4845a3ba2112913c4690ac1489613b82e0a44709d4172522188a62632900c12b165547366e78e371e553c362eb8f0ca29f127c8d94e1582d604c41a68dfc8f3f00c43cf4b459e6a20a2264c837168910b60408e15085a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a3e5328c2b2376049c21f8c9a8b8f04540a344c194be049c08c8a62890f3e8c0894461847200dc0e18e6b1cdd113e5c98125177d0dde27584de8207466c0f84007829a001c0814309882a104c0e6c5d709c21302050c0311a8a1a340508247039a121c230844f0d1e0c2412f8f0d212d0c2634682e5182e179c0f9ccd90c5907360508d45039a07cc1bb803121d2097c123868d0b8e2f645c7812720663ca43b3876d0bae1fac689867308c61bdc314913b0c122f6c2bc83088b8f3aa42e387550b6a2e841368bba8eab2e141368b888b8f00c487985d7082a1f8c3fe8d7286ef3514248868d00620ddc84a443183ae25320e6c0a11a8a1a340e6808116522c7459584310b52097c1218d90899b126c808443196522c7459585a9024e40cc7328f28839b35140188ded0bae10543f48771039907ce04080a0839b00c482f808c814335140f984870d1a00c484a81cd1a8a07cc243868d04be02847538a57214e175c7948117099204845248431148d028612f81cd101e35140f9868d006213342eb84151e521fa43b2904d042e02842e3870d985646ec0938bba8143121c8bd803101422e52266d0a71a8907366a281f3090e1a3401890951a8a07cc243868d039a33ec75341cd806235140f984871e62175c20a87e90eca1f84407904d1e5634440e6826d048648a20e6c68d04be121c79885f70c7a19dc386832d008600c42eb84150fbe33a43f485f30bce100c0418b990b8e1ab46a48df9039a08645c484cd1a1a1d5406f84990ef9203e6a281f3090e1a34018909520be1a3485385d71e52480408b825f16562c8c0938121163a2c6c218d17b07e60d34882839a83e710c452a880f006207cc046876b0fc610542eb87610ece33a46a291cd209a3cc4248824322060634537480f965210c60f98d450862385c7c38031011a1da43fd90910b423f2c82984e114a6295c89f90ab14b110c60f98031011a1dac3f184150bae1da43fd876120a613846a2868d146e385c595913f165a16dc72e806f08a62c9a1bbc25f22ed07ce5988d4503e6203c52a837714ca090c21843779a222f641218376901f1a344078b7d1722127c53c85b5185610c25bec49f04be1a3401884911ebe3a9a407c25f101e2df45c8ca490b6a295a5bec25f093e00c470f919894f3127c5c88f010861203e8dc880f14f107ce5cf81f314aa2f641218431238a0dde021825f0d1a0ddc218c0311e750dde018811702422df480f902302963bdc1bb80a283e710c452e849f04be1a3477c909103e60ffc8a041f38b42097c3468031022e3574136812b023e2e845bf823b0bee345c8d48d3303e63bd47f083c11ac2043c0b58ec29abb045c5dd855b07fe463a218c49f0d1a0fcc2188a5723461fec6ae9090a347097c018840301061da43f0808b2032105420981170aae291c2eb846b0c62408c33a44318d1a00c41f9825f2282045c2189199882a175c8065141893e3d5c6c282170ece0b8c6749140973f1a342488d11173e12448cc8ea7949e09b431e8ea714954666021849f0922063434680311dee175c20a87b10fbe1fa46748765220641328c7c43108253be6018922b0ff52e7e5dc826d1df22e7a8c5c4910ce60a344078574a1b3090c7eb4e8389363a0c84c4d5d8b423572741c7fb0ed23a0a82fc68d09223444591826d163e3be62fb8ef69ca70d3486c4d45809a2fa2680cbbf02562f82218c0430fbe1fa43f18ce90eca1ff42184c319ca63a92537ca6f04f600c46e7876b0fc610542eb8761209a085c3b68d130ece33a48e6868d1a8a19cc4a882e508ca128c37b8453053e30c4659905f024e3be2537cfcb1f0e340453785b51531440e19680431a46028c0ff8d46a1e71a3480650e9811a1dac3f184150bae091c34691709a03114c6804e5d8936397286bc49b2409429e34684871ded4256046876b0fc63d42806c291216915de23f85769c2f00c4046876b0fc6385c20a42df85be0b6c12b4e518bae39427e5c031011a1dac3f184150ed21fec3b387eb19d2414c06690909f3333a43f580cc9f0f373c01880d3214d1df67b58f970ef9351e06083b31a8d2616229850b13092016274880501c93df6229806e9ebf387c7a8480f822e440a050c63d1dee19dc2eb84150fbe1fa4674876501420a7c40782e29ea310542eb8ef694f300c453c4d9388ae10d253cc68d14f246642eb85a1082a364c8484f3b9e52022c7ab876903aa48a2780c49f0062360484c8193832606647e54ef9832a1592732c5d70eda1da43398d130ff61bdc8d14e5f8e0e1ab270fc7df0fd233a43b28d449c2f175c6f6c68d09223bda6ddd0590cfa3512218cf2b093e424405180dd0b4210c26bec71d092219e26b9c68d212216841fa8d5d8e2e1d326a2d04d1f32348a679c043209a127c82c8d03042e33ca688c68d19f718f48d84a5f94be29c260bc68d1d792b4e14f821705c52a866748d2294f31a348db48758e3a130234ac1571f2103362bc90931f2233bc1018ccd1a96448a026c875009a09cc0668bc0809b1a540264a738d26431420a4a659a8a2ee243aca650ea6175c43a804c94cb033413882731731033602680cd0ea6175c43a4237851208da43ac2470d2645c234ace171cdd191633e9170885b0fd4175423787ea4902066c04d046e014412f842d1ebe0ab423c84af01523e1c12b8259002a) (ReplayFast.packedGroup 6 0x11c47ca505780fe01ec02a8f5c9f2b101c7ca8e968a9b15342a58e5a9d83415c1a24d3583fe0aec69a4d4d866a443a510c207235d1c0638086970e0928761e48ec087bb0f8418283dc94370d4c7144a0988ee11e437a4a058d6e35347bf4a039406286c50285851441280e50e8a030afe282250ec5810b06287263bc67f18ed2bb65df8ae118822bb291fc057089600e474f807b0a26185c91951e3a2523ef4799410b892a042a8a0cf331f7a422a682c02b043e341278ac4911e293bde1af8ef6a03f06a48f15015850a407a360c01d20290bce36082f2a2230ec48a043778a960dda3bec0310ef921ee02e887a90a70cbc88840a58946029241ac4b310a517762ee88349fc703dc7f1523d81ba14a291cc3ff1d8d3b5676a8528a01b4074806806a8a4713bc291522f89e2487a7dfc49f00863efc84c400b894a0214674877f00163cca7e5c43f1f953d1e018843f1e8d3a462258057048217f46e19163207e11b4748522b80ae33b2914c0f308c645a2912cd2120bd001e3fd80070ff1488e07984ed00f2014c853521b88c618b290cc02b043e01b2735c5e71cd548261438678a40b00f47f84f618cfa3d82901c5f70c4d378626e8de0a403124c09e8de4a09f087c82751fb89763ecc79551eb8c12085c8f4c4590c5947761ff86931d8d475e14f8df69fa339940b84cf7805633dc826410b850e18f404b8481002a042c12d4f0d843e3c3273ec49b08863f4232fce7d0072175c20d865f238b13846c051c189f241528ddc5d70f1d3ade78e812f1d6d389613e8e24a3731c842c34c518026006403d4c41988231428dbc26304d631aa577caef179546be1e39188895300c4254809095df09c41358c4295c72f2c577826515c51ece3d98d02a023125480851a985063672701c7151c0546962eb8420a34718140b851998bae19ca8a6c549081245328c7c29b2105001e3c58ce9000d45ee02b84370c2e01ea873c14121cd39060b58e40a2ef42e40088f68a2e716a433f90e50ff620746c591ea9c7b04846c247bb829a3e423c7c08f0ede1db44288d131c7a197a178c0ef014104b6178812d0f1e1eea179c32305e5454605683c70155450637083428327048404540d38052110c0c9825f01a51376221849b1fad035626e80d5017d24fe2dd91089277251c49f82c312753fd67fa915c9dab3f340b98ed51ad54416270859ca1d301742568436a18b127c69144318862255a855c13b1d59346e10f8d1a9d9312442eb8ec8a14f143c74450978b421384743509589c24246079906b88c63a7282fc0ef02e140d62479011825e39127f8c48d1fe13bce22c8ef2a01b13e406e8e889fe317d4224841c8c5317d43144fd98e5e1d127d1c0311e52023408b9034982f00b460b4f87891a17d43384f5f888a3e1a7adc43f1c913cee2228e489e6f025c798c4731c4d3c3633f90ce9b0311a42b34d37887e02820c9c49f0052110c6c08d370972064c6c24f039a3e349c14781449e03124c7b34e2b903a127c04285a9023a14d4872846b0c8e15926ddc49f029a35bc67487f90eea207402180850b52047429a878d21ca1594006864708d534de014849f0ece1dac3b48ce90ec21fec6dd4a658ed21f843b28eaa8f131d9c3b587eb0ec211642158a651b7902ce29b814f0b4e12740148d370232003405a80b31b0a1d9c3b687690f121e6c71587970ff6469c7d5858b0dc6068489483a50e46110c408c8851022140277cc459215d3bde35e91249da70c141a14da585363692753c5f70c5d39ae2f98f029ccb11140264a5582522952524c2ad04ee29221bbc50706ed397668a85689ca73acc5514e1f8be641aa70bc43f009912fe3048217097d37860168441011a1da47f14d7388b2357627090ae86ef02f41bb4d45866e480a254c4a90ed5344622c864c99f735247f84cf18bfa218a619c5fd08b218ba60bc045087e1fec3fc87fd0fc21fac3b0841522ba01b42eb8bdb8c12085c3134bbb8b761c5424891af1fb219c2063c0c71e892e7e2eb91ae972329e47828ea2971f482427f462988b218a25bfcecd17c12df634985f520192de6434867a963b18f477f4adb895e3d6a53cc48d08b23cda537c68d092209ec8b94a658c12085c3164a638d26431252fc32f0449295637c85689493150c09c8e5293cf09d491c43d387a637824ecc43d21c103be077805122a103be0778bcc93ab09ec8d249bf9eba01e24a6c8c303ae233a407c3f305491eb6560877d805e2e6a077c60501de2b322bec2ad1dd512a63f18416889f16a42d18ada8643127458b42a5855a489208fcb79023e04ac5bf41cd82322e020cfc0310ed21f8404584150826045c0e640f78afa4092077c46301020ab40cf804d00a202b425784790152091c03f80ef01ee33f467880650572027476982e504ba0bec2278ebf07860c6c0c281fd020e27644f389d5137e0c841da82a50f5a08a20cfc4a9033d1d568408958833f0ab421e819f00a233f4056847905cb09dc12b419f9cea0ab40cf843d1da60204678840f00a202b40548479095e1a4c172468fa0520232172c24700fe03bc67e82e907d209742dd9171030a041c830921e833f3b4c21e808119e2014415680ad015211e425786930d1e052c21e824700fe037467e8031081e0b94174825f079a097475f8e790e8a1684048876d0f2e067c5c7843f1865)) (q (ReplayFast.packedGroup 6 0x42419b858513be390c4fb410985da120c0a1809b0c96027c19b8585021122064f189fb06c22732416ce1b138d1f764e989d706c227023e7c6b50d7627ea3e1c8810d9d050e0d6814289071f7424987cf1b2a120c36590df006e1f0a3e7c7dd09261f3a12ac32f2109078e0f181e704a920364f789bd0b0627f23f2c6190cf517c64ee85f113dd1f761768db1028a027c86f8f310f9f379486f42eda2a60ef404f912105da11cc23f8111022a06b48008d9500261b2c86f8f4f02921f0e3e18db6803f007c12e47cd8b4a168c60f47c383ce025a36dc91f1222160c49446a78d9e1866440910685db192c04f8db521bd026e8a983bd0c96027c08b809b0222437c23f8db481371a9c24c81b10e821d0c08b864b013e448419b82ed0db61f3423e84730f86026c00880150c311f3604f864b04b21f0e86f83371f121a9c3a181e70a3e18ba36dc117159e14ec6d58ecb1f12124433b46a7822e454c1de864b013e1a9c0868111003e37a2353c1171a8a437c08f821380763cda0bec11702fa084a325c3bb22a5186619b802521be00dc07c45d38ba6114c30842ed866e0bb22f8c361138d120e19b8482893312642c8c33707fe15da2c2cdf523190dce08b8d45023d07060e081f4823f047c1b98abe8aef118c07c455383fe355a24cc693093114ee23985768a5b27144ed836113d512666ca86cb0c5e0fa46684497819216144064487877e454a140c3bb0422454a0c0c2810301120e0d680f888bf366407c4373823e2adc0918ac685db0bfc35380be8503121c086410993ea277c1b089c8813f027c86f405b838e016c084422d825209bc37c87e483f700a48e6417d8abe15744c9417994be1ac46aa86ce813f0cdc1dc809f0802070c13a910c813f06b40d581b1066e0ee40e1834122420f3417682ff1a8a358435186cb22a6402c746817904be079c1408275049a07ec04f8471021e006410a860902fa103c2ce8483087a08b41b98ba9177e2ee433f8da90ff61fe43b487eb1b9e293c591844b0af22eda1b9c43d06e634040958b2b175e2f6424f867f2366416401487f914ae1fac225857917a10dce1b987cf011d08b61168afe86eb084c48f8559123508b65638acb0df2084e493899b0ab626b20bec1ad0362351424b833705fe1b2c0be409f866e0bfc35186a7224217c404f8bcc841f320c33f8ca483f7016c054409fa2420cdc17f86a30d4e17c41dc81b1035a05e413a824d0502094c0f3825f1d1a402c8a986cb0d5e35846a282ed01e606c40d581ad01f606341a083cd01ba117c10980a90912183c296857b0a92043c01084810932027c3a2862f0b2210f40fd820f045a265a107c20f1326246c4b2899b128615741608af2841f083c29d86cf10de0dd4418891d133a15742d6453b929226ac492896b0582156c579437590ca21bc517883101d224c4488855b0b59083e4db89a3126e083c4a541fb806202340fd90530ede1d4c3e1822d0ca20dd463b8bb8845b251c49989a1136a083e064832f1019027e304867d0c3214844d284f9041e11a404f803103f636bc2a986db0b5a20bc41688690a761b3c2688998813f08b43e6891912c624bc2aa809e841f192c000820f0f9a26444b1892f1306156404fc09f15611f36516804308822aba107c08d041e1da43fd8bdf088a468454e464b845a00c4046820f0ece1fac2178a9d088a32da116c22d145a1114581452d8a1e3afc29086190e89117e697801900820184087852d0a92143c290843d06823afc3a2867d08be1f74107822d95fe2b2c56284bb0ff61ff43e6876106ea1be483b8a32841f100c0418031011a07ec8d9876f0ece1d4c5dc87c30efe192c1ba41fb977e34048ce417987720cdc17f86cb03f606ac0d6833705fe1b2c1dc91530d46402c1168e8d0d4e35840d88d45031a4484087847708e211fc83f854902f219e46988ebf042238b41078ef50a4210f45018ac9150e2ea45df826b157d2a1e5438acb04d22af2543c26704e634046408b53214a2a1a564cbbd1592099c1398c9095932bd41348b149407280c5de8cc724ae04ac5645257938e273c2ac89c49deb145c21b850e845b08b41548ef51a6211fc087510d866e0bfc07c86cb221942a610490a89abb10f46ae50a5805a12947ab808b0ed61d843b38ce92149491e09092469e1703cc7c54f0981e6015c22a90388f1b142c6b581730f1939f60188f091e652e3e24d802d088201142668e7d0ff61fe43fe87e10fd61d84209901d00da138c061832d171d38ae0168f0b1b9d1e3678d922c801b127c0a6878d014600343ba8ce90ff238aa876c26521d9495601a8096a4a7127c3ef87e319d21fac3fe8f912126160425c525183ce3532854c20500493dde1da86d111021c9279bc27f1e6d397e248853d0e2a42c42ba84e1022e21820f0c68903c1376e10382b6830f16c429e850b105235ac854805f030d1ade35b8f7f1eee219a426c63d04b107860f086390e1e17cc33941e18cea19dc2f985e71cbd076e0158068800b078400281da8fcb343c42687e508d2376a426c03310991aa635186a90c0d493e3708722910f2164443524d862a0c3c125524b893e001c2e152478062064c8d7c8611e521da48d79246a4933e447de84cca48f1fec26647d58faa49163e39110a4873c5c7575241808a39f28d7cf990ecd443e2788f629f2b) (ReplayFast.packedGroup 6 0xcb46748d3501461e8c22fc3b301821d6a1d7c44509310e3e02187b080e701cc19b852d01f1026e23986411d2d01ce04d914700e50dd661187cd1841026e19b809b07ce392a180c407081a11f4303868906010dce0188d83082d0d1637a8df880e70cdc6a080728603101c23786770c0d07f629d90fc83df195434141e386022b020e0c1ef02fa2b1a039c09b066e078c04d838b00e61b3428e81c083c70fdc07c410d8076024a039c09b071a0e2c19b852d01f20d1c0fe81e3158e026c1c6838b071e0dcc03983370a5a03e404d838d07160d1c22f810d03c60e3c1d78375068a2b021bac6570caa1d0c514855f13e105f655c811d156d04360f181fd021a026c1ba81b107160e341bc838f02fa024c2bb809882fb05f4588437583c6043404d838b071a0cdc07c8acb068f00d40494301978e049c5c541e3866e0c040d880f901360e3c1c6838b068e0dcc18081b10b4201cc08683cd01ba40fc0f1877d06ea049c5c2827117250dd649389212112022c32b876d1c2230b21b9c95d1226157c4a94347860206c40fe809b071a0de41c7835706e624844d8899512ea26cc35886dd0a2a1e144cf83470f921f4c850437381360d5c1c78379071601cc1b981fd021a0dd44c78999136e104432b858086eb026c1ab838f06f20e2c039837303fa0434359867b10ce1fbc27383751322120c4b744e792e2266c241c6dd0cae1c0a1bac4110b0209c4273430181360e2c1c68379071e0d5c180837506e50c0604d838d071e05f404d8379071604340fe807309061604138826b066e16141fa83008b0b167422f83f3188d1606654841f083215de00a90da89cf21b443387f51ac6179434f84e6890701cc04d838d06f20e3c1ab9089068a15dc32b89b1132a25d435886dd090621f443b88690f8e3b4c842457783fa04345f04301995209ac63e41c1866e078c18040738b22026c03981c107ca454a0e0c3370aed01ce04d838f071a147c0be858103fa04341c5837906ae14b4039809303820e8c1b9c95712ba256c1b986b910fa21a436741c180e6026c1c58337038201d407c45818a5a026c1c781fd071a0cdc2c0806501f101ce19b807301f1160628f846302fa2a12296c3f70135126624f91fa890f05c464043af871a0e3c0be4375a4ae0ebc1ba8a1e875f157c2ae8a16874746dc588826515cd0dd62ad8a1886e725744a7895b0d624492140c2810c5d0d164cd89b308222642182c035210507f62dd81fc8503338c31241fd81360e341c7857318ea0e341c7837903fa15d42398e2483fb11fc71241e384823874676417d82fa0dd20a1cc37161e0464606410d81360e3c1c580ff8d1219ca04fc4452369026e04f809b01fe081c0f190de81ff358407f4109915a2254160889081ff0cdc24c809b062a10040d681b1224215cc04f814301fe25f404f897b0212027c49e83370932026c18a84010362027c4b9809f09320cdc04d8315080206340d5855f125a1aec12a886510ce21bc41e87ef106216bc2d68583175e026c0fe809f12fe1ce44bc867f05821bec4af869b0502182c4bb40ff82860cdc24c809b062a100408481ab021a157c35d83630dba120c43e887710d21f1c18280ff09320cdc04d8315080206ac49a4305875e362207fc255210a0c141a280ff1255043619b849901360c5420081b1135a0cdc24c809b062a10040d589370212050c1d7894b013e126419b809b062a10040d581ad036244842b9818d03fa437c17f86af0d9604347468372821b156c0868111003211dc05589b3136e44741d1832f10ca1d6c0b08b2a828744844cd83370932026c18a8401036244844c98109066e126404d8315080206ac04f91210aba050c5068a25075e03fc1b186dd068a1f2c43f82ff0d5e120a0a1c1090aba0cdc24c809b062a10040d5809f22421ac42438142876f160c1db910a890f1574358911b10ce1fbc4b8848386c644920a1c9ff14260ebc07f83630dba3b048924109866e126404d8315080206b4890891b066e126404d8315080206b40d881430dee06ac0c6809f0f9e042439c891f090624942ac86cf10de20c42d78923122212d42c089190a2e2472241c6f70f9e06342ac892507471b3c176ce0f0b59042649286f70f9e04220a1c4990136027c19b8315080206ac0d681b12242249c39a814312361ad4492409b9ac2026a084c6db0212245a0a1c9170db62494084c6a71251026e08482ed0906050c04d91530c96121c04f8915066e44841d18f890a5a16144fb89e913e6365c3e787c28b0b0cdc1d18f890a5a24a46cb888510d219ec492452d93ca27f44fa89fb0dc220b4391410985da120c0a1809b22a60ef432584870932027c08485d70b0a1f74440852d0e8619cc2f889cf13f2194c40645f18be2195c406cdf520f917c64e889cb1b2e194444386828a5b448429686bf0ae617c44068559125e26ec4e889c30b061a9c4e6492f8cae2134646480d93ca27f440686a713f5220604f864b01360bb424181430932121c08485850fba4484296888104d2099c15e892f0e8615cc2f889430ab2249a4a1c84d162124be4fc836113c12206084809f01360bb424181430932121c32585850fba273c4e888811b2e20b65bc88848b0b44842c289cf138a27444e186dd248a21dc6738ad1105916164268df515d9042617684830286026c3258487013e))) (q (q (ReplayFast.packedGroup 6 0x223c354861102ee1cba19dc1cb0d26224423e846f081a101c20482d719b2224c33b862703a6239c30341ff881a10240ff8201112a336445341f3915e224415c843d0dd207cc0ff889485f322c4349874d07fe0fec1fa80230042005c00e90fb112222b4457885310ca28bc237847505f227ec19d851d113a07cc25a889503fe214c436885905721a1c321886f10621ac46ac8d57039627e44fe451d8a3a145c44f88a122462d9c44749fd880e10245dc86870ca21be45b28c35194632cc2d581571f3d240620684070d5e1ae43588607120118463a2840d081610248c481830a4a1ca430886ad0d92189a4fdc017003a34e24fcc69308f611bc2038f4f191648ba4fbc36906ba23623edc327074a0d743ed49f5874a0d741ec45c18b82131a4f9c4411fc515460418550868b0efc1a249b18c7a26c24f8c02d21451c1e31d870692c704fc4b1488184fe220202dc2b300b51186259846093df00c420a41c58bd607124f1c49321cd0eb62fe8e3286c30d841d645d3841a174a16dc2db13c522fe00a8ed6917b10fc74140a5805202922a8c49b1c7d11863218fd0872709d4230433b803a11d419d855083e7103420481f283b30e4c46088bf03b222f24f5c15f16e527a6101889493cb27940d7888c93cb008c00b801d004243ea1a2c47d08f60ee41a2475b86521d6c4bf81ff114e186c44849e38792376a4f0c39900460e224efc6cb0c0d273601180170d8627324eec40708fa008c00b89db1c4a0de487549db95de2b8a08fc11f1119275e4d18ac0929b1b1427b422b881a102466c422784560c1c1134393929a074c0ea88de86ff0dfc1c9825a93a71b946fc41a788f600840d385c693a3055c67549cf8d92227a2cfc47b08ea167a105c20b0c21273636381f687130e2412d48e78d96225a46dc8db06be239a4e4c35b06b2230a4e3c46f002e025c1c88094800f16a400349c5912e0d6444c49c3913622c41b48896894710fc25180310826414c62e87df057a412a4e0c43f235e405a19fcfcd067d26f60798463207126ee10b80dd00ed26de02b8d92936b122c277909a936704c40b3901493630d341429020935b05ac6fe49ab805a11148c149a5925a1fea117c31105fe08ba4d1cd75178d26764ce8e2f1c71137e00880130a0e137c23b84348feb1034731401f803e044a27ed0af19ba13842eb84fd0acd1c1643387ef10da1fd433e86510e9a1c1437d833306ae1a6c4d185e28a2b1ac436b85149347072c17d49a1877a06a420043df8596089418583de933f0f3433e82cb127508f60e1827d047926766158ab893371bac38f475b81820ea43ad499984063b8a4cbc38d1aa5246e16c891a8fb70b2c1ec43e18caa0b241f087db0e01265669d88648cdf19bc6bf499386561b4a34fc56d1a55041e08383c30d3d0e561ca9250835b06b46f84991874e0f624c7c333071610024c1c32b07be356c8c0481589de15ca281d06d011d0c3618688150a0502c67a680b092ff080c22f497d90d23dfa4bdc0c1206125e60198c5c92ef00bc136808c800f127c00384bc92eb0e9c0ff83271e7925ce1338bbe92e31dcc82647078d121c1c338496f8d3e09724b5c2850ced1146018845092cb0fdc763468f893e1a3a4b1c5bf2211254e78a868912a5257e2368477127d256e8148f1892af11446c6904492a7387c7e1416d82da3c2a2d7c4e10b5d253e142863d1a1a24f46be494b8cfa25261fb87171d8d175672d886289eb122c29f85411cb6106427a85d48f1b16f429e878c8bab11dc23f8d490c1a175400d843692871fec12f819e81ff1c5c07f466d86260c3c0c4412d8ab604b2332c6650cda12020fec71d03f924f629f84771cd5221e13f81c3110e36da49bc7070e1e37e232cc4690cb11e8601687a0926b071c159912c92230a1c24a863d0cf200ec7908d17038636dc1c489109023126c2218fb48d3b07fc1608a5e8d33034477a4697877a0622280c50110ca1b4434b869910221c8a280cd87145e1c8c34e85008d83127c0518fbd0b85061e0c38f7909561b02497c7e30ffa1fa43b287df19d233ca496c81d08d63fbc2b2492b8ed247f203ec05708ae01f2494c2651751249e2218ede83b7434c0ed49258086127c01684451fbd248e222913f0fd6435a490cc310ced247631e84950901246e19c8207049524662fe84590b39245e2a387291412166a331c43f0fbe1f8c33187fd0b4213320e4c25704b207241a78eae922709ac4898b92922b19041a78e249227098c48985f71709244e12f80ff04ce1c5c5c4491183f20cd46af48879d6207e22d9c5b31cbd220631e8d171a66125479085f707821a7c33c487da2a20612416c4af237d12de70c84b6901b0a1c89647dd84fe49523ebcee322b91f4e3448f068f9f117471d42a78766030415347cd847636da3e4c2711b9d1b7e6c386df0e451f0e195819b1ffa42123c2c2ad02e11c0e1e38e9a8dff0f1c8ed46db8716437a06dc0db20d11ace06184cf0a021f5c073469f87123e72345c24710d5192e27091a48be3050475640eb81d60154029920e81d701e403d823501d5179624f8ab48b5f175c1b9459199d244f22c2c52f0b461a2a2c0c3ff1af515de2d291668a7700a40468e371f5114b622290d08a2b157437f4325864a2812273c13b1a4d120e222802d0086127c32984bb1fca126486887f903fe) (ReplayFast.packedGroup 6 0xb74080814308f6008444888ad115e225c88d82c710ce224c3f782db138e0fdc1c8837b111a044c44c81c10a9e3bda16dc101112222bc0fb88b1112e0b6c45682c7112604240a1824d11321b7435b867f05d22ee4459873b098d0b6e0fb8101112222b416388930212225c458835f049a22620fbc10102ee07dc16d81cb112222c445688af112e0b740e9830111160c941ab82cb13860d7c0d683b911310c964578325112d0c0608088911162214c43281ff10da2164449832f112e1ba444e8615064a229c44b88b106ae0b2c1af88990602190c3414301880e1aa47ff824d111e25fc44a42fd8d521cba16dc101112222c445781ff02f10b2e458889706de22320fbc1010046005c0fb847d08de19c40bb82cb03d23122165c10103af224444b81d7114907a617c88b08363160c4474143912222b4165889a8203050c4588101036207a408088b102860b520f4c1e905f106c616d81b11236081c0bb8017003a11d417e86211b9645aa17ec8b102860be408042db85b622c40808643120207ba16dc1b1028622c4080824d05ab22b432a889282fb103420389de8203050c23e846f020219c433b82d502fa0cd47c4417d836211bc0a1847d020219dc12688b105ba05f40f742d5828611f4237896b02030b541ab82fd028622c40be81b1053e05dc23e846f080e008c00b840905b6025c456889b11260b2412d834d190a320457b8c8917ee0d040b8843f09362d4c4578101248e0cac1f042db85aa0d5c0be8301116206c4126889b11321b7416d87cb10fe240437e42d585aa2efc0be8301116206c40bb846f002e0cd419d824d012e0cc4463836911850cee4fb88da85ab00740d8820702ee0c04125814302fa005c3a383c908c626fa0f7c2d5113505f60d8817706020ce448d88b1028611f42378017003a05f433886770c4222bc03c86db112e07bc1ab837b0d6e1b7444c41ef8776005c00e807903de11ec0108401035a09340898f15023d05f619c891b077600740be89c7137a10020bec17d053a0d5c1c5837b112e226436e86b7115d05f623e80231126096c1988379112e05f44574331977e3104832907c82fb0db47bf8bbf10ce0fdc5c9837d069a1fbc4468701024e05f2180c8b103960c040f481eb115e224c44b836d10910c1e0b88cb0860306c40e588b1081a10244528cd90d72229c66988af1dc61f4418388670da50bf60a185c085f3229432888ac85d30ec437082df90163dfa0d8c14305be082c0bb88b1116622544538d97110a2104434911f114a1d1c3a288af0d621b447bf8331112e222c0f586cb03620c041a2898e85bf050c16f83bf0e5a22c4174889a85bf050c45882df0e76007401180170042225445690fb115e1ac410582f9114e15ec39486cf10ca21bc41e8831223e229417e84b50c42227217ec40d081616ac3568559139d0be6358840d080e1cbc75f86a31132082c45386cf10ca21b441e87c710b2447c4528361112607a430386210c86227425a868084171034204820a85bf22c40a1889b05be0ba644a88ad05860e9c457832b0d623afc44c835d1fb50b7e2db81430e990366205840901b2143a0b5c47b08ea05ac2cd42dd8d7a1ac447141ef88de005c04a89c70359079e1be888c8287079c0a187391165050e0f388b103de0ee430f861b02ee1b5c0a18ddb114e229444a911f1bbe404a0a1c8b10d12079c0f783b906721a440bb846f002e007423a80ad015605c41038a21049a025c0a18eb90801050e3a1847b08ea1ce42ca868908de0fdc4ee837d069a232c46688b70aea15fc2ae814283df079c19c861f0c361d0c39c88b303de241c484890311e223fc33d8865107a361c88f91072202235c2bf88bb144223da0f7c61f03ce0ce43a1873911661b5c30d8023002e007401088a7115e229444c90fb076219ec432883d1b0e447c39383b7112a15fc4478a211141079e0bb846f002e1a4434481e703de025c449847d080e008c4ed81711e4d07be0f38689003a11d444d81ef015a0934458890105a90b6e36e83a506ba0d0a16ac8af11320cac36883a506ba26520f7c89b03ce1a2430f861b02ee22c445388af114a240419586d110ca20f43e382d5040e0b6c15b83c1116607bc44c42d798f6177c64442d5a23e22520f9c407081231e42ef8c8483df0d7488841e783de079c44d88b1112e072c8f088ae83df072c30f861b1162229c45788a51136224c358832b0cae1724368909d0bc505de0bb82b9081a101c45881ef115a08ec45786b10d9e21b443888590eb207cc16b86430caa181c44986cb05ba0b5444b889b112a0c7c1b4899085af05dc15c88b103de22bc35886cf10da216434188ac83e722b445286510d0507be23e802305bd05de458889105721a4c45688af10a621944368d8710b205dc0f987471166365c44a82d703de224a0f9c8910d2622b4457885310e21d6443387b9081a102c204873b11360ba43ed8cd9113218b43138d3d0a3e1464365888b113e401c44b41779162224434988ad115e214c35882b90046005c00e802121f61d341fa83fb05f2222c0f9889d03fe355c0e581770c2a22940eb889705fa1b3444f85590e0905de45886930e9a1d1445786b1057222440ff8d570676225423a801d015a072c17c888b07d20ffc1fd88ad10a621b442c8865065e101c0118627042a3494341845f0c86)) (q (ReplayFast.packedGroup 6 0x4541cc871f0dca22b403b8113022a0e6414e81cb06b205dc0c68023002e007401090fb1166040444b910720020e544428889111622443d3875906520f7a08ac0d900ee103420581ab1b8224dc08a86c7133605f208ac0d902ee063408981ab0816034403b840d1b822ea44e489370046005c3a589d30d8607e408a8181119e05e41d4898283030d9419888e10ca6237a0bcc8c5020e22e208ac8e306ca234206cc177022601dc398811f01b2186c08a80d100ee11ec205801d08ea05ac08381b90b3605e434c88af1166223c44f81e9114105ae0118017003a00840c090fa822b034403b8397200235340dc81eb020e04520a3c3ab074a23ca08ac023002e007401090fb115e22cc44c81010fca229206cc1b100ee05dc08980d108fa008c06c90010372041c12d40d9836201dc20684070046005c0f880d903b21b0c0e940d9822605dc08f81b103ce008c00b81f100ee1cc4068847d0816007423a81a7028e04540b586a30e1e03647ff81b904ae08ac34c81ed18820cc40d78aec83db234446988c91172232c0f4c32b092d069e011847d07110456089817703ce01dc398814702d60364344899a81b3044c0a3817708f600840d3811501b214920f3c17900ed074e3348606836301dc0bb8113073219ac0d886c3133618740d381091d3a05da0d8c07702260e64335829d023e1cc40d889cd0e3e1b5408488af0656228c0e99181038222ca0e9c905118223d412a81c1875621946c381010e4d06c603b8113073219ac14e81cb023e186c1ca81b111fa23e446e88fb06564604424886506b220f4475911f049a23520d8c077072a186c08983990cd60a740e5811f0e6205dc06881b10dd63ffc4cd81b90d5e22bc00e8475081611ec2cd869906561b444328d87114222cc1d5857f0e4906c60c681c1065606c446f88ed120a0d6480187bd05dd0706471890b11de0c7c1ac87d5200506c6195818d2302219443388711b0e1ee43ac81b111b205e40d388e905e622d20d8c3a507b60d6492788e4835f09a456f41ab91260b24456417d9752224c1ad889882ef044c03b814908fa2782096c0770d8e225a08fc0d11135044e08980230042005c00e90fb023e034444d888d06ae01dc4e988b3115e0eac3e1817d113d047e38980768227034403b8023002e0074010811f01f63bf444d888d21f6066c0898897063e0d9c6fc86af0d8a04b444f411380ee103420586c70d59034603b8d610046008400b801d00ee034444f86c5022605f42b590fb0a9e225c0c6873511660404176817682fb101c20584f6822701dc068889f0d8a05f4446846f002e025423e802306fe103420586ad08f60084375870902262b3a0c0c8b3112e040444c861902ed05f603b80d1113e05e6362810882ef3dfc4574109880e102c2b684f681a3034410b807708de10342038023002e102c00e80210e7e1cd43a088ad1166131c87d88af065e1ad40808f770d4e225444c86eb049a025c44982c7126e1ab436186c7139a22940eb865318b2312457484110f0a0282080c1c10361034627080770046005c00e802111220ce41058101115a1d0426390fb115e1ad4367886510da20f46c3885902122294361862100ee008c0108017003a1d0487d8735081a101c2058475113a12d43428ca50a4214ac6e089370d5a0ae434c859f01a205c437583bd035626840c041098416229c03b87351166007423a911f199a225418582d90776376c39281c10155040639f8077820222440848077116205e444a817711360b14449824d115e1ac40f74177915e22c4358810111220cbc36888651b0e01dc0bb8023002e007401087390e8622cc87d83b7111e07048838899049a224c0be837106ae0db444689a10666225a0bec6d70d620cbc36888670fde35446738515112e227c87f888c82f3008c00b801d00420afc44d87390e8622cc87d88af076a0cbc35886d110ca361c1db910b0382223a084c0770d2222c4080889100ee008c00b801d00421a24457832f0da62194436886710e220f46c387a90fde1d640ff822902f2042487d817d0e7222cc1db888f035e226488381c18af615fc06c88a0835f22c403b8739116605dc0d78ba90a2a079a0d7c1cb0202101c1ab81af03ae0b2c3548ffe835f0ccc17d417d8046008400b801d21f6072c0808891115e0cbc458817711361d2466d888f13ea22640d789c306d605f444941af97520f744c8819b112a223412683831126074c44b417d88de005c37883811ffe025414e4109839622c403b867d02ee101c3a18737113622cc1d583d913860dac1ae817d1126226445282d703e6093444a911f1fe901de080840d0816070403b8109112222c4456889b064e1d1c45786d310da21c442c87590fb6226469e86cb03d21a0a0d6c1ed02f90426237847d038204241c5867706f2008423d838d0226271c03b817707ee22c416a888d184a2bdc08c8bf6821307040d6833300ee0bec17f810903961abc44a8553115d06b60e0833300ee0704080840d0812224445888af03fe33640bc862703964632084c101112101de0808891116207040808143066605dc23e847b08de005c00e88ad02120b1c1dd8893131e0e2c7c4867105f222941268bbf0d7222641b186dd111a279487f901f035a06bc44f888f00ee222c2b78559065a2a8c37d821b12f621fa0e0c1f71162) (ReplayFast.packedGroup 6 0xe121d3c033074b10541cbc5d7072b125431e8d0a872717fc7b884f923910e3628d851308490e2e4088fb3034d0c06180838b1da22f321c5c301172a0e2c589838d102228d21c6cabd0ffa1d8455d81a714690e2e5ca8f9b19560e2c4088a9687173e6c5d58b9b0ffa1d841c4c1a714a10dfe38b916486f7175c07f4301860200cc5d3430186f610fc5ca8be3204a1fec3f0841508262b342eb90250ff6207421f8495006a2ecc180846316620dfc8df882d0cfa025423c8be70ce2045c37b913a860340943fc87eb19d210fc02591e30d8233bc2bc830121250dfe344898c86f70dec01680331495075e21f804522ba075c036437b972a0dec21f90250ff61f8420a85d707120dfc5154389972a0e068128689182d0dfe24a863d050e3aea1bec0871f4d0dee1bd8c6d16262a9421f83790ebe1f8420a85d7050e19f47f08ebd06c5031e063874e86f7467c3fe87611742295c1bccd07175d0dc604185850942191c859434f869e096a1b6d0c117790dae2c6858f0e95005e00b894e86cf005c33240d7802e035a1b2c0170e05036e00b80da86c7005c48e4361802e42a2065c0170195042e00b810a86bf005c56d435d802e39aa0f2c01703c90d6e00b86e686b3005c7b64357802e343215ac0170901009600b802484b30d2415a8258868b19fc8d9434387260b82081c239006e451c193801b020638721a0c71d033d0cee14b83398bee03fa0cfc49b033e097c7a390531b223e8c33e84e10b422e7a0cfc19f0ff6467c266867d0b42462a19ac29721790cce8cc8f28865f175c14280fe86571f844f743299dd6071c57d4327848e3e2a109c28f068e08e410983831bb10c9614f867d1fc90c7e2eb87cc862b417483187091ace15c2185c43f093610148cf917d0ff60744007430181d20a846a58ccc85f73ef489f42f98cfe09a437c84fc85e7126c25d87fb0ff220746c585670aca3e64330412d82be04b2177c3c71aee0ada002c36900090bb63448eca85d318f4490417d84e205f48f58eec85bf1fac3b082dda03a01ac22c852285b71fb453287f085b3113c56c42d7810a00ac022849b088610143fd87f90ffa33a43f5876119de3e448ae901d00da080c1d980c9044220643e28791108e182c2e6846b206e14d40b242d58056011424d8443082a1ec43ef87e90fc61fac3b287fd22ba407472c806c81633d6405842cb802e12541498ded0e2a07842dd893d09d615ba12ad13f0b462692115c0c304023faa114c49b088645f462e919f1fea433c2e486bf0ffa08043b087a5065a27c2105c0450936110c202885b219e45f43fd82170bae3f220ffd17d18ba1afc77141f99dda46cc0be81f7842e19f430491e883e71d5c07241c18382433a0f7cda122f907b633f8c3e83d7086c3eb41e9805a126c221919f219e45f462e8ff50ff21ff435f85c90fd61d842f1901d13e220ec061832d240d079e0fa8ea70ba6189a0ecc49b088645f462e8ee51fe9075e1008ee283a714ac0d685288383085c8f7917c837318c48eb41b18e2a12448c5825f1af23e8c23f8ec8835f057c252812119d506b63648e2083570c5439741a7888634120cdc34d04b906068ca825c82fb45742ec8dce82f309bc4944177828224fa0b5c12504e6023a0a3c12713a1050e2218a50825b168c924411f893613347d6842a822b126c60b84b8822700b41d7410980961dea083c7291ae1040610f87a081b30c4c70940d1826a369203bc0311e25008e0118441087e2a7a011ca9b088a32d2010c311066a2bea00ec8550d05005e00b8077081a102c399811f115e0cac00e86c7004222cc1d5802307b224dc35686d50dd61c8c44c888506b621a444991810229008e3ec8869023e264c4574021803a047c03b80170e7a0344010401d802e01dc39988b3115e047c00b80770e7a0eac00e81ab025a1b8416f8896803b22bc0118897003a25f4442401d823e0eac457832b003a22643918f7f22261a6c4328365107a224c305824d13d1008e08f83ab115e225c195835922250076457801d00ee005c39e88ac803b229c00e820b023e005c03b8733081a102c459889711220eac7bf911510da0d944e287a911261bac12686ad112a1b0c0eb869c8043050c1ca81aa803b005c03b8733023e1b1c206840b0d5a1bac0a386d5003a21946c38723116500764c9811e802f01dc00b87090e2237e200bc077002e11bc06c8097012a0e64068847b0046102c00e84750042102444d90fb020219ac45787310212225c0b58f7f0dd6041c12688650d3e223c2cd8895145e227c891875b1142222c28b8cd482130364080807708de005c04a80970e6222cc068889b073222bc33580230042007487d86c72002042438f888b113e1b540e091188203008c0108017003a43ec0688077098e040444b86c713a61d2a080c0d1113622b40808077002e11bc04b8095073204b41ac81771771036608980d8822b06b445241138046008400b801d21f6034415c80770202225c36389d31cd90406068889b115e0cac03b8f7f10e21d6466d8825111e2264083888d03360d9c1ee40d981a2226c06c84c7022601dc08a839902022ea45dc88ad02ef19fc49b8bbe8203044c08a80d902ee0634080812d00ee0e6444c86eb020e19bc44788a50752260c457412d913222b412682c31129040603b8359025a24dc06c80770226))))) (q (q (q (ReplayFast.packedGroup 6 0x16e02d838b1eca2f321c9c02b1e190e2e1c98b95074e0e2c5d343a78c8612cc8d18b3087270e4c5f4430585060c120bbc49302ed0e4e13b805a871b417c55543859eca2f2a13bc2870c7a124c3e9426f80560114221849b023e13343fd87f90ffa0e143f087eb0ec246b473d901d00da17848f241158e36443a084c71d0536463c0a080270611041e0228443093600b4266811f0ff61fe43f087eb1cf6105421486bf1e9103a62d8871521621a243a284eb020e2eea070c277069a432a06fc393021101e62f48cd880eb0d3413b8cfd04b5016e0708acd172a037c5f18be900b601d403c848f01d204547b38bb2822b126c8b98deb178103a622e90af091e116c2eb83db1e062ddc27083db0b52126c33f9173208a09943fd9137022e36741418bfe80f30f6c2478bf500f23d9c625407989360e9a03ac05b17d22f8c06f8b950b52126c03c807501d2123c7b38b2081d345cc6f58b2280eb117485784e1093601d47818b2080eb16a482287fb103a474458d405b97d22e545f180df00b601d4074838d022a37ac64c849b04de089c37c85a9075e091c20343af8966083a113c6f90b5243943fd881d1b16197208acb95075e016a074cc5b009600342d48065087e409492491e30ff61fe440e87eb21262dd45cb8247068e2e6452a80e91026118c3d48227128101d65ca849b22e604541c68075075f2e54025800d1809045624d804b22e6003408a8b7480b7016c1d783de880f09e44ae89550e821cf417543af875e0f841d78b5e87c303bc64143af8bbe0eba1efc4b307be2d040778c4280b70f847ad805b093610068b980759bd6326202dc3e11eb6099424d91730cfe00d420083f517f62cdc141805b00e910067ad82650b52126c82288030f3220043db87fb0f1645cc33f840516f604741be8631080211b4592803500a2381c6eb829f02960b3c4dd819c88032c945e48051095e42fc15a814b0b1a163c4d78e5487eb126c2d490450ff614bc3fc879b0f1645cc08e814f2286469a1f0c4b318b60f7e82f8b4c87b716a49258d5d0f763dbc8e84347851e04d41a3438d809616a421f83af00664094924811f23c61fec3fc81510fc233a43f5841319de424c422911e80f31174857848f08b600d40288e0500f2185c1c643bd8966417c59743b796e2417c65843a99696417c62c438b9eb6012c24d843f2296478c3ef8ce90fd63e4467780470af2424c0aa820319ae3fa43d7418f87d247fa03ac051006a49544ac846d0c46375c7038e7700ea1bfc30e8939066e10c206fcb9501be2f8c1c5818f14b62a5c1d483b7172a126c54791731d162a221dbc1351a4d0ea6025800d14d1063e5d388110ff233a467787eb22ba080c221849b203a1ff43b087fb103a3ee40a881550096478c2d4802b209a3cac110818f1e850e2e5ca8be301be0e2c1d48a51076e0ef21ecc6f91ba90ef6544860514890ede24d8b950b5241143fd881d093645cc2d48a8f1bd629a46b991d087532e545f18a5b07172e9c1c5860516610e2e1c58bb2874f45cc08acdeb1731037e24d8b95087e037c2d490250ff61fe43f08ce90fd6045402591e30d8233bc02385792126055410183bb1496452c52d4115972a037c08a8195204a1fec3f0914b1556409421f8033075e175c3fe87610ff21fac022915d097e01b21bcc43f008a00b4920915d00da28c420a41958c0a2c7a06fcb95022a0ae421f83790096478c63683a7099a037c2ef8aa51f3e06541c740df887e012c8f183a7099a467c019849b15460ea43ae87df22be104c20a80df032a17847c88f450eee1efc81543798c0a2db208ac43f093604542d490250ff61fe43f08ce90fd60de41db804b23c61b0467780470af2424c0aa820314960eee01692411cf63ce407443b7896605c458f4379a04a1fe43f58ce90ff61f842598171087e126c1d780332296176c20983790096478c67780470af2424c67282031026210c305437994860e2c5a943019cf610540d38f990eb90456636843f022a012c8f1849b074e1334552837906021d7c3ae81950fc233a43f587b1019a39ea1d3c7fb070a1f848a58aa2860300cc7cf906f0bbe087c6464115896605c45b58f5b169d038618083a701c22e5408a8ed1205e2b021d8c0131f490eae90d8afb041a08447754115a04a10fc24d868d048e03bc8178463022a00cc1d5804b155904568178aba81c30c041d380e1172a0454515868d0886011440887f90ffa1fac3b0915d15761824015806d042e18a45804115972a0e9c18080e10b5228ac21f868d02290ebe21f9025006645e2070c293172a1a347cd8605075e294424a85a909361014221804510221fec3fc87fd19d21fac3b0901d173600ac920806d01c2037c10c8b25010a1b048f18f97031e1f1449688170a6213fa1d7c4950936101421f90250ff61fe43f08ce90fd60e045258033082a104c2eb85db0cea18c451b80850096478c023909308d614cc4c443ab8ff61fe43f087eb082a394421543a786022b1c1d38f9b178d0e9e5ca8605087e125415c864309361a341d583a7233e44a45b48c69075200cc3ef8f5087571a3421f82b90c86126c2bd8b2b074e467c5d0803307521f7c1d243a999d21fac67780470af2424c1018fea874f10fc3fd87e1074e31b21c2c02d087e126c3fd87f90ffa1f843f587611cf6105480e915f0bc2) (q (ReplayFast.packedGroup 6 0x45c5d486f90cbd033e066867f170600d48638535179a2e9c5e0845d04ca1be409184fc819b3b645f44087810e29745d980b587262e9a043c00317d23e6c5e6406d85824132001c089084600345f18b83000601b401d818d0936101404380cd005a033c145823b025a467c7fa90cf041645f43fd8201016a17741be412d8cfa3f02067c15d17650336001806d007612cc066828b1d42297406792251661033e11c804b1d6a006c70e81f10d96265c175832505c10336001806d0c8612cc0b880cd245228da066c00300da2ecc0258405093619fc8cf8fe5019a1fea036c12d1706126c0168045031a05745d980cf02ca1d7c3f687fb20ee01b480e915d227e0cb410080c301ca1e040cac83d145e3f9a0b2c7e122960652067c18d02ba14d4067415d8cfe07ba064cf9119de15e484983b3040603240b28fe90f2104b6096815d0102291a0aec15d03710a4e525825581de2c7a0dcc6050b25057629a82b9019f2e9c043849b080a452c3ef8ce90fd61dfc7c88cef0af218cc0ae820319ae033c305412d820a00d40dc812d16ea3d6c5bb41b98c8612cc0b88b211eb62c7a096cbb3218e14d433f8f5b17321be4091826905e504165268f5b1495000e001810517d20634790813b039607a433e84950532070c1744105800634849148a5a819b06e41be400397c6000c0828b8317d2063424a8f7505263c740098117019a181429a802d008a126c202868d025a2cb40f08fc12472141410b86f709c201b43b18566825b14d40438254819b00b4096892f171e39ec20a85d709361014066837d0c623cba066c7750fda0332082c003020a019420783a5170104160c684b3020a2ec40b88b2f174a04b41808b8e820b019420783a48007000c019c08114b9000e259800302e23b6452e4003800629740798035137a118c029805501d605cc6f7400380062cb451b8b2b01e644fc3fd8b1f0fc200cc20984e120d5000e0018a59020a12545f24105806a025c1438be48007012c082812d02be3b6c00192490eee12542d087bf1546424c07991c0820b291c01a8ed71701000e929804b080a04b40af8edb1f4214dc3ba87770f161efc2bc90930b9a295c72281171066041400186e30826105435f86a0885700b4022849b0cfe3fdc8678c5d22fa1fe43fe82230d7e1fac3b0901d242a41da200ce4707eb022402d43a58112108c00681bd074a2a5c62d8c83034e1d843fe913f195e3f1c0088ed6874b29745d9864303ae19f41d28d07174d0e96016875f0fc20e9216ac2870c7a22fc49041bd837a2c9451b8b55005a190c0eb867d074a1fa43b28d07169906f60c682d514a2316c24d82d70976320c33e83950bae069c10f875d19d233bc14f82bd101a06f467b42d594ba00b432183f5233e19f41ca85d7082a249416a8c4a860300b4492830087eb00b43fd87f905ae1f8467487eb1cf61054677857909ca26621eccb531486069c5a543bb947a05c454141ef893612ec3fc87eb203a3fd43fe8761005a457c86780c3044607ba1bcd185227d0d1e37c92271c610d0e929866319250a565af8b551eb63a345a641b38b4206ca11bd0f11bc9075e0168ff5219e087c22f41c18bfa117481f8241006e01441bc415588c6415a0a8c02d0cfe0702086c1711951003602d810d03ae0034566413587b2192c52a400d972a44e4598804b17c6003424d8151026a30142008c83051608da09ac04b001a054412090250ff233a4677829f170604d45d9828b068e0d0a09ac04b001a2e0c677829f093645cc5e08295026a13120a8cbcd0b52012c21f9025023e49248f187fb0ff205440aa87e119d21fac677909304060eec52e41d780b60fd40eb8ef31631075e02d83f51596016c1fa8b9516263aa42d481cb1602075c51a43f59a422fa211bc3470205043602d8237021a2b321bcc4311b8504365ca844106f244e421584b3089e1814321849b096605c4641846f07ea0a5460281350219113e6579225155110ae40887fd0ec21fe43f587fb0fc2190c2d481cb179a12cc215817086f344e4220837917290e0601691ac86f312cc1bc8d21071a32c21bcc5a9039620443fd87f90ffa1f843f5876107020ae41bc844e870312cc1c0830688bf00b4221849b219e08040ff438187022f32220d1390882190c5ca81cb0966331c65585a7244a05c42668aa505721fec3fc845f0ff908de02d82371599117e3f087eb0ec20de2218cdb92242383211bc43108be123c11b86050c8612cc0b884af23be2a5a23ac0ef154908de22f8431172a11d411b447b82e22eaa23ac48f039611d440887fd0ec21fe43f587fb0fc216a415c8379179911d62478643096605c45e642378886123c2398b95046e181432184b302e2083c63e83d504d2475c41a4237891e11d411b8c9e88eb190c2598171178d117e22f843087b31be432c83d888bf44e4259864308be2f32237cc8322e6326222fcd1d02e110c62189139089f34845e54431972a10c42d484419a423322218c4b30396075c690838c83af13343fe87610ff21fac3fd87e1087e00b40838e7b082a13940eb442b85720de2212ce1f06ad04e62a18138881b1a241d7440b8bae101a204c5d707bd016e02d8acc880f1a245dd43df8c7a0a146be4139827226c21edc463048e39e21d7cbbb1c3e3eba1d3c171165d076601681d9219d0e2e12f908302f1) (ReplayFast.packedGroup 6 0x1fac6778579054207fa180c49b020a10fc018805b04c636448d98fcb0b4219f40d883bc85f312cc0b883d885e740dc8c94105820a2eca175cf531dd901460288249046a3d6485f4105979a08245d38f190ede21441318927005e041456b82eb22662aaa175c48b093619fc4ab85a109de218c0e4c5d70bf217a467d8660820b0ba40828ed117d104160828b9504c6126c33f915517c504167688be917c600bc24d89570b4219fc78c87690ff61db43b390b308ba00e46b68d13166233a424d804b1a063e4414f814b05d61174079803917ce3a741fb809b039235a41c3839917d6245c08242eb81e611745e08e9d02561be48e28db285d3249c52e41bfa2662e92072c5a9024e4642007c0c3010603943c08783037e003c26a875102422e820ddc1bb14950b8656b8a4a852b1be46c08db2845f1c1c757420980062b320fac7691fa507c640e91bc837b13e48dc41bb9da22e920d9c0291495069e24d84430052016a0c0c71912c905960018abc816b06041a98eaf0072106c81f8471016a396a0aec2c11d9d054626e80290886126c42d91b30ff21ff416b8e8e82871fec3fe87690ec2373c1638dbc824700a4221849b219a216c8d987f90576412a082ceaf0a55021e0d98b9480b709ac1a240038006124c0438d1d020a000c044813d00b504160438e570005021e0018089010e391c02d84930fb903360e1827f006a09040fa8dd90bf60bfc117830f056e485c1aa8df4810f021c21f844314a210f48938002810f000c04381370a86124c7018087019a2e540828164819b12cc066812303e2000a091c003010e04dc0918e47092637941fa41238006021c09b84931bca021c044814300b6000c25984230cb6048a0a1c0870112050c32d805a828703345978a3707262c7a091c1370a860a1c1b18da71c8212c2066c0cd010e000c086c13709260a1c04c40cd8006021c09b84931bca000c20080030926021c09b8de5019904168e98002819b0434066849b174a2f2c52d8bb1034e0c048f840cd8112016c0c6810d0006153c08280cd176504360018087026e349a05ac0bd021d018e0868b6a801b04bc750400397c60224211800d000648a405a4003800602d40448423001a108c750812f00c5000e0448423001a048c0ae80b50006110c21f8a951e4204bc4404003816a000c0978f2117d2048e0448423001a048c0ae81428247057405a80030cb6048c24d8a37164a05445904123809604bc091829f046d048e0918fe482bb02d46e9843d02b902d60de81bb016a10fc211843d011200342218295152506ee21180b5087a0224006803d041206ea0dec089084602d400681bd1d1602040a1417582ea03aa14ac035041326f478580eb01e6082402981759d3a37bc744817302e906f60de80b5087e2f320a1c43f0285082e29785a3109642ca0dec0b5087a06f466e85f517d106f605a8089084600340dd848f1c8a04ec08b9035176610f45c1853505f22f020ddc0b501f7110c52e40b581f6021c0448423001a196c59581bd016a057407d80870112108c006812f2292021c0978f1d0cb62cbc043812f0cb6082c8a587e90fc61d943fe84cd0b4206ec06e89f11489082e043865b164902d60ae80fb010e0224211800d0cb602d48088b2f010e0224211800d025e196c14a41bd810e0224211800d0cb603ec58f415d8112108c0068087025e349a07dc089084600340ae80fb010e04bc78e8be8825b020452d40fb810e05740c680fb025a082c0de8087025e349c8a48a968417057491b812d974e00ac043804b093604bc13c8099012611c42398013002a043c12b814b053e41bc7f28217025906f68a587df24a607ba0aec15d176503263ba87ed0191057610581bd031a05741c98ba1010e04bc6ce825f1fee1fe467487eb212619fc7fa804b1fca0a843fd8d8b103a0e4c0c6808501f610146f580c90b4640dc27d86330c6a182c41f8b990fe61be41a386bf0cc105761c9815d1735082e5d98087041640d452e420b837a2e9c7ad8bcc837b021c09782e1037a082c7918c948417063404380fb041631cc66481a705ae1d7489f81ef99d21fac06441bd85c206f45d881ef175d06f65f482e100ca021c097809d1e3e0054406829f19de1ddc3b0904f037a31b2170c087025e0b8481a8f2315550b865f4809d010e40440de8aa48417021c0978f2283df01941d24165831a0fd2043c1ef031a059404384930112016c68e8bb283e32c84694847a83df021c5ca813d092639340b28bb28373121c5a94165810e473c1fa80871eca0594043813d1c8e0634249854f03723794066c49b0cfe12ec3fe8761085603320dcc165010e04f472382b909263794082c10514a105960438165081e3e6c1c24165810e04f42498de5057212cc0b28307228a021a0b2c087027a05944a98b2e82cb2fa431e8087027a391c78f8287004e005412b829f19de1dd43bb87e10ec2033418481091861021e5f1800380063a2c043400380062f32031cd1d08e63724145803b0c0a070c7398ea505521aac3518887047637646ca82ff06260fe405f861d004a45a403140cf85064952043c087000644e45e640cd87122e6a05acbb3019a02d452e40cd97d23e6c1d240878112108c0068003010e033424d80cf0976048e33f8bb2819f03343fd881d1b16033c5d58b97091e349c273845d02f2))) (q (q (ReplayFast.packedGroup 6 0xe404d85a9024e332c6098075177a45c437c91ba816b2a9401c8247005e02343b38ce91e5a06347c8814b19de0a7c22c80030d26026c608807522e205242f480b4806700cc02740fd815a013c15c80fd0886034c5ca810504da067c34681d683c73d5c6fd812103de1d720ebc9491931067e02782b90886067a07ec04f015a03ec01781e301fa07ec12f8a510d1a091c0408b951fa61d9c6748cef053e3bac42682e3003600540e381d683f700bc046876719d233bc14f868d04f63bac426801b002a071c54b824705c6075e1dc915681fb03f40f1804b005e126c54a8081172a049c7e98ceb0ece055c3f58cad08c6075a07ec1e30096126c3218fed0ece1da467487eb0ff603f45ca8fb50d2a10f424d8a9703ae32ba0f1c02f00062a4c04081fb195208440f1808a8423108c23182470ece33a4677829f0d1a0ca20fdc081172a118c025849b0c863fb43b38ce90fd61a5465381d78b6e075a0eacbbf02fb0fcc15682a505ce085c33e90cc818b3b3455140ad809e02b407d81d503f6084476680c50cfa13745ca817d046625dc6e78bbf04be40b2119c0450886126c3c440c589ba2e5422180c484233b341088cc90cfa05f2108c443005e126c8d98271199107ee5b68ecd03f5083602287670ed61fac3b084851b7a182410b862883f711640fd8fed165d07ee26e8b95008a110c017849b0ece1dac3f58761201905f6022844302f90756056804f01f600bc01981d501de07ec3468a7909c21324045876d1a2611d42d485690dee3c147c341fb809e00cc0fd802f024e16a47e987690ff61d9c017849b232219f4077845908462aac156827106e22aa425785b7031e02c46888afb0bae0c64188878f103e191c0a5817b1b8a29a2058c4af0466091405841fb88ea013a0eac04f01f602b4019802f03aa1a3476885f514f2123452084e11e0a19c42648fd30b521bdc72e41d5809e03ec056803316562914017849b024e16a48c8867d08b2091c01c842301362dc4138921b1a222bec2eb8211041a1e3c17286f916b100ce0198b94816f0ffc76240ad81f6013c05681d509ba32aa056c04f172a02dc0fd826d04be1a3414680a993aa15f4156801b05ce02b405483f322fe059c787428d8d1a25245ab42038b4632ba0fdcb9501fa110c0228eed042e1a340fd40b7816e020454b8045088600bc24d808d0ed21fec77684bb042e19f40fdc58116bd03ee02780fb04da09c40fd913317d107ee658868d0c7a46c464c40fb979a2b5c017808d093603ec6c785a114ba1dac3b087670fd6011416e40fb95ae03ea0ebc2470d2645c490d921f0c121b24742842e83ab2a5c0778b5e833f02dc08241658936414486784990ff233a48814105809600bc04681fb1dda1d9c110821919d233bc1538f9081fb020452840c5805e126c8d990cf04e209b410b880f177d02de1388bca80a301142de849b10c617e42f48d491cce045c6c2876705be1daa027c04f02ca013c5cb81050062013c028819f01fa02dc7e5867d04be09b40628ba8833f014402781d7020903f6082804f00a2067c0ea826d1752252c07e41d581fa10fc24d867d149a41d43b587e313de175c3b387eb0a762f6c24240fd887e126c7a38551230e25e412f826d022e175c0ea84e11752433443a8a3d150a04844d98a60818b10fc07f87170bae45fc1468343082902de4e08fcb009600c4041843f0936461c8cf897906161fe42698ce90fd633bc7c885790406031407e80b7108e33320ffc43f0681067e028804f020a067c0ebcb9501ee038c5d7419f80a2013c082843f033e19f44a49091175213841369052833f3d1c8c3825f04da175c07f8ba881c710fc0cf4051820a013c21f88371761013e104810500a207fc02780e31f95013e082804f03fe12cc24d843f0062016c17c82e904ce097c18080f7172a075c33e894918a5075e24d843f0062016c8c381d70bae03fc53a430180a207fc63642e9950207ae83a876b0ec21d9c3f5843f20a61d4c35f849b0062016c0f58fa883ff013c1744051809e126c082843f0062016c02883011f9607fc12f82bd058e33bc3ba87770fc21d844f78fa90bae465c53f430180a2126c082843f0062016c259819f05f305c45a54051809e126c082843f0062016c78c82630ed636448d98fcb0ec2168433e81b105f1013e082830106120144071804f172a03dc63640e384ce097c24d843f0062016c00184a3138207fc15e8cef0eea33a43f087f913de13342eb855b061e0e8a027c10506020c2424d843f0062016c071867d087e03cc2318c6d009e13343fd87e11ba2269a027c46301e612cc20783a91ba203cc23185a10062020c21f849b080a218420985550fbe1dfc3f58e8720aa13e42148427009e18242e6860b0c4a20fc2f381ad0daa18da071c4b30936041421f803100b6103c180830907520144133825f010610142a8918718ba1afc2eb818d00ca0c3c2ad85571f76172c2f1883b0fa21e1c43380e30cf603cc23189b8861f03fc6274051820a0c0424d843f0062364483a91b31f961d4c3b4867d0bae1fec02843098062126c21f82631f963c643b487fb1b2246cc3a985d70cfa01461848b9522522e542d48b6d198e01448b84309887e414c24d90971b210c06082843f06020c240cfc715033d0c2624d843f0062016c63941ff887e126c8cf87f919d2) (ReplayFast.packedGroup 6 0x1146de82c700a102ee104843f1e52175c01080a901fe296a054c43f0412405c3b387690ff61dac3b08f2912462182010c0bb0152000c211827508c608e401b8e6f1be61a4c2fd802105fd02ee00180a91cde17ec2f58289047200dc6f9823d122a070c8ac8e4b0d5a079405d831b055214e2054c165000602a410487cf17c617f41208037025636e45e040a98152059400185fd08ba0904104849b01e630a470e825f011e1d9c3f5824101e630a474480410c5502a65ca80a9093608240018037048205942fe81050ed21fec3e78baf0c8a4392054c1650152000c104849b0cfe09ac083808f087a1d9c3b48ce90fd61fec82285a102d6012c7c8814b048217f422d846d08e218ac2cb8ccf0f9e2e542d49141198d05ae0b2816b09360824054810704d6023c3b387690ff6000c2fe843d048241142d087eb01e630a4020862b20a905ae24d820901520594001826b011e1da43fd9045172a16a43e781c1165505965e6849b087e02a4104803100b62eca0a8c6430412126c259843f006204b60b8805b1641038607985bd01c204fc1f281b4820f19fc1358502820b3c4404740e381c6082207ec12717c102a60548be881f7049c5f140e1848200dc23180f31852412402a83ef05ea0cfa06fc12b1769034e92989ee818f1c247a740c58bee000a05cc4eb216102d629f85ee815b168c2b040a99d52000a03cc5ed083101d638c8814809f11d45b6403393662fba001c0030411003e346827b0151000e02782b90936003c21f8e170062000c01980450452014480b907500ea40cc4f981070fc206644d389ef0d0641dc42b875d100e1fac66f848480eb2e54027800f087e028400180330572385c028907504be00c470b82b9045219f40548ba480a310fc24d87670ed61fac3b087e3090a3ea48af89a713de080419685c90d7e1e92019c003009e003c21f82f11501000e007843f0062020c24d8405000603dc01980451bc20b6c4f9826f08521da43f085a7134e27bc75585e103a2031c3ae4033809e003c21f800301ee385c178803312ee2a9452d81ff151d00ce02784b3001e10fc05080f71c2e0bc43b487fb22522a941c680e91551000e0078b95000600cc4bb804f001e10fc050907504be02d483a825f1c2e0752019c2db087e126c02284290ece1dac3b487610fc61fec7d4915f134e27bc11080c31246133c2f088048007013c007843f0142385c17880330006405c83a8977022e097c03a901900a2291a03ac0b5154501460b3812d202a293a001c0030ed21fec266919f0cfa168491d83ff24721d2c372872f07920f147f982b1015e0b9c0db801908ee0e642e34033809e003c70b8fdd0259003e019800f1736014426e8075037e2e8203ac00f00a2013c0698033173601d46c2816b023202e458f8b7514922e6203ac0450886126c3b3876b0ed21fac3b087fb090a36f40fb84ba80a3013c019800f173606ec170805105262e845258423048e01d40b590f904be1a4c1238b9922e2486c03c853880eb012c24d87670ed233a43f587fb1f2243940a5867d03ad01461498ba305c2012c8f1843d1742049c02580de801f00cc062800f009e2e5403a923700a2038402780ad04be2e445d240ad8886013c15c80ac81c3110c5ca8083009e0ae424d840501c2097c636815103c619f4324821707fe0b8c14f8cef0eea33a43b4846b0ff236142aa84b880eb2e54027923700a200a4221849b08b201d407e825f1b9e363c8a785a30cfa083463540758886020c02782b901c201d41bc864902a101d6139825f0052110c0258423172a1014627807517e605943248fa081c3110c056cdcf0ed20292007c0c5009e2e54019800f015a020407d844309360384346820d1b9e097c5c840e1969648ec63740ad810203ec070810504be09cc0be923b015905f613980290106126c2028b49168e2cfc70a8b330242064c29a885f20821d9a082c029008a110c24d81f881f729f491d8a3a801f2e54070923701f6097c00780fd8886020c07e83790c623a8c5d240fd972231aa007cb9501f609cc12f840501c248dc01480450886020c24d845901fa04142d1913f06f249043fd87f90c9218cc3f58ff5219e217c80e8201065a003a082c17d189d03f6139825f0106108c5a38b3f0b4644fc1bc80750ff6193c0f88b3281f7038491b80290886126c6c785a318d90146221805081c30384170805180520142070c44305c103160198b9a816b1a3405440ad82fa2ef2019c04f057203f405680fb09361164019844301a62e54082827104da2dfc16b84bb227e1a0c1ff81e310ae217411088690eb21b4c1ee8a2680eb0fcc098834d073e0e6c6b28693004100ce07e8459009e02b402580fb005e126c019825f04e209b405a8b951e5a01d409385a91fa633ac8c887670eda052c0ab867d19d21e5c677829f018a3b345df8a67154e152407040c59da2091c01c8bbf05c60f341f183ed034a0374824407584da09c422c80c51da200e45df8c0f013601d205acecd025900ce07e804f015a03ec01980b51d9a013c0cf802f011a1d9c67486951e5a3e440a58cef053e2aa42d48127031a000c53485490b6e03840a4891e833f126c8aa867d048e00bc046876719d21a547968f9102961fac025819f03af47a4740845922e216dc2f485990a421ca4757419f8936455433e8459048e)) (q (ReplayFast.packedGroup 6 0xafc4ba41d588a61e320c3d03d030d074622484f4839f0c8c35941cb858225820e0c2670ea506fe1f583fd01e641220ddc6ef0d5a136c26c852681b7036c28741b980ae115469f41b788aa06620d3c955057a259a0cfc3750b4e262a0cccf351f1e0c6a012c0d5004906563628d428323169c538408582c202120becee91dd905ae0fa882682cb0a4485b4163842e01a20a3c043028d05860af85a31f7d021622284030056010c04285a3227e3efc3fd87fd02c2058c3f087611cf6105482684e3044208640e78fb082bb24ac81940ab90fa02aa0a8c43d227d050e4ec913e825b04740a684a50b4a3fe4091c7950f261e2c674903a823f046c2d388830f264762082c49f02ae169c2c440f784c61a3a071cbcf20b5034e01a80d08193168c2978e1921650316142834e8177125414380bb025e026205dc49505a902a61a98d70814b055c4f5406b892219c42d7856e80b3090475340518dee3b1a025cbfd22ad01160c98fd316e5008609d8f1c8007000c0258cf10006012c7348209004202ec0d38baf0412008401484430096020c001849b080a3f5c03580450152373c0288193025612ec25c913f00b215540628649014903165f48bb31782180c879406b8936082401084430176069c035812b02423f5c5ca804b000639a45d48b2124222dda05dc04b00063bcc5f440a588d60322043cd15052901d6096808e8043008452e40638b7601d2025c04b1799016616382bd1bf61dcc67740458412011422180030396126c3b3876b0ed233a43b087fb19de36f425d82c1014901461048dcf0886000c0e5849b204d012e10480630886000c0e5804b034e016402580630412385c23081a71641012e0318443041202ec04e80a1041202ec4e0811700c600a4221849b00961fec4f980870999012e03180bb018a01440258bb0818b082401480030396048c11440bb80c6110c10480030396126c06982b901761d7c3f689f31f52457c80e8485065a080406180f68177018c06982b9017608240148003039608a40628051177e34dc092883917290146031844304121f844f785d7134e1afc3b4907504be19f402280510a9e020c00181cb093610142488fe10cea113431885a108d6047c2688cdf101213a2069c0c500c6082425980e30ed241d406980630886082407187e113de175c3b4907504be01447b081ba81c7110c10480030396126c3af87ed13e63ea48af901d090a030c196820101c603de11281f30f55038e24d820908861fec25d875f1f52000c0e582c703d5034e5df826703710316104805103fe2fa2031c0c50042082424d843f0062034c04e80631a6e2aac02d8a8881a7082421f80210936018c069804d1555034e01884b302ca0412031c0e300a301445f140599f960294241832a8097110c02582090246249425181431f9627bc26682c71f321d747d4405180a2018c02c8bcc8153110c1048d8510be01ac0ae8f5680b3110c24d82091fae2704923816b00b233a467780a90906034c0f740a98886126c1048fd70006072c0be81e9057a02a2031c19f00a20084528809d041234dc10489c100b233a47c8814b19de0a7c010843f248e291c07b8b95025600c4001849b1a6606445d4805b177d016621f82090fbe1fe44d3855b099901460288cab00a22c94104806305720164035844309363f5c5ca805102a2048408b84b9227e168406f83f31f8a06dc0b38c0282a3018c02c8443093608247eb8b95008a000c3fe87611b7a085c4f3406b841200a402284430006072c24d8d850ece1dac3b487eb0ec21fec80e84851b7a01ac89f8201065a030c11281950f450166062805180c60ae41048003039610fc018804d00b208a433e80bb02a2066402890750476097c7e04199887e013407e8b9482a3018c21f820901423acc00140bb8412000c0e58051202d016602c843f00c6082402680210006394c5204059887e018c104804d057201640be80a98412126c0548003039603dc0f4843f0ab6168c4d387df0fd21fac3b2901d090a3ea4115915e80b3082421f8063009a008405d805914b502ee0108a3680b3082403180f7172a01640014063817632ac05d820900c6037c05d82090966054442f820f04120544221849b1b0a01143b587611b7a085c3b387eb090a182442f867d017632c4901800282a3031405dc0630412126c21f8031017605440cc805b08c22ea40958b4e8333054405d806303322ebc1048003039607ac1338c9e833310fc10480030396126c07b812b02d607a40be8ba9058e156c7d48e71134d054605d806302a1059602d83ba82a30824010812d954a04ac527410582e2290a05dc209006210fc24d84b30176190c09640bb8412405c00181cb017604140b240bb833e00840548a5c80c702ec0318209018a069c5d540c58042294205dc15100c702ec03182091346000c3008bca80c702ec00184b30332018c14b819f037619f406290b48377000c0e581d8833f008452b419989660e9c0018209087e126c0b5825f067105f645e820882d7414c2ad8d90817702ec5e3820902fa2e540b5885f0cfa2524259830716b905ae010816b000505f60108209000613740b5c33b152902ee00182090aa210fc79485d70cfa12cc05d8063052e42d20b2c1eb00a102ee0108003015202ec14b8a5a820b082480b876b0ec2154421f80030396) (ReplayFast.packedGroup 6 0x53c50341fb800619fc003815717e2099450341ab81b601d2067c52b019e14a20c5c13b1bd60fdc2e2845300aa3b1c864870b1cf206ac926818a81b73c2406d41d38e9a0efc3a240db806a171407984632122415491a80cf89ae036a03acbdf019e001403a814780062f0a03acbdf17ce033c104849d0062000c03a8956819f2b3407a80cf17be19fc5f3849d04d600c44ab91b30b46169c21e922b172a09ac83a876b0fc607ec63640f5800a2f32067cbdf0cfe2f9c06780f5026b114c4c68445146903d633f849d04d600c404f89570b462a92067c00516022f9c5ef8005195612742d1895700522a5a063c00317a902fe22481fe811f13bc24580c70ba9018e02b826e80a31d2c76183cb0369012e0148146800b2fa40028ad700a200140258bdf17ce08f45ca8003011e018c5e8408f891e033a031c67f21161fec6c5881d0006169c0318bb680a3012c10c800580963d94047804b17be2f9c002800317a22e5433f908b0ff6362c40e85a7026a3be40018bb709c2032408b91a8800b2f9c5ef804b011e44e433f849d000602fc82287fb1002362c3ce87b700a22a6462f8265043e0b4c2738c9b08b233742eb80050cc1014624e90450ff6362c40e80030cfe018c02884e71515014633f849d208a1fec6c5881d00c614bc40087b70006139c6268265043e0b4c1e680f50bae014433040f583a6045c69340bf800600f4247867f0b462a6462f8459043e3a5c35586a301ea251c1258319040a081c1b081e9017d074e66e842109c210f425b408f809600f47b4808e835b02940c18932811f012c5ef867f17ce127404781d31a4e045c22390af09c203240d690450ff230ec5b685911549074e0258be717be2f8c22490af09c219fc85981d30ff6085c40e80ad0dee3b1c02a91e90c1e36c20e9c67f216603243fd8801022e20743db8d9d015a097c37b82d3079a3b1a0d6c5a317c5023e0d6804a80c7484c325834680972f7c11982090466012c031803917be19fc5f38e9f1ed200e404781d3135108ce0258bdf0cfe2f9c24e800304ea08cc5ca85a712b62e720d9c289247e06ca119c06300723da45f38bdf009609d414682910ed208ca148c67f0ff6422c61d428d84d619fc24e85a322aa256c5c2427597be000c135804b00c619fc5f3849d04ea2e548aa8ad717a106ce28981b322c509d6748806280972f7c02580628413000c58441b388da10d2025c04b0323000c5eb40758b462f42031cbdf17ce01d40318003161228d422381ff088e127404790450ff233a43cd8add227a2ad4870852f1625023e2d382d880c72f7c03a8be704d6000c33f849d00c62e542d3915512ae26a401485bb1531018e33f826b12b222a4455808f053a06cc0c885bb0412018a0c8c49d0322256c535915514f506ce33f88ab1152111c047849d1a9e00a43b789570f6e16842d185a703fe306410f90ef128e0f340d9408f888e09ac24e8e3b04ea064482287fb0ed2023c2608a570ed209ac33f849d206e455487a8631098629b20c8c5a3032109d62238e3b093a00a44ab81958b46169c61d40eda13e47cc67a407597be2f9c07680750cfe0654118c181053a2b844ac4195800619fc24e8195160a168c0fb41958006065465d40ed81da2f7a0ffc48b03fd03b603a84470b8a03b414e8ae10ea903b622385c507ee3b1c118870b0bd203b475790dc847f171476387c1046108ce78c8ba0846318bc0d9d24d1d85065633f849d0b46256c0d9895680eb00fc11885fd19e2116448c841d09da30cc2398217000608cc561867f04d601d43b787b705a60f3476390c90d4a0652119c5c507ee08cc860407584d6373c03a4231888e0eb448c805508da11cc27984ed1866071411f823104e908ce3a68a1d0e95074e28d900508da44aa012c05d213e070c908802482d304ac119411182d20d2c08841bb895a427c87485110a26173c0dd81d28433123c10c4289a25611b401c844b22f6107a0d4c44919ba17e424783ad09ce349c18181a884eb17143568275033103d618980f5214d08f622e90af0072488a025c0f308ba3a242e29091007206e411a805715ae14340258db11d8e08f474b8d2b08da06da13acdb1047909be286804a847b1cac3a5423984ca09ac5724233a4260a542eb910484573abc2ce417588ae48aa076c3f70455015622980ed0a1a3a22029c035137a03cc784846300aa014c0ba41a9895a0174804887910f645441598da30352185c19f422b9b823b1a114c037048206e20bbc5bb02ee11dc0db4225977a001c6f58c06844300d47c241ad891e12b422490af19ba017421b860d213e06b428985f903770d6c28887450dda06ec15a421988b648fc89542118b760a740db820912bd08360018bd284131c64100c3910e9906de22989b71056141c307860d1b821d341f383f1036d07fe43184ef1ed217a42fc80c709be1ab20c5c18b241907ee84a8f9283f3138474241f798c62c244ad8c8683eb00b4222917c83e704dc248809883e32d6489e8a8e82db05b443c41ef888a364207bc02f01ed079e2958ffb199d069e2fb81e68263069c4d44111826204420e5c93b03de267c0e541ef93020afc4b4412d8a6a04b20f5c4450701061e229818683d31aac50d40bba15602ea063c541018d0796344894883c712443e940c58c82031208ac491022907662488e3483af)))) (q (q (q (ReplayFast.packedGroup 6 0x874166405584d62f72013c0730176009a024c49f16dd009e0398ed1004e11540398055009203cc2e2871503a62ff403f409181be2f1a013c07301e617142318e891d3a135c28784e1062e0c647618afb079a085c02484910e2a2eec4a981e10e8a175c333811704be3afc91a80eb04ba009c14f809717562b040488d190599025e25484170fce1edc1668abc8093171407984631d3a079c35186c503a63f62005c4a50b4a055c2978e230252206c4118ce90f36002c3cc8f33008e029c2c586350342012480983b507a501ce0028bb280e3000c57840639d3e015c22581b280a3000c5d6402388da11dc4b1400581ea05c40318b2f000a008c5ef806317ce296c222804323c62e52011c071004648045ef8be700e2018c00280230b7e1274555802d088a249473d84e10de6479c837815f1829008e5f3807117be018c00280970006008c028807308a612d45558b190086070413385d705d5008e0118a9b160e24944d384e120e22efc1338f5e812f06045df4051893a000c028845310422632028ca9b160e027c0c08972803f00b4296400580c600141db801f17be018c0018037048221ac5ea401f97ce00140388bdf00c601440b880970186007c0bb85bb026e2efc05280c703da047c60a40c7826e02940c18edd141d030e0b88457042216ec3aa833117261c640db85a702ae11b40988931243a0bba04bcbdf00c6031a028c0c708ae16fc079909100aa13c490f823517fa36c40e9856d00a1018e03880970926423403180c317be19fc0b8807117ce036c001811b0b76114c4d4898d0b4e111451c411b947e3cec5a14063818601c404b849317be19fc5f38063027a3794038809717ce2f7c33f80c301b6018e0b880630359036e002807117be025c0618171027a124c33f80db0236114c08e924d00aa06042df8ddb1d860ff414086a91d2a0c5208ec4530c5a39e4306905c8237114c02a85bf092645b41bb86f70e2239e492682170b7e376c76183cd07fa092c14081c70bae382412b825f0f69036e00191cb1c92318a061cbdf012e01c433f8be70186169c2dd89a88187391c5ca409797be025c33f807117ce16ec4d485a71729025e04b8bdf17ce030c33f81350411030e33f849d04d6027c52e40998006294a04bc099012e01c200cc0f3003230a204ccbdf0cfe08c4038406382e2474c2498f81026e004c04c8fcf1a5a19b406183190496278c5f680628187062434b924d0185033e25285370236033a03ec24100f9033e09191d881870f1c0e54063849a072a00fc057092600d423185bb0186418490f86170c0e092411a882b246618fc2e887f508ee018c06a835123560d9400f40c38b763c5c18a4097848200dc0dc85bf00eb00dc0798c2908c6006c067407180e22fa2039c5c508a620844c34071800a01c4655807317ce2f7c03a867f1156036a039cbe717be01c4002807500e6025c0b080c30cfe42cc3fc879b10021edc2d1849d152e316c132821f059e0a7c22980ec818719fc85988010f6e000c24e8a91172a31548b98265043e325c16983d7079e42cc40187990ff21e6c00185a3093a37ac1418c011446053c08e8fab23f21404061819c82c312740f88b5e812f000c04b82211941025e001849d02c2025c0f8c67f185e45cc0038c991bd630120b0c49d172a07ec8b98c9680e72f9c5ef80710cfe001403a90b310021edc03981610cfe051c5af9009053e2a5c8768c5a82c3000c09dcca1012f08845af407397be01c4002807500e62f9c33f90b30ffa1d8440087b70ff6362c0028a9718b6010c132821f24320b4c21e83cd047d01ce784814680e32f7c33f8be700ea05c4038813b02c2000c0398097148208cc5b04097807619fc24e827f0316256404b8a7104d211cc0ab8a8d1bee24cc6f582ee80e701cc5b640cb9b6e37646f5919a80e719fc120803b04fe070c6db8dd90bf6065403e80cb1b2a01cc6f58183014a281c50082c5141506560018cba82c304ec038817117be2f9c03a8161000619fc24e819514822d8401681f5088a31742eb84bb09c21ff40d5c7610b8a3df20cac49d0cfe295c0c5c02d03ea11148f690d082c3000c6e4867f04fe25641348f09193504ee5ef8be70cfe01c4201807501b722a4179827f1d1a256408b864f041501c65ef813b00e231b479d8aa480e304ec0b88bdf17ce01d406d8c6d0cfe127413285df032a41143fd87f916da30ec6c587e10f3601c43308f9308d218d431986bb0d42041209dc17117be2f9c03a81ab0276058410c867f04ca0a0c4ac41618cfe42cc3fd8d8b0ff212740ff8453131a11140b08269044e484c2ef8a6a82c333a40f88a6c827706ac5ef8be702e201d40028161027608140c58160840b19fc1028a750467111491042058cfe42cc3fd8d8b103a168c90983470822488209dc67f21661fec3f08d8b04ca3cec2ef8f930cc2484c2af8a4f02760a0c4e541618b4619fc00190b30ff6362c3f081ff0276081453b8b4302c247da102c67f04ca177c7c986610b8a157c4f641ff8cfe42cc3fd8d8b00062e7433f8f3b0bbe484c54541ab97be2f9c0b88075035619fc0ff8205043337ac5a6867f1836081e0038bf4840b09941418deb0306281c5ca8157166107fe24e867f21661fec6c58bc10cfe09a411392130bbe306a0fdcb95000619fc1418deb030607ec5a18b3904ca) (ReplayFast.packedGroup 6 0x39a463687c90ece33a489e908f1876041c60840738c86111c589802900e62db46638dcf00861d9c3b58ce90ec244f40888c3a80e739a41388273189d014602880bf16fa2f82028c0bf1d9a2efc5888b6b198a00a402184491cd231ac4bb87670ed633a43b0913d022230e2022c0f5149a03d4028804501ea2eaa022c0f5008a11248748073091e337485785f90c2606ea039c4b3012a01e42a78f73033e112484f850721d2183c30684ad00ba402443c915101d646240568117133a01cc1a683f11b82186c1cf839d049e0bdc19b86ad1dce1bd439b8987121e019c4a240798892427c28390e90c1a12b4897807909e63bfc77380ea812b112484f85071ee643a4307860d0352030c8048095222e02b204ac167012a2ea42e290471b8247547e640ad826e02b204ac137012a02b605690b31925030e22490e90c1a123489785f5045d02b63fd87691b0a2be204ac12b157901e6246863b1e0a01e2025c2fb211d011607a8b5501ea01140258d1f091e00f404a80ad018503ce0038bf881870a0c2a78144815b0114247803d012a045c0798043089242bc2708c271ee2324a025c0f516aa03d4099804b015a046c2598bf91926423c2d18ce90ff204d425e40ad81ea012c09980451a3e030c2248c93215e138466e85f9192a15340978043007a123c273825117521be4056881b1d2e33a474981e8818704bc247914d04a626b2025d205008b04f4099804b157a2d5401480450ece33a46138f6b17f1012e09e8af902622d5401481330096030c5c38127010e3a62061cc23026e0392025c0290266153c2bd85a3009604dc61290b30d1e46443fc825f1b8e045c67480c2827b04f40a1811b1925050e099857b0b462af40148143026e46440908b7682872af429785a302862cd471e81210eda344c8988562828700a402181af16ed04f6098811b192604cc2a7857b0b462be40148137097a46443fd87f9022e04ac3b48ce91752373c12f80c38af6408c26283ad053e3bec5a980c3167904de25981358cfa01ca099c49f16a904c689785f51e2e17d4246822e81eb03d452e40f3888e03cc85741238b462f92083c69323ba041c05b411b889242e428585b900c2046c0b9922c823f3b3458340f5823e03d2076c5a3093a1d9c3b4879b0ff60544076411f9cea064208ec49d0b4614bc0a140f5979a3a2c07a8b31023a2b32083c70b020d0476734811d023e0642088d1dd0d260ffc86486e51a561c7c74e85f901ba058c6884107822234242388106823f111c24f8ba71fda0ffc2e2869323ba023486487670eda1bdc5f387210f36344c2d1852f015a07e42c3411d9d9a2fa208dc4ab0b7242e42858d6b0022043e6cd8f94820f004c74b40f59d16041c5988b950086127c0018acd0052012c0938ceb029605345eb8be721723d0400880f4820f3a2c5988b9500062f5c6dd8043093e2b34014804b024e33ac0a58b831e822f9a07acff1182903ce2a484ab1c150236349808c81d712b402e850d0a1602aa070c50b1f1900860108eb6818f1a4c06340db88a61d1c0de909e811b114c7bc850b0119031e2db818f08a6142c6b58b450a4215141fd894d0e99023603085b91d12063c7e6408782963d0203ac68d08a63bc2029c2850c7a0dfa01cc689034d009e5ef8191003200e4013805303710156255835880a7186c30f8dbf08da458a00cc019176501267c18c7e8033021c00c8049048200dc0dc814680932f1400cc019010e014c0248241006e06e472382088093006406d8052803300640438ea902e1008e24e8048803300640438053004e00dc01182410372037a011c00300aa09f40118bd680ab3aa412080370cfa06e401880770d1e015421e8031011a1d9c674849f0b7e0904001854f031a03cc848807518520ec427084f10af6390402083730b5a41cc05185d7105e0a841518c0b02b63cfc40c831d05fd01de133826b177d015624f805b12e6453a00cc0190452021a00ccb29010e3aa402a808700a641d43b38ce9196e01dc7c8829f0296038483a876719d216fc12081c3006e32dc7c8814b003203cc2319091037e13ac27881b51c5215b467087488033150c0998019021d008e2df8457027e008c83883f70e3226dc41584d720f20e843069066810f031c043905f02da051c82f8bc4810f2f3402980871c8e2b32043c0c7010e014c01385bf0322015c22b80eb027e008c83883f70e3210d441584d70c36183c3a48f8309e235a40dc8ebf0796005415b8e2881d7014c7238afd174e00c4046876b0fc642442708f9317d1021e6528053010e036e7238b0c810f014c063909109c2391c043837318ce177c66140878472036c585405380a6021c0b680eb028e2f7a075c027010e1a240b84087810e2f1c0438b01010e2c940638bdf010e009c33e8bcb00062f0c02b826b01e63e0c61487ad04061a3a043cbe3159a009c34480871661037e0018b26810f021c01b8241037206445ef408797be009c33e8191010e0fdc22b80f30b8a424482a8f8303ce138426b894d0d9a1d2475f839d022e03245f3408780622bf434785a31f062ef45f2812b0df243d404380310f3e0cf4208810681b708e41318c64818f1a2401340c384e200bc7f6868f0ed22d3c8c98b508177126c21f915b2295029e0018f831759009e5ef8027014b3e0c0c84097806a2ff4435407f87a2)) (q (ReplayFast.packedGroup 6 0x2bfc56e88790b5204a40a58e010f2e04443ff80fc80bf01b402f8acc80df0dec0fa406d832200340378087011a00b42228dcf0ece1dac3b48ce90ec21fec0368075167644a42d98b6e80eb07540118074810f01bc00684ad010e099c1318095011e127403a891303d602cc2eb83df06ae150c5ff408f977a31c41ef8357122a02d2043c06f088a102c715406f801a021c037808d966200b4222849f011a416400f87f905762a82046c2bd058e25c4691406f805a11146e787670ed633a43b0806d16da11146e787690ff644fc016876719d21dac3b0806d16de414c2708e2b0bae16dc037406da29e01b48624087801a021c7bd808d10f2052c04782631226027c6638c6d01661804608409f888a3f542d4815d024e1db41648de2811f11141978e2a811b0794043c00d088a021c43c814b1ef61c346c28f2910c21dac3b687690bae13843b087970ff602342d0806f88a61a24037408da132127486a8bbd218630f2043cf7b001a11145f3849d010e327c13381c11b9e414c04f85d70ed6138433e81aa810f12742d181ef04ce2f02042c4eb09221c540f084070b761a2412f866700d501d603a8117010901d601684450b7e1c5403a85730cfa406a042c44500ea42b480b405fa15612b40858878801f1274649400d9766003c302800d14de017a03ac715088a06c42d09099128607ba02fc00f001a004c222805f00ea000c04280df197a2c1c059912918121fec3b49017024a023a042c013001a003c02f8075010a021c2228be522521fec3b49017024a2efc52481cc810f2c540f58445005a44a43fd87e1082613843fe87610bae1a4c22985bb00dd02167328acc80eb2e541568693016e01d40b78479015d01d615683ff0d2602dc86482b11d7e37fa02fc0030026017c06f8bd480bf3dec007c00d001e0b2c009800d001e01d4043808500be2cb418f81ea80bf02145978b2d00be2c7a042c2790109021e03a80130096003c13c800d001e02168438b9480eb003400780031c9e061c5eb400f802611140508acc801b003c302800c80e7017443c80eb015610d421d85d301ad017e2ef81ea80433dec64e400d9662017c0078013001a00845ca804b808611148f18be68043004c007805f001a000c2228b9524963ee45eb808717050036222802100e600340258f1d025e01d2025cccb010a31ca006c4451a4200345f2804b170101ce0398445001a01d65f3804b170501ce03a802d000611146388c632306114c058402180e60084001808d17a901ce001807501520a2c68e847317ae08ec03940a9800602346314075805a111403a8d0e80bf2db4009844500be010c00780a91876478c66340a9815200845f040a9805a1114054819508a631b4145823b125e29ca058c48304f2254202fc013001e017c001840f1976031c664405f816206545b6823b051600b42228f7908a6018402f8e1d0866175c30984150fc2349407a40b196da31b400185df19760e3c06e845301c101ce0e28072815300b42228d0f16da01d613c892e801f01d405c801301f202a40588445001e43645ca40b1800639d466040a99992003c0018cbb0152000c0588cba81531a3425682af13aa09ec49a83c308a6066484f8313048a18bc28380a9030902c6222868d055a0abc4ea827b126a05ec0bf8f59016205945678f0f066503e603a801301f2041c56e84450b52000c584811106422c5c7da852f0ff2114c3cd90e08223000c7bd8b08820f01d405c800f163103e60018e75160901d60098445014202e40098ab5163203e4575800300ea2c2207ed13f162d03e658980031612103c0428b17018f3de402f850b08a63c6c255868d0b6e031c692874d031e129c1b5836681eb010c3af8775209a2b4c83940b9802602e406fce65041102e605c801301be3994589805d005a111411d8f7908a62c5c531918281bf004c73280b9005a11145898ab50476114c32685d7071e460c06e80e1162d02e60098e650412004c05c8e65005a11145898aeb0bbe460c90540b9802639942228b13156a2bac04285df1a1e2c5c1c787e308a6142c06e87fd1d12170c56e40ad86de077a04cd09f008b141c1ae84068027004c0228baa80a301448074045808a004c00180bf190d01160098045175d004e04c801314a1026600980990026011405f8a568027004c02280ad0172051a061c00316b502e67b28194815b004c0228bcd007a3da45f14095892212b429e8115056a02e431c408f94922efa03cccf9213d004e0098bcc80e7114c7bc85b90a16018470e85fb1daa1482009c045002601cc0ca807908b213bc349808f0b761484295850901f20c441228afa80f344d427785bd0916116420d82ad002200541588cff08ee11e4730896f0add01ce73a801280a326d428385f91c11004e022805100e6065406f8079012a14f42d88de7022e36143b38ce9218a0a7c277848b1ec6218c22c8012812b000c08f40798006082403c8e6918c501e624587c90ece33a4862829f10c611642778f63002717e420d8013002a141471486eb0ba901ce028804500f201cc8bb8ecd16d501ce022805122ee01e4039811b1d9a30e407e8e99029605347a08c0e80f301e48bb8b6c80f345dc7348043093e01cc63687c90ece33a4051814b023630ec7b58f41182101ce8bb8ac680a306440228051017e2cac0398b13198e) (ReplayFast.packedGroup 6 0x34009867f002a00840c88f7b0bca005c22488290082006c0089177156a2bac589811b0136099410f8add0f6636ec8b9829f15aa066c57f4021802e00f40c88449091e10742f4841b00aa3aba00fd1730252213a00ac089032200140068013002e112400f8025002a45841d68f5508e607146a787690ff61db4689876719d21dbc428867f00564314279829f0042331c8478eaf038607a460840218cfe05a4859836c802b353c3b487fb0ed61d843b38ce90ede1edc428826b005219fc011802112ae168400a848b136a13bc0e44015a1de008c0158d6f002a065c61e90b3187500ae5b690b316dd00960068013003e001400b84ab1a9e1da43fd876d1a261d9c674876f10a209ac014867f22ee42e428580110236009424f868f1ade16840a5810f1ad500965b68b3b024e03942d4846508ce37748214015843e43bc1e68014803f005c2248005001a004c6a787690ff61dbc3db826b0cfe12b484f801f005600fc8b083ad1eaa11cc6d48513004a01cc80484c3053e052438682cf00ce2432012c017005600340098005003e19fc22491611a9e1da43fd876d1a261dbc428802521662f8a012c03f198e05a40128bbc8057007c00b8005001a004c6a787690ff619fc0108d1b053e4022010c67f18e242cc05f8c6c803f3dcc00bc00d17990056015849f008635bc0ed868e800b064400a800514b500560028131001a2a5a002cbe9000a00349028bcc800b00340098015003e2f2c56580bf0072005c5f080050052127c091868f097a464412f87f9022e048467490c5053e131460a4017802e45dc014849f0065005e00b8263089245dc0148043057a41cc3ba8769005a31ac9188020805b3f4c0164039963201dc6e787690ff6005c05f8005199242cc66540178052373c3b38ce90ed61d848628043093e45dc00b803399920394016c11b187d005e22482c1002d007e0988bcc802f01a428585b72479005600f8015165e005c00f801516321124874860d213e12b47bd802100a200340098005217633246658c730b46256a010c9150bfa08aa00bc01f002a00345e54015802e3fc42fa912f002a3c5c0628eae802f0034592800d160212b400b8285126a18f412c8039001a004c014802100ba00b43fd87690116012c019402d801a36b401684bc806700a40198dce80bb10f42568dad0cfa12d46558caf0332079438b852f07e230bc0b580da80430a14010403384c6315c7e981930066244a01cc00d00260ae47bd80391ef1012e30089d6804303fc2eb85f718b6087c131817c803f0034009801f0042012c85d800500ba10f402f80bf16b9017e84f84ad001a2f2c028c1d100a1017615c8cb100ba45842248ab306620a7457490e9142a087c30d8a108097007c025800d22662c92025c63d095a0d5c70f82ec8043007c8bb916f0041007e00f804b001a004c5658005217601dc6e787690ff612f40918be080bb00a403b91b28097007c098800d16020034014804b0122022a025c00d0ece1da43cd87fb16be32bc08e8caa805b080c655401f803e3dec5b84021801a3dec5ae401f8956007c58e85f5225e151c921401f801a3dec5af400d94ba0034010805d005a001400f821b0446012c02f402d888a010c24f80030af6318400f81130976086c11187f919d241cc6b782a301820c345f489850059017e24f844509761fe46748d6f008641cc6a38112805b111433f849f005a016c79d800318c6062c104405d8042003425982b902e22cc2002c2b9096619f40024039850a00e2010c02114b900ee38a840703c61a242f985e704be352403540398c7a006c030825b1e4a44b2010c191004200ec2f8803b00720084006802d088a017402f806d082a175c248863d050e22fc03781f3186101be31e920880db11143f189250ffa2cec8948b6e80bf00ec8a2802080bb45bc010403b80720084036800d156a249473d84e1081900e60108445007200ec08487e30ffa017433e91f480bb050414d871d0ce601740fe403b807600e4010806d162e017c56e840903d5017e09f895280770d7c0104039807612b401084250071017602e84ad06ba135c03c403b804212b401d8d171a660d5c1e08eee807701b457f8021001a1114575821f04c2102c3d04039895a124431e82870cf23c5c0ec402180da0034010825f007200ec02f849500a5017e0168445156a24941bd841480732f8c01d81e5007100ee010800d007634845d3826117810086010805f093e2cc202fc03b001a111402f84bb03ea1ff42eb87611662007c82782171b6e2e9a02fc00d007619f41ca802d088a175c2fb8415124a04045a6403b80da2b32010c06d001a008401d8b130536017c7bd90d480bf01bc222867d0e2e03fc19a85d7020231b201dc02100be00e6121805d065e021a010c05d00da003402f80211626327c61d807500723de486a403987aa111425d88010f6e0b4c10b821f18da00ec14c803880eb017c010867d00da2c4c61d805d1ef2331c1cb81ea80430034046805f00ba000c2228075093a2e346cf85a91002200c3db8799012a00845de407580da017c0468075088a07d42eb808e812b0f5473f408f801a12ec40087b72012244414f8dcd05a2087c62983d5183501d6006844500e9023602f806d001a111433e8075048601741cb8087805a11144d584150fc61ff47da8b8c80eb))) (q (q (ReplayFast.packedGroup 6 0x32fc643809d09622b3424a800d050e014c1b181e1193a152c0968c0a801b001c33e80210032000c0c6809d001a00ac00f8b128057027400c8003000e0084006818d002a0004248809d0032001c00d80210cfa063458b8715075e101c2dd85a702ae13ac770874d12620784336901e801b12cc000867d197612c41d7800d080d007e0008495000a00d422a8057050e3c7c1ca805303c217cc2f385071e3610e430b9157028a0d4405e884d078e41ea00dc01f00590036275835c800f006424f801b001a00ac01980071766256c5d34007803200340158033093e0004002802f159a12f43fc88030f3200dc0038be702ae430c5e080d3170500de00280350066000466381571e3e045c4418e011822034464f40338b52169c663402f80362eca015c00d00360064001849f000a00840448f8303ee16a465d4021800600040028f8300273b64584400d8026008c00c801b0056004c5d9801118b600346574013805600640098acd0042063400a40218002001401a918f000632fc64e85a702ae033c0868c0a802b000434480148027006c00c8013004100ae07480008043000400280711f062bd42d385bb0d1226a200dc0190006127c002802b004200c4072801b19763e0c66385a701f6464200dc02b003600860028001205e2b3200fc005048e015c010800104f61a3400f8f5d064d00b60028463048e000434683aa80570014000902f0032000c24f80111602328462d802f01ca32ac7c18caf0b4e1a3c8c8826d0232326409c8c04804700043448bbb081a387c0424021838e00ca00fc3e905560b8a00dc00109220014123868d22e245d42dd86670075006600c8b94802b0014000902f006a463c38a85bb0e9a074c06c8096802709dc000400d8b4e03da000cbe9000a12cc014905f00022cc2005c011000a0f840088b2480030004002849f001619fc135800d002a00c4228895700b61d9c674801322aa05d42d3843d000a00dc001849f197632fc29e824119da31440aa804101463edc0a58f4b1815004e0098004802b001400681750059003600281910002002c006849f0062255c00a85a7002f3e0c5f34015800a002c009c2b900790036005849f00020044002877d12ae00b400685a71f0632ba006c011001612cc00282b9004e30ba005c005032205d4000800b001a00c401f8ba704e2007c09b80171925003625980050016009c0c88001002230746218fed0ed21fec107908b0091002e00281910002127c014804d087a002c5d382711fda177c3b487fb1f06005425e867d0026001412380110c9a16ec1ed800c80273fb424f876719d2011c3b687970bbe09c4002806501f62f9c0ab8e7d20b6004c0d04015800a091c000804d087a00442d084b50f3e1a4c32686f7001b1d140e982fc801700044b680288003001456680010072002c00284b3004200b2005c00500020904259800b004e008c09b8acd003600545ca800d0072055c84587f919d2416c14f800304fe37646fa8237070600aa006cb95000a003401cc03500fa115c02b824110e636dc6ec80cb2336035478d89b722ae11e41a48e26801b000c65c800d0449006e0058bb2802b0274000800b000a006c5664001896600145668001002a417c59840218006417c5b14015800a000c008813a8003008c0058137159a00140328025002a008401c85a702ae45048458003001200043fd87f91006362c3ce87e119d21e6c3cc905b0086013c0288265009501466f5820718d9013e566800b004604dc00a8021007200446f58cab000e3012021c0391bd603cc6474039896600e4002403f800a12cc0138c268043005400283051599005600280150846008c0058137004a00a424f8065007e169c0ab9141097a002400087fb0ff2200c6c5879d0fc233a43cd879920b6010c0108ba70097177c8e381df03ba3e4c23482bf020a073c0d1404398962ea42ef817903be19841b78369034100fe002800b007b12cc01cc027172900560058003002a00ae2598005004e2e5465d8c9d001a321a00ac4b3000a002c0138b95004a055c0118137093e169c25e88030f321fec3ce8d8b228200040048003159a00a401a801518c6327464385df1c0202b4330402980222f32012c02317cd002e0028acd0016084c002828b0205002e0058023000a03bc56680350d1600e401e8025172a00ac59380050b4e091c0148255000900ae0118acd001600e400280350d1603bc01e8025172a01940158293164e169c00280ef00ca10fc5ac822d009d00ae0158acc807b001401a868b01de00440614039800a03bc5b7400b8046001456680350d16091c01c8025172a169c0018463064e01ec06e80410ef2045c722809309260a3c64e800b197500e600280350d160832019c60f05520852016c011028d00ae7808004801b16a433f800c80530a3c05d867d08590096040800480470294002402184ca09a4629401f814e001200dd0e3006a09fc87b80cc8033001400884b301020062009c0090025005e2d3868e802b0e2c62282691899004600881908027075c265401180c600160028a5c801b09a400f4005800a00545664005802e06447b2801108922f9c85784e1001a004c002867f1a4e045c0648be2802300540c88021002e11242198f7b0bca18340088f5522ee003400980051626046c7578add122a45cc57f4011800a) (ReplayFast.packedGroup 4 0x190c6478c87206616a484f8f830ece1dc427c800f19261e6c072852f0aee161c3fb81590dbe0072003c0071661002e002800b23860642005c009000e2ad4001801b16c5002600580230011002e00080030016004400280131941002e00480070022008c5af4009800a00040048463002e0004001800c801312cc00280090572009c0038ab5000600545b140098012008c00540098002001401080ef001100860038001000a2ad48178b548017001c005401f80020164002401b800a12cc000902f004e1a2400f4017895a0262009c4ad008a26da006c0130009002676c8af8800f00040028ea9000a00640c6800700360034004854f0b52049c01085b5087a2ecc0168157002e02240018c63197e098c015402d8032006c006800900422ecc819876d0f2e1d9c67481270b52038c003402b8cfa00042db9081123e052438b82008043003400c8009024e16a400d8007000600440028c831942316c7c18f19195e1d9c3b6815719d21e5c0714009800e008400c800d005219f4000800500563c6413187670eda33a43cb802d1f0600bc2d381571cfa416c00482c10586132c0d085d7177603ea017c023198d00b60018023197500ae0118c6c8043006c00680290046323a006c019031a001c33e800d0a9e2b3400f84b30002006400180210036)) (q (ReplayFast.packedGroup 2 0x20c32180650322427c27c800d053e009424e852f0b0a03c485985770fee161c37b86bb0cfa054c0ac86d90dbe036c3c08877079a007c37e81a5174e099c03f80e6801b064400280071f06002c00c8029001240cc0768be6801300245f14003801600a4018800108060064001800508c6001c07780830012) (ReplayFast.packedGroup 1 0x48917be002c00c8029001240cc3b487fb0eda344c3cb87670f361dbc3db87710b52049c00180310002100c0028463000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27592 : (runProg 6 (evenMask 217) (s27592,get4 s27592 0) p27592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h55 h72 h74 h85 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6225 u10 10) u55 55) u74 74) u119 119)
  have u89 := (R (R (R (R Z6226 u10 10) u55 55) u74 74) u119 119)
  have u59 := (R (R (R (R Z6227 u10 10) u55 55) u74 74) u119 119)
  have u123 := (R (R (R (R Z6228 u10 10) u55 55) u74 74) u119 119)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),Z5204,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,Z7353,Z1653,Z1653⟩,Z2585⟩,⟨⟨(R Z193 u72 72),Z3880,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1128 85),(R (R Z6804 u55 55) u119 119),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7649,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R (R Z2880 u52 52) u55 55) u64 64)⟩,⟨⟨Z639,(R Z4684 u124 124),Z639,Z639⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6999 u55 55) u119 119),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R (R Z2194 u44 44) u59 59),(R Z3182 u64 64)⟩,⟨⟨Z771,(R (R Z4855 u8 8) u72 72),Z771,Z771⟩,⟨Z1531,(R (R Z7185 u10 10) u74 74),Z1531,Z1531⟩,Z2389,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3747,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z5493,Z1003,Z1003⟩,⟨Z1763,Z7428,Z1763,Z1763⟩,(R u116 Z2689 116)⟩,⟨⟨(R Z321 u8 8),(R (R Z4020 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1154,(R (R Z6861 u55 55) u119 119),Z1154,Z1154⟩,⟨(R u37 Z1969 37),(R (R Z7739 u55 55) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z680,(R (R Z4762 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1396 27),(R (R Z7041 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R u108 Z2270 108) u124 124),Z3211⟩,⟨⟨(R Z801 u8 8),(R (R Z4879 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1552,(R (R Z7209 u10 10) u74 74),Z1552,Z1552⟩,Z2435,Z3495⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨(R u116 Z1031 116),Z6742,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1822,Z7501,Z1822,Z1822⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u27 Z518 27),Z4292,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1208,(R (R Z6907 u10 10) u74 74),Z1208,Z1208⟩,⟨Z2058,(R (R Z7794 u55 55) u119 119),Z2058,Z2058⟩,(R u57 Z2956 57)⟩,⟨⟨Z717,(R (R Z4789 u8 8) u72 72),Z717,Z717⟩,⟨Z1447,Z7085,Z1447,Z1447⟩,(R u101 Z2310 101),(R u128 Z3306 128)⟩,⟨⟨(R u65 Z859 65),Z5088,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7246 u10 10) u55 55) u74 74) u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u128 (R u108 Z2478 108) 128),Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3840,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,Z6767,Z1106,Z1106⟩,⟨(R u116 Z1863 116),Z7536,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R Z2779 u38 38)⟩,⟨⟨Z582,Z4456,Z582,Z582⟩,⟨(R Z1248 u72 72),Z6948,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2117,(R u57 Z3118 57)⟩,⟨⟨Z742,(R (R Z4815 u8 8) u72 72),Z742,Z742⟩,⟨Z1509,Z7139,Z1509,Z1509⟩,(R Z2350 u38 38),Z3353⟩,⟨⟨Z909,Z5134,Z909,Z909⟩,⟨(R Z1632 u64 64),(R (R Z7280 u10 10) u74 74),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2561,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3712,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z5221,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7367,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2594⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1132,(R (R Z6827 u55 55) u119 119),Z1132,Z1132⟩,⟨(R u101 Z1935 101),Z7664,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨Z656,(R Z4724 u124 124),Z656,Z656⟩,⟨(R u27 Z1365 27),(R (R Z7007 u55 55) u119 119),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2200 108),(R u128 Z3187 128)⟩,⟨⟨Z775,(R (R Z4862 u8 8) u72 72),Z775,Z775⟩,⟨Z1536,(R (R Z7191 u10 10) u74 74),Z1536,Z1536⟩,Z2404,Z3441⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1014 u52 52),Z5803,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1787,Z7438,Z1787,Z1787⟩,(R u116 Z2696 116)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4033 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1175 85),(R (R Z6876 u55 55) u119 119),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1988 101),Z7756,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z687,(R (R Z4767 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1400 27),(R (R Z7045 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R u108 Z2274 108) u124 124),(R u128 Z3240 128)⟩,⟨⟨Z806,(R (R Z4885 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1559 27),(R (R Z7227 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2450,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3803,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1035 116),(R (R Z6749 u10 10) u74 74),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1847 116),Z7509,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2757⟩,⟨⟨(R u27 Z531 27),Z4336,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1216,(R (R Z6912 u10 10) u74 74),Z1216,Z1216⟩,⟨(R Z2062 u72 72),(R (R Z7840 u55 55) u119 119),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z723 u74 74),(R (R (R Z4796 u8 8) u72 72) u124 124),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u85 Z1475 85),Z7090,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u101 Z2317 101),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5096,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1597 91),(R (R Z7252 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2490 57),Z3593⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3860,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1110,(R (R Z6777 u55 55) u119 119),Z1110,Z1110⟩,⟨(R u37 Z1885 37),Z7552,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2790⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4480,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1252 u72 72),Z6956,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R (R Z2140 u10 10) u44 44),(R u121 Z3137 121)⟩,⟨⟨Z753,(R (R Z4822 u8 8) u72 72),Z753,Z753⟩,⟨Z1513,Z7158,Z1513,Z1513⟩,(R Z2355 u38 38),Z3373⟩,⟨⟨Z922,Z5159,Z922,Z922⟩,⟨(R u128 Z1641 128),(R (R (R (R Z7290 u10 10) u55 55) u74 74) u119 119),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u116 Z2570 116),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z5317,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1726,(R (R Z7386 u55 55) u119 119),Z1726,Z1726⟩,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R Z272 u38 38),(R (R Z3988 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1136,Z6839,Z1136,Z1136⟩,⟨(R u101 Z1939 101),Z7679,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R Z668 u69 69),(R (R Z4751 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1380 91),Z7024,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2250 108),(R u128 Z3196 128)⟩,⟨⟨Z780,(R (R Z4866 u8 8) u72 72),Z780,Z780⟩,⟨Z1540,(R (R Z7196 u10 10) u74 74),Z1540,Z1540⟩,Z2425,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1019 116),Z6723,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1799,Z7453,Z1799,Z1799⟩,Z2700⟩,⟨⟨(R Z352 u69 69),(R (R Z4044 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1182,Z6895,Z1182,Z1182⟩,⟨(R Z2009 u119 119),(R (R Z7766 u55 55) u119 119),(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u57 Z2947 57)⟩,⟨⟨Z700,(R (R Z4777 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1404 27),(R (R (R (R Z7051 u10 10) u55 55) u74 74) u119 119),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u37 Z2281 37),(R u128 Z3292 128)⟩,⟨⟨Z822,(R (R (R Z4891 u8 8) u72 72) u124 124),Z822,Z822⟩,⟨(R u27 Z1566 27),(R (R Z7235 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u108 Z2462 108),Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1073 85),(R (R Z6754 u10 10) u74 74),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1851,Z7519,Z1851,Z1851⟩,Z2764⟩,⟨⟨(R u91 Z548 91),(R Z4360 u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1225 u8 8),Z6921,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u57 Z2070 57),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z729,(R (R Z4803 u8 8) u72 72),Z729,Z729⟩,⟨(R u85 Z1487 85),Z7113,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2330,Z3319⟩,⟨⟨Z890,Z5101,Z890,Z890⟩,⟨Z1617,(R (R Z7259 u10 10) u74 74),Z1617,Z1617⟩,(R u121 Z2523 121),Z3603⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3864,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1114,Z6787,Z1114,Z1114⟩,⟨(R u101 Z1891 101),(R (R Z7559 u55 55) u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2800⟩,⟨⟨Z608,Z4508,Z608,Z608⟩,⟨(R (R Z1330 u10 10) u25 25),Z6973,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u108 Z2155 108),(R u121 Z3144 121)⟩,⟨⟨Z759,(R (R Z4840 u8 8) u72 72),Z759,Z759⟩,⟨Z1520,(R (R Z7170 u55 55) u119 119),Z1520,Z1520⟩,Z2377,Z3380⟩,⟨⟨Z930,Z5179,Z930,Z930⟩,⟨(R u128 Z1645 128),Z7311,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2577,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z5479,Z992,Z992⟩,⟨Z1759,Z7405,Z1759,Z1759⟩,(R u116 Z2679 116)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4004 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1140,Z6850,Z1140,Z1140⟩,⟨Z1958,(R (R Z7695 u55 55) u119 119),Z1958,Z1958⟩,(R u57 Z2917 57)⟩,⟨⟨Z673,(R (R Z4758 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1390 91),(R (R Z7034 u55 55) u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2260 108),(R u128 Z3200 128)⟩,⟨⟨Z790,(R (R (R Z4873 u8 8) u72 72) u124 124),Z790,Z790⟩,⟨Z1546,(R (R Z7204 u10 10) u74 74),Z1546,Z1546⟩,Z2431,Z3475⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,Z6733,Z1027,Z1027⟩,⟨Z1815,Z7476,Z1815,Z1815⟩,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z443 65),Z4196,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,(R (R Z6902 u10 10) u74 74),Z1201,Z1201⟩,⟨(R (R Z2033 u8 8) u38 38),Z7782,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2951 57)⟩,⟨⟨Z707,(R (R Z4784 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1425 91),Z7059,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u37 Z2296 37),(R u128 Z3299 128)⟩,⟨⟨(R Z828 u72 72),(R Z5018 u124 124),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1580 91),(R (R Z7240 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u108 Z2468 108),Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6759 u10 10) u74 74),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7528,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R Z2774 u38 38)⟩,⟨⟨(R u91 Z557 91),Z4424,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1232,Z6940,Z1232,Z1232⟩,(R u121 Z2096 121),(R u57 Z3110 57)⟩,⟨⟨Z734,(R (R Z4809 u8 8) u72 72),Z734,Z734⟩,⟨Z1501,(R (R Z7126 u55 55) u119 119),Z1501,Z1501⟩,Z2341,Z3339⟩,⟨⟨Z901,Z5117,Z901,Z901⟩,⟨(R Z1628 u64 64),(R (R Z7266 u10 10) u74 74),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2547,Z3616⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3874,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1124 85),Z6798,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1896 101),Z7643,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2804⟩,⟨⟨(R Z612 u74 74),Z4652,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1351,(R (R Z6980 u55 55) u119 119),Z1351,Z1351⟩,Z2170,Z3178⟩,⟨⟨Z764,(R (R Z4845 u8 8) u72 72),Z764,Z764⟩,⟨Z1527,(R (R Z7177 u10 10) u74 74),Z1527,Z1527⟩,Z2381,Z3386⟩,⟨⟨Z934,Z5188,Z934,Z934⟩,⟨Z1649,(R (R Z7341 u55 55) u119 119),Z1649,Z1649⟩,(R u116 Z2581 116),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z5214,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7357,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2586⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3881,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1129 85),Z6819,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1932 101),(R (R Z7650 u55 55) u119 119),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R (R Z2881 u52 52) u55 55) u64 64)⟩,⟨⟨Z640,Z4688,Z640,Z640⟩,⟨(R (R Z1358 u74 74) u89 89),Z7001,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R (R Z2195 u44 44) u59 59),Z3183⟩,⟨⟨Z772,(R (R Z4859 u8 8) u72 72),Z772,Z772⟩,⟨Z1532,(R (R (R (R Z7186 u10 10) u55 55) u74 74) u119 119),Z1532,Z1532⟩,Z2392,Z3433⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1006,(R Z5503 u124 124),Z1006,Z1006⟩,⟨Z1765,Z7429,Z1765,Z1765⟩,(R u116 Z2692 116)⟩,⟨⟨(R Z322 u8 8),(R (R Z4024 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1156,Z6871,Z1156,Z1156⟩,⟨(R u37 Z1971 37),Z7742,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z681,(R (R Z4764 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1397 27),(R (R Z7042 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u108 Z2271 108),(R (R (R Z3233 u55 55) u59 59) u64 64)⟩,⟨⟨(R Z802 u8 8),(R (R Z4881 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1553,(R (R Z7210 u10 10) u74 74),Z1553,Z1553⟩,Z2437,Z3508⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3789,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1032,Z6745,Z1032,Z1032⟩,⟨Z1825,Z7502,Z1825,Z1825⟩,Z2753⟩,⟨⟨(R u27 Z522 27),Z4320,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1210,(R (R Z6908 u10 10) u74 74),Z1210,Z1210⟩,⟨(R Z2059 u72 72),(R (R Z7815 u55 55) u119 119),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z718 u74 74),(R (R Z4790 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7086,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u101 Z2311 101),(R u128 Z3310 128)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5090,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1591 91),(R (R Z7248 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u108 Z2479 108),Z3578⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨Z1107,Z6773,Z1107,Z1107⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z7537 u55 55) u119 119),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2781⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4460 u124 124),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1249,Z6949,Z1249,Z1249⟩,Z2122,(R u57 Z3123 57)⟩,⟨⟨Z744,(R (R Z4816 u8 8) u72 72),Z744,Z744⟩,⟨Z1510,(R (R Z7143 u55 55) u119 119),Z1510,Z1510⟩,(R Z2351 u38 38),Z3355⟩,⟨⟨Z911,(R Z5135 u124 124),Z911,Z911⟩,⟨Z1634,(R (R (R (R Z7281 u10 10) u55 55) u74 74) u119 119),Z1634,Z1634⟩,(R Z2563 u52 52),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),Z5264,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7368 u55 55) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R (R Z2616 u52 52) u55 55) u59 59)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z3976 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1133,Z6830,Z1133,Z1133⟩,⟨(R u101 Z1936 101),Z7673,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u116 Z2897 116)⟩,⟨⟨Z660,(R Z4728 u124 124),Z660,Z660⟩,⟨(R u27 Z1371 27),Z7013,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u108 Z2201 108),(R u128 Z3188 128)⟩,⟨⟨Z776,(R (R Z4863 u8 8) u72 72),Z776,Z776⟩,⟨Z1537,(R (R Z7192 u10 10) u74 74),Z1537,Z1537⟩,Z2406,Z3443⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1015 u52 52),(R (R Z6714 u10 10) u74 74),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1788,(R (R Z7442 u55 55) u119 119),Z1788,Z1788⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4035 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1176 85),(R (R Z6881 u55 55) u119 119),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1995 101),(R (R Z7757 u55 55) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z691,(R (R Z4768 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1401 27),(R (R Z7047 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R u108 Z2275 108) u124 124),(R u128 Z3241 128)⟩,⟨⟨Z809,(R (R (R Z4886 u8 8) u72 72) u124 124),Z809,Z809⟩,⟨(R u27 Z1560 27),(R (R Z7228 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2456 u44 44) u64 64),Z3514⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1036,(R (R Z6750 u10 10) u74 74),Z1036,Z1036⟩,⟨Z1848,(R (R Z7510 u55 55) u119 119),Z1848,Z1848⟩,Z2758⟩,⟨⟨(R u91 Z541 91),Z4340,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1219,(R (R Z6914 u10 10) u74 74),Z1219,Z1219⟩,⟨(R Z2063 u72 72),(R (R Z7846 u55 55) u119 119),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 Z2981 121)⟩,⟨⟨Z724,(R (R Z4797 u8 8) u72 72),Z724,Z724⟩,⟨Z1476,Z7092,Z1476,Z1476⟩,(R u101 Z2320 101),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z883,Z5098,Z883,Z883⟩,⟨(R u91 Z1598 91),(R (R Z7254 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2493 57),Z3596⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3861,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1111,Z6779,Z1111,Z1111⟩,⟨(R (R u37 Z1888 37) u38 38),Z7554,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2794⟩,⟨⟨Z596,Z4488,Z596,Z596⟩,⟨(R Z1253 u72 72),(R (R Z6957 u55 55) u119 119),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 Z2144 108),(R u121 Z3138 121)⟩,⟨⟨Z754,(R (R (R Z4823 u8 8) u72 72) u124 124),Z754,Z754⟩,⟨Z1515,Z7160,Z1515,Z1515⟩,Z2367,Z3375⟩,⟨⟨Z924,Z5163,Z924,Z924⟩,⟨(R u128 Z1642 128),Z7296,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u116 Z2571 116),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z5354,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),(R (R Z7390 u55 55) u119 119),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u116 Z2674 116)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z3992 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1137,Z6842,Z1137,Z1137⟩,⟨(R u101 Z1940 101),(R (R Z7680 u55 55) u119 119),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R Z669 u69 69),(R (R Z4753 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1381 91),(R (R Z7025 u55 55) u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2253 108),(R u128 Z3197 128)⟩,⟨⟨Z781,(R (R Z4869 u8 8) u72 72),Z781,Z781⟩,⟨Z1541,(R (R Z7199 u10 10) u74 74),Z1541,Z1541⟩,Z2427,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1022 116),Z6725,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1812,(R (R Z7459 u55 55) u119 119),Z1812,Z1812⟩,(R u37 Z2706 37)⟩,⟨⟨(R u1 Z417 1),(R (R Z4048 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1186 85),Z6898,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2011,Z7770,Z2011,Z2011⟩,(R u57 Z2948 57)⟩,⟨⟨Z701,(R (R Z4780 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1421 91),Z7054,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u37 Z2284 37),(R u128 Z3293 128)⟩,⟨⟨(R Z825 u72 72),(R (R Z4892 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1570 27),(R (R (R (R Z7236 u10 10) u55 55) u74 74) u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u128 Z2464 128),Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1077 85),(R (R Z6755 u10 10) u74 74),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z7520 u55 55) u119 119),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2766⟩,⟨⟨(R u91 Z550 91),Z4368,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1227 u8 8),Z6926,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u57 Z2074 57),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z731,(R (R Z4804 u8 8) u72 72),Z731,Z731⟩,⟨(R u85 Z1493 85),Z7115,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2332,Z3322⟩,⟨⟨Z894,Z5103,Z894,Z894⟩,⟨Z1618,(R (R Z7260 u10 10) u74 74),Z1618,Z1618⟩,(R u121 Z2529 121),Z3613⟩⟩,⟨⟨⟨Z182,Z3866,Z182,Z182⟩,⟨Z1115,(R (R Z6791 u55 55) u119 119),Z1115,Z1115⟩,⟨(R u101 Z1892 101),(R (R Z7564 u55 55) u119 119),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2801⟩,⟨⟨(R u108 Z609 108),Z4512,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1331 u10 10) u25 25),Z6976,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,(R u108 Z2157 108),(R u121 Z3150 121)⟩,⟨⟨Z760,(R (R Z4842 u8 8) u72 72),Z760,Z760⟩,⟨Z1521,(R (R Z7173 u10 10) u74 74),Z1521,Z1521⟩,Z2378,Z3382⟩,⟨⟨Z931,(R Z5180 u124 124),Z931,Z931⟩,⟨Z1646,Z7314,Z1646,Z1646⟩,(R u116 Z2578 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,Z5481,Z995,Z995⟩,⟨Z1760,(R (R Z7409 u55 55) u119 119),Z1760,Z1760⟩,(R u116 Z2680 116)⟩,⟨⟨(R Z298 u69 69),(R (R Z4008 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1141,Z6853,Z1141,Z1141⟩,⟨(R u37 Z1959 37),Z7699,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2923 57)⟩,⟨⟨Z674,(R (R Z4759 u8 8) u72 72),Z674,Z674⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7037 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u108 Z2262 108),Z3201⟩,⟨⟨Z793,(R (R Z4874 u8 8) u72 72),Z793,Z793⟩,⟨Z1547,(R (R Z7205 u10 10) u74 74),Z1547,Z1547⟩,Z2432,Z3477⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1028 116),Z6734,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1817,(R (R Z7477 u55 55) u119 119),Z1817,Z1817⟩,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z447 65),Z4248,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1202,(R (R Z6903 u10 10) u74 74),Z1202,Z1202⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7785 u55 55) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z2952 57)⟩,⟨⟨Z711,(R (R Z4785 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1426 91),(R (R Z7080 u55 55) u119 119),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2299,(R u128 Z3300 128)⟩,⟨⟨(R Z829 u72 72),Z5058,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1584 91),(R (R Z7242 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u128 (R u108 Z2473 108) 128),Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6761 u10 10) u74 74),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z1859 108),(R (R Z7529 u55 55) u119 119),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2776 u38 38)⟩,⟨⟨(R u91 Z558 91),Z4428,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1234,Z6941,Z1234,Z1234⟩,(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨⟨Z735,(R (R (R Z4810 u8 8) u72 72) u124 124),Z735,Z735⟩,⟨Z1502,Z7128,Z1502,Z1502⟩,Z2342,Z3341⟩,⟨⟨Z905,Z5129,Z905,Z905⟩,⟨(R Z1629 u64 64),(R (R Z7267 u10 10) u74 74),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2551,Z3619⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3875,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1125 85),Z6800,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1898 101),Z7644,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2805⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨(R (R Z1354 u74 74) u89 89),Z6986,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2181,(R Z3179 u64 64)⟩,⟨⟨Z765,(R (R (R Z4846 u8 8) u72 72) u124 124),Z765,Z765⟩,⟨Z1528,(R (R Z7178 u10 10) u74 74),Z1528,Z1528⟩,Z2382,Z3390⟩,⟨⟨Z935,(R Z5190 u124 124),Z935,Z935⟩,⟨(R u128 Z1650 128),Z7343,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u116 Z2582 116),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z5215,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7360 u55 55) u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2587⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3883,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1130 85),Z6823,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1933 101),Z7657,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R (R (R Z2884 u52 52) u55 55) u64 64)⟩,⟨⟨Z642,Z4692,Z642,Z642⟩,⟨(R u27 Z1363 27),Z7003,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2197 108),(R Z3184 u64 64)⟩,⟨⟨Z773,(R (R Z4860 u8 8) u72 72),Z773,Z773⟩,⟨Z1533,(R (R Z7188 u10 10) u74 74),Z1533,Z1533⟩,Z2401,Z3437⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3750,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1011 u52 52),(R Z5677 u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1773,Z7431,Z1773,Z1773⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R Z323 u8 8),(R (R Z4028 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1169 u21 21),(R (R Z6872 u55 55) u119 119),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1973 37),(R (R Z7746 u55 55) u119 119),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z685,(R (R (R Z4765 u8 8) u72 72) u124 124),Z685,Z685⟩,⟨(R u27 Z1398 27),(R (R Z7043 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R u108 Z2272 108) u124 124),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨⟨(R Z803 u8 8),(R (R Z4883 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),(R (R Z7212 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2439,Z3509⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3791,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1033 116),(R (R Z6746 u55 55) u119 119),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1831,Z7503,Z1831,Z1831⟩,Z2754⟩,⟨⟨(R u27 Z524 27),Z4324,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1212,(R (R Z6909 u10 10) u74 74),Z1212,Z1212⟩,⟨(R Z2060 u72 72),Z7834,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z720 u74 74),(R (R Z4792 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1470 u25 25),Z7087,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u101 Z2313 101),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u65 Z866 65),Z5093,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),(R (R Z7249 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u128 (R u108 Z2480 108) 128),Z3579⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1108,Z6774,Z1108,Z1108⟩,⟨(R u37 Z1879 37),Z7543,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2784⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4468,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1250 u72 72),Z6951,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2134,(R u121 Z3132 121)⟩,⟨⟨Z747,(R (R Z4817 u8 8) u72 72),Z747,Z747⟩,⟨Z1511,Z7146,Z1511,Z1511⟩,(R Z2353 u38 38),Z3359⟩,⟨⟨Z918,Z5136,Z918,Z918⟩,⟨Z1635,(R (R Z7284 u10 10) u74 74),Z1635,Z1635⟩,(R Z2565 u52 52),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),(R Z5282 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7383,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u116 Z2623 116)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z3980 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1134,Z6833,Z1134,Z1134⟩,⟨(R u101 Z1937 101),Z7675,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u116 Z2898 116)⟩,⟨⟨(R Z665 u69 69),(R (R Z4733 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7014 u55 55) u119 119),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u108 Z2205 108),Z3192⟩,⟨⟨Z777,(R (R Z4864 u8 8) u72 72),Z777,Z777⟩,⟨Z1538,(R (R Z7193 u10 10) u74 74),Z1538,Z1538⟩,Z2412,Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,Z6721,Z1016,Z1016⟩,⟨Z1789,Z7450,Z1789,Z1789⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4036 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),(R (R Z6884 u10 10) u74 74),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1997 101),Z7760,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z694 u10 10),(R (R Z4772 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1402 27),(R (R Z7048 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2276,(R u128 Z3247 128)⟩,⟨⟨Z815,(R (R Z4887 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1564 27),(R (R Z7229 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2458 u44 44) u64 64),Z3536⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1070 85),(R (R Z6752 u10 10) u74 74),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z1849 108),Z7513,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2760⟩,⟨⟨(R u91 Z544 91),Z4344,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1222 u8 8),(R (R (R (R Z6915 u10 10) u55 55) u74 74) u119 119),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2064,(R u121 Z2982 121)⟩,⟨⟨Z726,(R (R Z4800 u8 8) u72 72),Z726,Z726⟩,⟨(R u85 Z1481 85),(R (R Z7093 u55 55) u119 119),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u101 Z2322 101),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z884,(R Z5099 u124 124),Z884,Z884⟩,⟨Z1606,(R (R (R (R Z7255 u10 10) u55 55) u74 74) u119 119),Z1606,Z1606⟩,(R u57 Z2499 57),Z3599⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3862,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1112,Z6782,Z1112,Z1112⟩,⟨(R u101 Z1889 101),(R (R Z7555 u55 55) u119 119),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2796⟩,⟨⟨(R u108 Z598 108),Z4492,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1307,Z6971,Z1307,Z1307⟩,(R u108 Z2145 108),(R u121 Z3142 121)⟩,⟨⟨Z755,(R (R Z4824 u8 8) u72 72),Z755,Z755⟩,⟨Z1518,(R (R Z7161 u55 55) u119 119),Z1518,Z1518⟩,Z2374,Z3376⟩,⟨⟨Z927,Z5174,Z927,Z927⟩,⟨Z1643,Z7301,Z1643,Z1643⟩,Z2573,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z5469,Z985,Z985⟩,⟨(R Z1735 u38 38),(R (R Z7395 u55 55) u119 119),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2676 116)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z3996 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1138,Z6845,Z1138,Z1138⟩,⟨(R u101 Z1941 101),(R (R Z7685 u55 55) u119 119),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u116 Z2904 116)⟩,⟨⟨(R Z670 u69 69),(R (R Z4754 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),Z7028,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2256 108),(R u128 Z3198 128)⟩,⟨⟨Z784,(R (R Z4870 u8 8) u72 72),Z784,Z784⟩,⟨Z1544,(R (R (R (R Z7200 u10 10) u55 55) u74 74) u119 119),Z1544,Z1544⟩,Z2429,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1025 116),(R (R Z6729 u55 55) u119 119),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1813,Z7462,Z1813,Z1813⟩,(R u37 Z2708 37)⟩,⟨⟨(R u1 Z424 1),Z4076,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1188 85),(R (R Z6899 u55 55) u119 119),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2028,Z7773,Z2028,Z2028⟩,(R u57 Z2949 57)⟩,⟨⟨Z705,(R (R (R Z4781 u8 8) u72 72) u124 124),Z705,Z705⟩,⟨(R u91 Z1422 91),Z7056,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u37 Z2285 37),(R u128 Z3294 128)⟩,⟨⟨Z826,(R (R (R Z4898 u8 8) u72 72) u124 124),Z826,Z826⟩,⟨(R u27 Z1571 27),(R (R Z7238 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u108 Z2466 108),Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6756 u10 10) u74 74),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z1853 108),Z7522,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2768⟩,⟨⟨(R u91 Z554 91),Z4396,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1228,(R (R Z6930 u55 55) u119 119),Z1228,Z1228⟩,(R u57 Z2080 57),Z3105⟩,⟨⟨Z732,(R (R Z4806 u8 8) u72 72),Z732,Z732⟩,⟨(R Z1496 u89 89),(R (R Z7116 u55 55) u119 119),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2333,Z3327⟩,⟨⟨Z896,Z5105,Z896,Z896⟩,⟨Z1620,(R (R Z7262 u10 10) u74 74),Z1620,Z1620⟩,Z2537,Z3614⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨(R u85 Z1122 85),Z6795,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1894 101),Z7640,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2802⟩,⟨⟨(R u108 Z610 108),Z4600,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1344,Z6977,Z1344,Z1344⟩,Z2160,Z3155⟩,⟨⟨Z761,(R (R Z4843 u8 8) u72 72),Z761,Z761⟩,⟨Z1522,(R (R Z7174 u10 10) u74 74),Z1522,Z1522⟩,Z2379,Z3384⟩,⟨⟨Z932,Z5181,Z932,Z932⟩,⟨(R u128 Z1647 128),(R (R Z7318 u55 55) u119 119),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u116 Z2579 116),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z5487,Z1000,Z1000⟩,⟨Z1761,Z7424,Z1761,Z1761⟩,(R u116 Z2685 116)⟩,⟨⟨Z300,(R (R Z4012 u8 8) u72 72),Z300,Z300⟩,⟨Z1147,(R (R Z6854 u55 55) u119 119),Z1147,Z1147⟩,⟨(R u37 Z1960 37),(R (R Z7703 u55 55) u119 119),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2924 57)⟩,⟨⟨Z675,(R (R Z4760 u8 8) u72 72),Z675,Z675⟩,⟨Z1394,(R (R Z7038 u10 10) u74 74),Z1394,Z1394⟩,(R u108 Z2264 108),Z3204⟩,⟨⟨(R Z799 u8 8),(R (R Z4876 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,(R (R Z7206 u10 10) u74 74),Z1549,Z1549⟩,Z2433,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,Z6736,Z1029,Z1029⟩,⟨Z1818,(R (R Z7481 u55 55) u119 119),Z1818,Z1818⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4256,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1205,(R (R Z6905 u10 10) u74 74),Z1205,Z1205⟩,⟨(R (R Z2035 u8 8) u38 38),Z7788,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨Z712,(R (R Z4787 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1428 91),Z7083,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z2304 101),(R u128 Z3304 128)⟩,⟨⟨Z830,Z5071,Z830,Z830⟩,⟨(R u91 Z1585 91),(R (R Z7243 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u108 Z2474 108),Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R (R (R Z6762 u10 10) u55 55) u74 74) u119 119),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 Z1860 116),Z7531,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z2777 u38 38)⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨Z1238,(R (R Z6944 u55 55) u119 119),Z1238,Z1238⟩,(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨Z738,(R (R Z4811 u8 8) u72 72),Z738,Z738⟩,⟨Z1504,Z7134,Z1504,Z1504⟩,Z2345,Z3351⟩,⟨⟨Z906,Z5131,Z906,Z906⟩,⟨(R Z1630 u64 64),(R (R Z7269 u10 10) u74 74),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2558,Z3620⟩⟩,⟨⟨⟨Z191,Z3876,Z191,Z191⟩,⟨(R u85 Z1126 85),Z6801,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1899 101),Z7646,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2859⟩,⟨⟨Z619,(R Z4664 u124 124),Z619,Z619⟩,⟨(R Z1355 u89 89),Z6989,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2188,(R Z3180 u64 64)⟩,⟨⟨Z768,(R (R Z4847 u8 8) u72 72),Z768,Z768⟩,⟨Z1529,(R (R Z7180 u10 10) u74 74),Z1529,Z1529⟩,Z2386,Z3403⟩,⟨⟨Z936,Z5192,Z936,Z936⟩,⟨(R u128 Z1651 128),Z7347,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u116 Z2583 116),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z5218,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7365,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2592⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3884,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1131 85),Z6826,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1934 101),(R (R Z7658 u55 55) u119 119),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z647,Z4704,Z647,Z647⟩,⟨(R u27 Z1364 27),Z7006,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u108 Z2198 108),(R u128 Z3186 128)⟩,⟨⟨Z774,(R (R Z4861 u8 8) u72 72),Z774,Z774⟩,⟨Z1534,(R (R Z7190 u10 10) u74 74),Z1534,Z1534⟩,Z2403,Z3439⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,⟨(R Z1012 u52 52),(R Z5714 u124 124),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1786,(R (R Z7432 u55 55) u119 119),Z1786,Z1786⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R Z324 u8 8),(R (R Z4032 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1170 u21 21) u55 55),Z6875,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u101 Z1985 101),Z7754,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z686,(R (R Z4766 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1399 27),(R (R Z7044 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R u108 Z2273 108) u124 124),(R (R Z3237 u55 55) u59 59)⟩,⟨⟨Z804,(R (R Z4884 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1558 27),(R (R (R (R Z7213 u10 10) u55 55) u74 74) u119 119),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2444,Z3510⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3792,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1034 116),(R (R Z6748 u10 10) u74 74),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1846 108),Z7506,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2755⟩,⟨⟨(R u27 Z528 27),Z4328,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1214,(R (R Z6911 u10 10) u74 74),Z1214,Z1214⟩,⟨(R Z2061 u72 72),(R (R Z7835 u55 55) u119 119),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z722 u74 74),(R (R Z4795 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R (R Z1472 u21 21) u25 25),Z7089,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,(R u101 Z2316 101),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5095,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1596 91),(R (R Z7251 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u128 Z2481 128),Z3589⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨Z1109,Z6776,Z1109,Z1109⟩,⟨(R u37 Z1880 37),(R (R Z7544 u55 55) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2786⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4472,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1251 u72 72),Z6953,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R Z2138 u44 44),(R u121 Z3136 121)⟩,⟨⟨Z752,(R (R Z4819 u8 8) u72 72),Z752,Z752⟩,⟨Z1512,(R (R Z7150 u55 55) u119 119),Z1512,Z1512⟩,(R Z2354 u38 38),Z3372⟩,⟨⟨Z920,Z5156,Z920,Z920⟩,⟨(R u128 Z1636 128),(R (R (R (R Z7285 u10 10) u55 55) u74 74) u119 119),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u116 Z2568 116),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z979 91),Z5294,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,Z7385,Z1712,Z1712⟩,(R u116 Z2630 116)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z3984 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1135,(R (R Z6837 u55 55) u119 119),Z1135,Z1135⟩,⟨(R u101 Z1938 101),(R (R Z7676 u55 55) u119 119),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2901⟩,⟨⟨(R Z666 u69 69),(R (R Z4744 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1379 91),Z7022,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2222 u123 123),(R u128 Z3195 128)⟩,⟨⟨Z778,(R (R (R Z4865 u8 8) u72 72) u124 124),Z778,Z778⟩,⟨Z1539,(R (R Z7194 u10 10) u74 74),Z1539,Z1539⟩,Z2424,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z6722,Z1018,Z1018⟩,⟨Z1791,(R (R Z7451 u55 55) u119 119),Z1791,Z1791⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R (R Z4040 u8 8) u72 72) u124 124),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1180,Z6892,Z1180,Z1180⟩,⟨(R u101 Z1999 101),(R (R Z7761 u55 55) u119 119),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2946⟩,⟨⟨Z699,(R (R Z4774 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1403 27),(R (R Z7050 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u37 Z2278 37),(R (R Z3263 u119 119) u123 123)⟩,⟨⟨Z819,(R (R Z4888 u8 8) u72 72),Z819,Z819⟩,⟨(R u27 Z1565 27),(R (R Z7232 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2461 u44 44) u64 64),Z3539⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1072 85),(R (R Z6753 u10 10) u74 74),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u116 Z1850 116),Z7516,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2762⟩,⟨⟨(R u91 Z546 91),Z4348,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1224 u8 8),Z6917,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u57 Z2067 57),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z728,(R (R Z4801 u8 8) u72 72),Z728,Z728⟩,⟨(R u85 Z1482 85),Z7112,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2329,Z3317⟩,⟨⟨Z887,Z5100,Z887,Z887⟩,⟨Z1614,(R (R Z7257 u10 10) u74 74),Z1614,Z1614⟩,(R u121 Z2516 121),Z3602⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3863,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1113,Z6784,Z1113,Z1113⟩,⟨(R u101 Z1890 101),Z7558,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2797⟩,⟨⟨(R u108 Z600 108),(R Z4504 u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1329 u25 25),Z6972,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u108 Z2154 108),(R u121 Z3143 121)⟩,⟨⟨Z758,(R (R Z4839 u8 8) u72 72),Z758,Z758⟩,⟨Z1519,(R (R Z7165 u55 55) u119 119),Z1519,Z1519⟩,Z2376,Z3378⟩,⟨⟨Z929,Z5176,Z929,Z929⟩,⟨Z1644,Z7310,Z1644,Z1644⟩,Z2574,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z5474,Z989,Z989⟩,⟨(R Z1737 u38 38),Z7400,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u116 Z2677 116)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4000 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1139,(R (R Z6846 u55 55) u119 119),Z1139,Z1139⟩,⟨Z1957,Z7688,Z1957,Z1957⟩,(R u57 Z2915 57)⟩,⟨⟨Z671,(R (R Z4756 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1388 91),(R (R Z7029 u55 55) u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2258 108),(R u128 Z3199 128)⟩,⟨⟨Z787,(R (R Z4872 u8 8) u72 72),Z787,Z787⟩,⟨Z1545,(R (R Z7203 u10 10) u74 74),Z1545,Z1545⟩,Z2430,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,(R (R Z6731 u10 10) u74 74),Z1026,Z1026⟩,⟨Z1814,Z7474,Z1814,Z1814⟩,(R (R Z2722 u21 21) u55 55)⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4132,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R Z1199 u119 119),(R (R Z6901 u10 10) u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2032 u38 38),(R (R Z7774 u55 55) u119 119),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z2950 57)⟩,⟨⟨Z706,(R (R Z4782 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1423 91),Z7058,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u37 Z2291 37),(R u128 Z3298 128)⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4901 u8 8) u72 72) u124 124),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1572 27),(R (R Z7239 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u128 (R u108 Z2467 108) 128),Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6758 u10 10) u74 74),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u116 Z1854 116),Z7525,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2771⟩,⟨⟨(R u91 Z555 91),Z4416,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1229,Z6935,Z1229,Z1229⟩,(R u121 Z2093 121),(R u57 Z3106 57)⟩,⟨⟨Z733,(R (R Z4807 u8 8) u72 72),Z733,Z733⟩,⟨Z1500,Z7118,Z1500,Z1500⟩,Z2336,Z3337⟩,⟨⟨Z898,Z5113,Z898,Z898⟩,⟨Z1623,(R (R (R (R Z7263 u10 10) u55 55) u74 74) u119 119),Z1623,Z1623⟩,Z2541,Z3615⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3873,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1123 85),Z6797,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1895 101),(R (R Z7641 u55 55) u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2803⟩,⟨⟨(R u108 Z611 108),Z4644,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1346,Z6979,Z1346,Z1346⟩,(R Z2168 u74 74),Z3158⟩,⟨⟨Z763,(R (R Z4844 u8 8) u72 72),Z763,Z763⟩,⟨Z1525,(R (R Z7176 u10 10) u74 74),Z1525,Z1525⟩,Z2380,Z3385⟩,⟨⟨Z933,Z5182,Z933,Z933⟩,⟨(R u128 Z1648 128),Z7340,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u116 Z2580 116),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z5492,Z1001,Z1001⟩,⟨Z1762,Z7426,Z1762,Z1762⟩,(R u116 Z2686 116)⟩,⟨⟨Z317,(R (R Z4016 u8 8) u72 72),Z317,Z317⟩,⟨Z1148,Z6860,Z1148,Z1148⟩,⟨(R u37 Z1962 37),(R (R Z7721 u55 55) u119 119),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2926 57)⟩,⟨⟨Z679,(R (R Z4761 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1395 27),(R (R Z7039 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u108 Z2267 108),Z3209⟩,⟨⟨Z800,(R (R Z4877 u8 8) u72 72),Z800,Z800⟩,⟨Z1550,(R (R Z7207 u10 10) u74 74),Z1550,Z1550⟩,Z2434,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1030 116),Z6739,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1819,(R (R Z7486 u55 55) u119 119),Z1819,Z1819⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4264,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1206,(R (R Z6906 u10 10) u74 74),Z1206,Z1206⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7789 u55 55) u119 119),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z2954 57)⟩,⟨⟨Z713,(R (R Z4788 u8 8) u72 72),Z713,Z713⟩,⟨(R Z1446 u124 124),Z7084,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u101 Z2307 101),(R u128 Z3305 128)⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z5078,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u91 Z1586 91),(R (R Z7245 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u128 Z2477 128),Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3835,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z6764,Z1095,Z1095⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7533,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R Z2778 u38 38)⟩,⟨⟨Z570,Z4448,Z570,Z570⟩,⟨Z1240,Z6947,Z1240,Z1240⟩,Z2112,(R u57 Z3116 57)⟩,⟨⟨Z739,(R (R Z4814 u8 8) u72 72),Z739,Z739⟩,⟨Z1507,(R (R Z7135 u55 55) u119 119),Z1507,Z1507⟩,Z2348,Z3352⟩,⟨⟨Z908,Z5132,Z908,Z908⟩,⟨(R Z1631 u64 64),(R (R (R (R Z7270 u10 10) u55 55) u74 74) u119 119),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2560,Z3632⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3879,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1127 85),Z6803,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1901 101),Z7647,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2875⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6990 u55 55) u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R (R Z2193 u44 44) u59 59),(R Z3181 u64 64)⟩,⟨⟨Z770,(R (R Z4848 u8 8) u72 72),Z770,Z770⟩,⟨Z1530,(R (R Z7182 u10 10) u74 74),Z1530,Z1530⟩,Z2388,Z3410⟩,⟨⟨(R u27 Z941 27),Z5199,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1652 128),(R (R Z7351 u55 55) u119 119),(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2584,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27592 ok27592)
