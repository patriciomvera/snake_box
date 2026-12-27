import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s26383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 8855446060660679245876) (lf 3154452519) (lf 3154452519)) (node (lf 7121298999747529801888) (lf 891789696731037708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141303419363565) (lf 8191093047033168429088) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 110512261243017) (lf 1116976280136253464) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059277) (lf 999897532962947084) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916693) (lf 8781496932788888633356) (lf 14295916693) (lf 14295916693)) (node (lf 16846119099) (lf 8707709969688055742500) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143619751945) (lf 6641539518842936737816) (lf 18143619751945) (lf 18143619751945)) (node (lf 417811) (lf 11006271524) (lf 417811) (lf 417811)) (node (lf 123710025195735) (lf 96762392346638) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358904033) (lf 8117459201921619902512) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8191210140627843104918) (lf 7084387480700872769566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224218816401005428890) (lf 6051198663690790535176) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134706081079461) (lf 999880487445594132) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195179) (lf 1153042459476590672) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 123154967126112) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 9372062987713613070400) (lf 101716705222821) (lf 101716705222821)) (node (lf 1468229559387742214) (lf 8191020978444014092300) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2056419) (lf 8781442900588476366880) (lf 2056419) (lf 2056419))) (node (node (lf 148437157003279) (lf 810740301567524904) (lf 148437157003279) (lf 148437157003279)) (node (lf 1433647) (lf 135802302988302) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 990868890010189836) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664527037) (lf 120957285662756) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269787) (lf 7084333434206809341976) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 990890336124108848) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1843297) (lf 655374) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8707854091473201627184) (lf 3162371) (lf 3162371))) (node (node (lf 15100813471) (lf 8855247895680004816936) (lf 15100813471) (lf 15100813471)) (node (lf 12953559227) (lf 6272613635771236352008) (lf 12953559227) (lf 12953559227)) (node (lf 16846282987) (lf 6936696432321592819738) (lf 16846282987) (lf 16846282987)) (node (lf 3350935) (lf 1153043558988234840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 1144001176099864606) (lf 11074183301) (lf 11074183301)) (node (lf 96218878664867) (lf 9372063014101892137072) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933703852041) (lf 8707583855704349605900) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980549813) (lf 990879885126467616) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 1026916382216585262) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 990890334245060628) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 140746884644876) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204578824415) (lf 9445525692740786323498) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14832328853) (lf 7896107267041817853976) (lf 14832328853) (lf 14832328853)) (node (lf 1515577) (lf 1062958375723958342) (lf 1515577) (lf 1515577)) (node (lf 70925010313249) (lf 8117261028144852451348) (lf 70925010313249) (lf 70925010313249)) (node (lf 3244301) (lf 8781641074365243818044) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 6862999537914772619308) (lf 15235080355) (lf 15235080355)) (node (lf 4362592303) (lf 8117333079141820743688) (lf 4362592303) (lf 4362592303)) (node (lf 1135039063399366828) (lf 8117360110635189665818) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342673))) (node (node (node (lf 891803995751907463) (lf 1135030260728823904) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 59926403964941) (lf 12013600776) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 8117333081340843999244) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477940) (lf 8781713116566119088160) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117110136316053) (lf 1116998270368809024) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 806234503990509600) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305051) (lf 87966299193358) (lf 15101305051) (lf 15101305051)) (node (lf 70927023743041) (lf 1062942977796210730) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 990895282853200020) (lf 9298275989428408090648) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16711688377) (lf 14765416540) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 8117333085738890510356) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 8707854103567829532742) (lf 3195163) (lf 3195163))) (node (node (lf 125905692565667) (lf 9298167914032467279916) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356162593) (lf 9127460872) (lf 35738356162593) (lf 35738356162593)) (node (lf 140203773452463) (lf 1153006175592775706) (lf 140203773452463) (lf 140203773452463)) (lf 3359079)))) (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 9298023806540972556346) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 999876089398542348) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507124990128) (lf 6494019613846566944800) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7379454317793297612932) (lf 783713206245113886) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 1062947927746248716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364884) (lf 8191246158425383026700) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926889361469) (lf 108862657576996) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 84628054252200188107210772) (lf 7895918115857467949080) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466515) (lf 1062947929356861476) (lf 1466515) (lf 1466515)) (node (lf 123710025162911) (lf 11811553294) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224751809) (lf 8781541988576371720240) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1318945) (lf 9371954882630858309662) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 8117233999950018412552) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 1153002877057892372) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 1153043558988234832) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 139647641542782) (lf 1409359877) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 9150593976835685220424) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118210990497927) (lf 7305604284502109274124) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224480056518695862450) (lf 103364830920736) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 97317584773257) (lf 1080956279210246184) (lf 97317584773257) (lf 97317584773257)) (node (lf 25841409253391) (lf 120958292295694) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526963769431) (lf 1071933684510818316) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445872513899808129212) (lf 8707863092075386617892) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 155035032051730) (lf 7379508360984463310872) (lf 155035032051730) (lf 155035032051730)) (node (lf 1515671) (lf 1153019922709741616) (lf 1515671) (lf 1515671)) (node (lf 53332690051105) (lf 122052099637262) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293443) (lf 9445732861622180626480) (lf 3293443) (lf 3293443))) (node (node (lf 15100813465) (lf 7896161319033439420456) (lf 15100813465) (lf 15100813465)) (node (lf 16980091067) (lf 8191075019440519381000) (lf 16980091067) (lf 16980091067)) (node (lf 1941613) (lf 8707583863400931000346) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 122060555403356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 783720902490964012) (lf 1006706695) (lf 1006706695)) (node (lf 8633913990596238000266) (lf 98415417606152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1925327) (lf 7305649320498383061004) (lf 1925327) (lf 1925327)) (node (lf 9298276040562678857908) (lf 1153009474127724576) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46732801155093) (lf 1135002773273673774) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 806232304564568090) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846135515) (lf 990873288056143886) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099733975230) (lf 8707709972986590625834) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805747853) (lf 8265096191712208519192) (lf 10805747853) (lf 10805747853)) (node (lf 8120639541) (lf 135804584968272) (lf 8120639541) (lf 8120639541)) (node (lf 70925010214945) (lf 8117288049742616723476) (lf 70925010214945) (lf 70925010214945)) (node (lf 3211535) (lf 140750105870396) (lf 3211535) (lf 3211535))) (node (node (lf 29140078370853) (lf 9297969755648862617644) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 792708306576998408) (lf 8523341855) (lf 8523341855)) (node (lf 69826438291503) (lf 8117414153830718210074) (lf 69826438291503) (lf 69826438291503)) (lf 3178845))) (node (node (node (lf 9740205152082650513412) (lf 1135043454868357240) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538393350157) (lf 806225706555179020) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513271053890756680) (lf 8781415867995595816972) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140754200477880) (lf 8117333094534983532580) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5838675991) (lf 1144031962760986710) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766673) (lf 891811143248035872) (lf 106114751766673) (lf 106114751766673)) (node (lf 139103322218709) (lf 1062937480237678606) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889590849) (lf 120957688315946) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1302559) (lf 9150341752166807830558) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 76974940848136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15772475619) (lf 8117360107336654782484) (lf 15772475619) (lf 15772475619)) (node (lf 3490079) (lf 130855172161606) (lf 3490079) (lf 3490079))) (node (node (lf 125906229469349) (lf 9372026947921477763116) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 1062924286098604040) (lf 70922862469153) (lf 70922862469153)) (node (lf 9372026984762365821102) (lf 1062934181703254042) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 92368641548328) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 8855446067257749012544) (lf 11745419399) (lf 11745419399)) (node (lf 15302557896) (lf 5682263784414951669772) (lf 15302557896) (lf 15302557896)) (node (lf 111830139851395718072385586) (lf 8191120068630932701216) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269899) (lf 900806796556959774) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 1153057303689166860) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215052822) (lf 9445624755439914237964) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067180253) (lf 999889283538616356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101715631349909) (lf 6346436649659320827928) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973625493) (lf 990890335721455658) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699612319) (lf 108857020432398) (lf 140202699612319) (lf 140202699612319)) (node (lf 141303956119745) (lf 11811815472) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 53330676293657) (lf 6862963506918730334248) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860077) (lf 6051225685288554807304) (lf 68723570860077) (lf 68723570860077)) (node (lf 1108016365720846502) (lf 8191345242015231868948) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309873) (lf 1071986461069115472) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 783713205909569566) (lf 2483200005) (lf 2483200005)) (node (lf 828759099802173576) (lf 9150593984532266614870) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 963883583378350214) (lf 8781343810401557757964) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8121131061) (lf 8707755003485306273824) (lf 8121131061) (lf 8121131061))) (node (node (lf 96767761850504) (lf 810742500590780460) (lf 96767761850504) (lf 96767761850504)) (node (lf 131404458762415) (lf 806232304161914900) (lf 131404458762415) (lf 131404458762415)) (node (lf 66526426882073) (lf 8781641047976964751372) (lf 66526426882073) (lf 66526426882073)) (node (lf 70927023726687) (lf 8781713118765142343716) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14698111123) (lf 7084387477402337886232) (lf 14698111123) (lf 14698111123)) (node (lf 1466519) (lf 990895284127760444) (lf 1466519) (lf 1466519)) (node (lf 70925010329681) (lf 1071977664975962126) (lf 70925010329681) (lf 70925010329681)) (node (lf 3178761) (lf 8781713125362212110384) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454609) (lf 9150548923247225389096) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953559213) (lf 738665111048454152) (lf 12953559213) (lf 12953559213)) (node (lf 130307900350637) (lf 90170288537626) (lf 130307900350637) (lf 130307900350637)) (node (lf 3227975) (lf 130856648556636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 864793392365174842) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350187) (lf 806237800914829320) (lf 33538393350187) (lf 33538393350187)) (node (lf 1925259) (lf 8191093036038052151308) (lf 1925259) (lf 1925259)) (node (lf 974935) (lf 8781641058972081029152) (lf 974935) (lf 974935))) (node (node (lf 10182981059645083369476) (lf 1080962876280012852) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11215908654132681343016) (lf 98416626106394) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070875) (lf 84667764260878) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841401) (lf 108863060230186) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14832377997) (lf 8265105198911463276568) (lf 14832377997) (lf 14832377997)) (node (lf 8120639529) (lf 135805658841168) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490593) (lf 6493992585651732906004) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326223) (lf 13288210502) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 8265006130714777223212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 8117414143935113560072) (lf 17114341567) (lf 17114341567)) (node (lf 140203907735787) (lf 8707755000186771390490) (lf 140203907735787) (lf 140203907735787)) (lf 3244383))) (node (node (node (lf 110510650499207) (lf 756688309945958424) (lf 110510650499207) (lf 110510650499207)) (node (lf 59927477723149) (lf 806234502648332300) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916691) (lf 8117360102938608271372) (lf 14295916691) (lf 14295916691)) (node (lf 17114833147) (lf 792723699739787300) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429659287) (lf 1135030261064368224) (lf 14429659287) (lf 14429659287)) (node (lf 132503030800529) (lf 16577200160) (lf 132503030800529) (lf 132503030800529)) (node (lf 1135030266232520916) (lf 11006148622) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926621089889) (lf 130853293113386) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 17044242358287) (lf 7084324430306089467934) (lf 17044242358287) (lf 17044242358287)) (node (lf 67624059232283) (lf 74772159512584) (lf 67624059232283) (lf 67624059232283)) (node (lf 1876069) (lf 8117414150532183326740) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 122052099637328) (lf 3277089) (lf 3277089))) (node (node (lf 125905692565637) (lf 7084387492795500675124) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744817) (lf 8707854069482969071624) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856946257) (lf 122056126218266) (lf 62129856946257) (lf 62129856946257)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 102264246198330) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 9150666030031676768320) (lf 26940786647049) (lf 26940786647049)) (node (lf 15302557828) (lf 6936642381429482881036) (lf 15302557828) (lf 15302557828)) (node (lf 2007251) (lf 792721500716531744) (lf 2007251) (lf 2007251))) (node (node (lf 11611021453) (lf 1134993977180651550) (lf 11611021453) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 98417296834574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553951382) (lf 9395896332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653533) (lf 1153011673150914596) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828750302635278484) (lf 6641602569237720039448) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759972) (lf 891811144321777712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9371954918371161194654) (lf 1062958370958917646) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9482770506747171569856) (lf 1062946276331159600) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1297089473536073752) (lf 6641611585233067819048) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 68723570810925) (lf 693629115311538184) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726115) (lf 122055723565076) (lf 15906726115) (lf 15906726115)) (node (lf 3424567) (lf 1062970465587003480) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122437) (lf 954849991749959710) (lf 1122437) (lf 1122437)) (node (lf 10994520702001000833058) (lf 9298276029010826690656) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1646665) (lf 720652911562194956) (lf 1646665) (lf 1646665)) (node (lf 16712114389) (lf 999887084515360800) (lf 16712114389) (lf 16712114389))) (node (node (lf 1812127763) (lf 810743600102408238) (lf 1812127763) (lf 1812127763)) (node (lf 1071953480082866342) (lf 98416223453204) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526426865689) (lf 8781650055176219508748) (lf 66526426865689) (lf 66526426865689)) (node (lf 115457138711701987074490430) (lf 792726998811541546) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10805797005) (lf 9150422813661565763608) (lf 10805797005) (lf 10805797005)) (node (lf 1368215) (lf 135802974240838) (lf 1368215) (lf 1368215)) (node (lf 70925010313305) (lf 17180917774) (lf 70925010313305) (lf 70925010313305)) (node (lf 3293449) (lf 8781541995173441486908) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 9371954888128416448552) (lf 11208532131) (lf 11208532131)) (node (lf 16980091061) (lf 8781388844198808289288) (lf 16980091061) (lf 16980091061)) (node (lf 1135039063399416036) (lf 93468823470106) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211601) (lf 130856782774366) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208302727) (lf 1135012668542779456) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 135798813491208) (lf 24741897609229) (lf 24741897609229)) (node (lf 663565) (lf 6936741460621285212172) (lf 663565) (lf 663565)) (node (lf 2023639) (lf 9445732852826087604256) (lf 2023639) (lf 2023639))) (node (node (lf 14295408787) (lf 1135009370343440442) (lf 14295408787) (lf 14295408787)) (node (lf 97318524526737) (lf 999897533902471194) (lf 97318524526737) (lf 97318524526737)) (node (lf 1810525) (lf 738678302235164686) (lf 1810525) (lf 1810525)) (node (lf 70927023808625) (lf 93464394596394) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 14832607381) (lf 8486511163792654336024) (lf 14832607381) (lf 14832607381)) (node (lf 12416622745) (lf 135804584968280) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564941984) (lf 8707601874500905631764) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277077) (lf 990900775847395398) (lf 3277077) (lf 3277077))) (node (node (lf 95119098552483) (lf 8855392013067104190508) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 108860778528776) (lf 12819226783) (lf 12819226783)) (node (lf 140203907735727) (lf 999883785980477466) (lf 140203907735727) (lf 140203907735727)) (lf 3440993))) (node (node (node (lf 110511187370117) (lf 900803498022076440) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 846775145632071692) (lf 130304007577771) (lf 130304007577771)) (node (lf 981902380739747986) (lf 9445525676248111906828) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 17114816747) (lf 8707655926492527198244) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429708439) (lf 1144046256412147824) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320592) (lf 98417297195044) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825498701855) (lf 93463857414158) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002361) (lf 8707709976285125509168) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122606352326807) (lf 8264925058224903012382) (lf 122606352326807) (lf 122606352326807)) (node (lf 138001528610971) (lf 1062924286097997832) (lf 138001528610971) (lf 138001528610971)) (node (lf 15906676963) (lf 8707754996888236507156) (lf 15906676963) (lf 15906676963)) (node (lf 3227941) (lf 999920069864292432) (lf 3227941) (lf 3227941))) (node (node (lf 8412526037914533249156) (lf 8265006135112823734324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728417) (lf 140746616209416) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129856716849) (lf 6493992592248802672672) (lf 62129856716849) (lf 62129856716849)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 9298167918430513791028) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 76971182768140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507192107185) (lf 90170691190816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6198790635083801870468) (lf 1143997877900525592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884139) (lf 1112511163147206668) (lf 130304812884139) (lf 130304812884139)) (node (lf 16443482325) (lf 891789697402585100) (lf 16443482325) (lf 16443482325)) (node (lf 9372081034554964132026) (lf 8781496945983028166692) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 48930482233365) (lf 6862900447727854010392) (lf 48930482233365) (lf 48930482233365)) (node (lf 1482931) (lf 12013830180) (lf 1482931) (lf 1482931)) (node (lf 140202833862875) (lf 96762929217550) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358904001) (lf 8191246178216592326704) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 999903581619609754) (lf 9371783745845017919518) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9224227823600260169882) (lf 6272559592575707807752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676901) (lf 9932767252) (lf 15906676901) (lf 15906676901)) (node (lf 3244331) (lf 14898937936) (lf 3244331) (lf 3244331)))) (node (node (node (lf 729663413244969092) (lf 131951060148336) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 97318121808009) (lf 9372081002112122585152) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211393167559) (lf 81373255860236) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056403) (lf 9445525687243228184608) (lf 2056403) (lf 2056403))) (node (node (lf 88520417976457) (lf 837761899331797032) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941189349391) (lf 12013142030) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526426882133) (lf 999876089399148556) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104127525053) (lf 8707854084876131860516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1270046982769172498) (lf 8264925054926368129048) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1515699) (lf 999897535378866224) (lf 1515699) (lf 1515699)) (node (lf 53332690051161) (lf 129749620490254) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195139) (lf 9445723854422925869104) (lf 3195139) (lf 3195139))) (node (node (lf 106113677910161) (lf 8264979106917989695528) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472891) (lf 6493974564656153624584) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943787) (lf 720660608680460314) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 15838576728) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1220741) (lf 774711504212951080) (lf 1220741) (lf 1220741)) (node (lf 6862972516324592599178) (lf 9372081028500401651824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 8781370831999322030092) (lf 13490512009) (lf 13490512009)) (node (lf 16443547861) (lf 999887084515426336) (lf 16443547861) (lf 16443547861))) (node (node (lf 7748434236364146507923) (lf 1035923581471342638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 12013699092) (lf 26941189365801) (lf 26941189365801)) (node (lf 103971162662587912732344344) (lf 8781713105571002810380) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140203773386943) (lf 7305757423382114566186) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12684845197) (lf 8265042148516679974936) (lf 12684845197) (lf 12684845197)) (node (lf 4362543157) (lf 12013207632) (lf 4362543157) (lf 4362543157)) (node (lf 70925010280529) (lf 6051252713483388846100) (lf 70925010280529) (lf 70925010280529)) (node (lf 3260685) (lf 122058407919676) (lf 3260685) (lf 3260685))) (node (node (lf 15235113123) (lf 7084360466799689891884) (lf 15235113123) (lf 15235113123)) (node (lf 4362592287) (lf 93467615510536) (lf 4362592287) (lf 4362592287)) (node (lf 1957999) (lf 8191147086930162090010) (lf 1957999) (lf 1957999)) (lf 3359063))) (node (node (node (lf 1122313) (lf 1144037459983581280) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 16577003528) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 8191120057635816423436) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315284664) (lf 9445804910420125663264) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295670933) (lf 1135012668878323776) (lf 14295670933) (lf 14295670933)) (node (lf 132503030849681) (lf 806237802525442080) (lf 132503030849681) (lf 132503030849681)) (node (lf 139103053766869) (lf 87966836064270) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023611969) (lf 1071950177185169450) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 990895282853200012) (lf 9372062965723380514840) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12416524441) (lf 16577691740) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 93468420816916) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 8781641079862801956934) (lf 3244315) (lf 3244315))) (node (node (lf 99517413531813) (lf 9371954890327439704108) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221944865) (lf 1062924286098538504) (lf 35738221944865) (lf 35738221944865)) (node (lf 9372026984762366017742) (lf 990876586591584282) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3211631)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 8855446063959214129210) (lf 15503532199) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 9395355660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140753663541424) (lf 6936741471616401489952) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 7379454317793767399558) (lf 810734804009386014) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304007577765) (lf 1071955127001006092) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 8781541981979301953572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88520954929301) (lf 8264852997332330070040) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661720085) (lf 806241101731463210) (lf 33538661720085) (lf 33538661720085)) (node (lf 140202833862863) (lf 1153018270220419086) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224686305) (lf 96762929479728) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 35736342749209) (lf 9372080983420424912926) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 81372987424776) (lf 68723839311931) (lf 68723839311931)) (node (lf 13208400238163494748198) (lf 990873288056700948) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178801) (lf 15838576720) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 711652313336627224) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173604) (lf 8265105231896812109908) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127007083520135) (lf 693631313797922828) (lf 127007083520135) (lf 127007083520135)) (node (lf 8389599349) (lf 8781496943784004911136) (lf 8389599349) (lf 8389599349))) (node (node (lf 87970662154376) (lf 1116985076229275688) (lf 87970662154376) (lf 87970662154376)) (node (lf 34637770743823) (lf 1466382) (lf 34637770743823) (lf 34637770743823)) (node (lf 53332287348761) (lf 8191345237617185357836) (lf 53332287348761) (lf 53332287348761)) (node (lf 9335178535360133824700) (lf 129753378816036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1270046982769172498) (lf 7822230218754297856024) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 2023609) (lf 1153018270221000752) (lf 2023609) (lf 2023609)) (node (lf 53332690018385) (lf 720910) (lf 53332690018385) (lf 53332690018385)) (node (lf 3318163) (lf 129754184122416) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 8265096200508301541416) (lf 12953329809) (lf 12953329809)) (node (lf 106115557138605) (lf 87970057289736) (lf 106115557138605) (lf 106115557138605)) (node (lf 68727060930605) (lf 7305649328194964455450) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 8707863122861712195676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 837764098019508268) (lf 1543577607) (lf 1543577607)) (node (lf 8633913991695749628042) (lf 806225706286743560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695883) (lf 738667310071709708) (lf 1695883) (lf 1695883)) (node (lf 991351) (lf 8191345248612301635616) (lf 991351) (lf 991351))) (node (node (lf 10182836929063844724740) (lf 837768496401563700) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737416605737) (lf 806234503587856410) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 9932275726) (lf 14832853147) (lf 14832853147)) (node (lf 9445881518900173848766) (lf 8781496949281563050026) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12684894357) (lf 9150539907251877609496) (lf 12684894357) (lf 12684894357)) (node (lf 4362543145) (lf 1466448) (lf 4362543145) (lf 4362543145)) (node (lf 106390194929471084095537184) (lf 8191075026037589147668) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244303) (lf 108857557385286) (lf 3244303) (lf 3244303))) (node (node (lf 55528894308389) (lf 7084387488397454164012) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 8117360100739585015816) (lf 12953575611) (lf 12953575611)) (node (lf 1648379043718676526) (lf 891797393983979546) (lf 1648379043718676526) (lf 1648379043718676526)) (lf 3195229))) (node (node (node (lf 9740205152083657170950) (lf 1144050654123114616) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59927477755949) (lf 666609718650896396) (lf 59927477755949) (lf 59927477755949)) (node (lf 5839167571) (lf 9445498654650347634700) (lf 5839167571) (lf 5839167571)) (node (lf 8523849851) (lf 93469494558756) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893331) (lf 1026943870007279712) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607917) (lf 135800424103968) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101305045) (lf 891802890870751246) (lf 15101305045) (lf 15101305045)) (node (lf 70926889525345) (lf 8707854088174666743850) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 18144022454287) (lf 9297915704756752678942) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 666607512983814152) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 96766955749396) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 140750776959046) (lf 3178785) (lf 3178785))) (node (node (lf 125905424130181) (lf 9372062976718496792620) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 1071931485487562760) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9372026984762097385646) (lf 8191345245313766752282) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 94567664803884) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 9150593972437638709312) (lf 15503581351) (lf 15503581351)) (node (lf 14228717700) (lf 5903624713299868942348) (lf 14228717700) (lf 14228717700)) (node (lf 2023669) (lf 93469226123296) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 963857191340261406) (lf 1400971) (lf 1400971)) (node (lf 130304812884133) (lf 98416625664014) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976631495) (lf 76971720179724) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067180221) (lf 11006509092) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715631349897) (lf 6420223625954293252120) (lf 101715631349897) (lf 101715631349897)) (node (lf 103915996881045) (lf 12013879338) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202699579551) (lf 108857557303310) (lf 140202699579551) (lf 140202699579551)) (node (lf 141303419248833) (lf 1062946276331094064) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1297071879269629976) (lf 8264916056523206393896) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 35738221977645) (lf 6936669400828223897608) (lf 35738221977645) (lf 35738221977645)) (node (lf 1108012517094375590) (lf 120956211920916) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391797) (lf 1153051255569743952) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 837756401438113822) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802157192) (lf 9150666047623862812768) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1035941177416278150) (lf 6051252709085342334988) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7852433461) (lf 9445624766435030515744) (lf 7852433461) (lf 7852433461))) (node (node (lf 792721505079361672) (lf 837764098355052588) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131403384971431) (lf 1112477078823108628) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287332425) (lf 9445723834631716569100) (lf 53332287332425) (lf 53332287332425)) (node (lf 115457138711704186634747998) (lf 6936768498711723900970) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14698373275) (lf 7822257240352062128152) (lf 14698373275) (lf 14698373275)) (node (lf 1564839) (lf 12617932860) (lf 1564839) (lf 1564839)) (node (lf 53332689952801) (lf 14898937870) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211529) (lf 891816086218522684) (lf 3211529) (lf 3211529))) (node (node (lf 8265006124671624741008) (lf 8855446054063609479208) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139101174472877) (lf 8191093033839028895752) (lf 139101174472877) (lf 139101174472877)) (node (lf 132507057823917) (lf 8707601877799440515098) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260743) (lf 140752253354076) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 1008911878976176192) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 806241099449761800) (lf 26941055131661) (lf 26941055131661)) (node (lf 128657491869834) (lf 90169349013516) (lf 128657491869834) (lf 128657491869834)) (node (lf 2040055) (lf 9445723845626832846880) (lf 2040055) (lf 2040055))) (node (node (lf 10182981059645284720644) (lf 1135006071808557108) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11216124826914795126824) (lf 135800021450778) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698569883) (lf 84668301131790) (lf 14698569883) (lf 14698569883)) (node (lf 70927023841393) (lf 8707755008982864412714) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 14832607393) (lf 9150548914451132366872) (lf 14832607393) (lf 14832607393)) (node (lf 8120639513) (lf 140754065293392) (lf 8120639513) (lf 8120639513)) (node (lf 141302345474209) (lf 738671708118220820) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178773) (lf 1062958370958999622) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414891845003001860) (lf 8855301941074556616748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325103) (lf 103363220307976) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735783) (lf 8781541976481743814682) (lf 140203907735783) (lf 140203907735783)) (lf 3277151))) (node (node (node (lf 110511187370119) (lf 783709907710230552) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292645) (lf 806237801183264780) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 8191147079233580695564) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 792723700276658212) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546515) (lf 1144037460319125600) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607889) (lf 1062947929088426016) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826911) (lf 1062939679260966926) (lf 1826911) (lf 1826911)) (node (lf 70926621089857) (lf 140748897910826) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 34636696870927) (lf 8264916051025648255006) (lf 34636696870927) (lf 34636696870927)) (node (lf 67623924883483) (lf 74772696383496) (lf 67623924883483) (lf 67623924883483)) (node (lf 1603345246266892386) (lf 891794095449096212) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3326241) (lf 720976) (lf 3326241) (lf 3326241))) (node (node (lf 6641602578041397330052) (lf 8264979113515059462196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171377) (lf 122054918258696) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856946225) (lf 129752707727386) (lf 62129856946225) (lf 62129856946225)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 105562781081664) (lf 1335431) (lf 1335431)) (node (lf 10920724715757726105608) (lf 9298239982621621616704) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1630279) (lf 7305577262904345001996) (lf 1630279) (lf 1630279)) (node (lf 2007219) (lf 8191147090228696973344) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 1144001176435408926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 98417699536910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108003719927611542) (lf 1062926485121794060) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224653501) (lf 990882084149723172) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 828746454143238280) (lf 6862963498122637312024) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857885867424759956) (lf 135801497845808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9371954918371161129118) (lf 1071965570347876366) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9482770506746634698944) (lf 1071953475720118320) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 10805829785) (lf 6862972514117985091624) (lf 10805829785) (lf 10805829785)) (node (lf 11658630518499585720364) (lf 8117261021547782684680) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 16846266603) (lf 129752305074196) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 1153042459476590680) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 1008893187278503966) (lf 10000375941) (lf 10000375941)) (node (lf 1342097980676988962) (lf 9372063005305799114848) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 48933703852103) (lf 720652912099065868) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712114357) (lf 10738073632) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570256915) (lf 837765197866680366) (lf 5570256915) (lf 5570256915)) (node (lf 1071961176731410602) (lf 135799618797588) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 66526963769417) (lf 9445732841830971326476) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304358985951) (lf 8117360119431282688042) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14832378011) (lf 9297996766251510611992) (lf 14832378011) (lf 14832378011)) (node (lf 2023591) (lf 990900781685899334) (lf 2023591) (lf 2023591)) (node (lf 53332555800609) (lf 6272586620770541846548) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326217) (lf 12617121852) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 9372062974519473537064) (lf 11476967587) (lf 11476967587)) (node (lf 9298023808194401697964) (lf 7305676339897124077576) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1080994218402152620) (lf 6936768489915630878746) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3244369) (lf 130857722298476) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 1144019867797536832) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 98415418212360) (lf 59926403964965) (lf 59926403964965)) (node (lf 893021) (lf 7305676342096147333132) (lf 893021) (lf 893021)) (node (lf 13872528070710259515448) (lf 129753110380576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117110136283283) (lf 963875883037933632) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 12013748250) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057749) (lf 765699900402040846) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023808609) (lf 990885382684540970) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 14832607373) (lf 9150593950447406153752) (lf 14832607373) (lf 14832607373)) (node (lf 16711622837) (lf 1466456) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668512) (lf 8781388850795878055956) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293461) (lf 13288276038) (lf 3293461) (lf 3293461))) (node (node (lf 99517145063587) (lf 8855401020266358947884) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 74772696924168) (lf 17114325167) (lf 17114325167)) (node (lf 132507191861423) (lf 10335420442) (lf 132507191861423) (lf 132507191861423)) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 963853892805378072) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460059301) (lf 98415686647820) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 7305757406889440149516) (lf 1744981) (lf 1744981)) (node (lf 17114816731) (lf 7305757420083579682852) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429642887) (lf 1135043455203901560) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497287824) (lf 135800692539428) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 69825364418591) (lf 990885382684229646) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002337) (lf 9445579739234849751088) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 122608365609119) (lf 7084360459103108497438) (lf 122608365609119) (lf 122608365609119)) (node (lf 7010609527555859234970) (lf 1071931485486956552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 130307497681061) (lf 8781541973183208931348) (lf 130307497681061) (lf 130307497681061)) (node (lf 3309861) (lf 14764703824) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113556504708) (lf 8855301945472603127860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 8781713103371979554824) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084186161) (lf 6936714450018637217824) (lf 70926084186161) (lf 70926084186161)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 11342766243) (lf 8265006138411358617658) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545760) (lf 76971719639052) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419363505) (lf 8707601881097975398432) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7379382255801213173892) (lf 756691608480841758) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 12013633548) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832803989) (lf 891789697939456012) (lf 14832803989) (lf 14832803989)) (node (lf 2072701) (lf 891802891542118436) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 7084261376612771282968) (lf 48929945329673) (lf 48929945329673)) (node (lf 1532083) (lf 11006828580) (lf 1532083) (lf 1532083)) (node (lf 123710025195679) (lf 990888681219162126) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358772929) (lf 108863462883376) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 999903581619609750) (lf 8265006123018195828766) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1548349) (lf 6936642379230459625480) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 1062930883168305172) (lf 16443547813) (lf 16443547813)) (node (lf 3260715) (lf 1062971565098647632) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 136349106659448) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 8265105225299742343240) (lf 101716168319113) (lf 101716168319113)) (node (lf 127007486189767) (lf 8781316788803793485836) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056371) (lf 846764696781946912) (lf 2056371) (lf 2056371))) (node (node (lf 97316510998665) (lf 864783497096069160) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026184060971) (lf 12013207566) (lf 61026184060971) (lf 61026184060971)) (node (lf 48934106603545) (lf 9395961868) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872513900345131196) (lf 8781641061171104284708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 155033153003538) (lf 6862999526919656341528) (lf 155033153003538) (lf 155033153003538)) (node (lf 1564857) (lf 12013928496) (lf 1564857) (lf 1564857)) (node (lf 53332690051153) (lf 130849266335758) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227907) (lf 122057602613296) (lf 3227907) (lf 3227907))) (node (node (lf 10805780625) (lf 8265006128515753967656) (lf 10805780625) (lf 10805780625)) (node (lf 139100906021045) (lf 6936696422425988169736) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772442795) (lf 8191075029336124031002) (lf 15772442795) (lf 15772442795)) (node (lf 3408193) (lf 15972810840) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1351813) (lf 783718703467708456) (lf 1351813) (lf 1351813)) (node (lf 8633859947400709554314) (lf 9372081032898448162936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490503816) (lf 9445453618654073847820) (lf 13490503816) (lf 13490503816)) (node (lf 16443547829) (lf 10738139168) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 1080959577745129518) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 1062947928283119636) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967087323) (lf 792714901499052046) (lf 14967087323) (lf 14967087323)) (node (lf 9445881521099734106334) (lf 8117414162626811232298) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832328845) (lf 9150485864056349065240) (lf 14832328845) (lf 14832328845)) (node (lf 3825639465) (lf 16576610384) (lf 3825639465) (lf 3825639465)) (node (lf 53332287299617) (lf 720657309608706068) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 129754989428796) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 8264952087519248678956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523358271) (lf 8707628889501600137224) (lf 8523358271) (lf 8523358271)) (node (lf 62129856897071) (lf 96767358402586) (lf 62129856897071) (lf 62129856897071)) (lf 3490135))) (node (node (node (lf 9740061028098481635332) (lf 1117024658312331376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055082509) (lf 1062947927477813256) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 93467883945996) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284664) (lf 7305676355290286866468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7822230218758660702340) (lf 1144019868133081152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 806241101060374560) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853205) (lf 990879885126008846) (lf 14832853205) (lf 14832853205)) (node (lf 70926889590897) (lf 1153014971685797930) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 990895282450497676) (lf 6420223629252828135454) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16711622825) (lf 1062970470351863900) (lf 16711622825) (lf 16711622825)) (node (lf 15772459235) (lf 7305703368091958116372) (lf 15772459235) (lf 15772459235)) (node (lf 3277083) (lf 122059079008326) (lf 3277083) (lf 3277083))) (node (node (lf 95119098552453) (lf 9150666019036560490540) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862567473) (lf 1071931485487497224) (lf 70922862567473) (lf 70922862567473)) (node (lf 9372026984762366017710) (lf 999883785980543002) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3285391)))) (node (node (node (node (lf 1161947396767268868) (lf 83572548526104) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 11745419427) (lf 9298167921729048674362) (lf 11745419427) (lf 11745419427)) (node (lf 15369674953) (lf 1062926485121253388) (lf 15369674953) (lf 15369674953)) (node (lf 140753663525040) (lf 765699902952259616) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 7379454317793767399556) (lf 837756401773658142) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812916909) (lf 1112519959240359948) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232775721031) (lf 8707754992490189996044) (lf 52232775721031) (lf 52232775721031)) (node (lf 114852675792889672658288700) (lf 90165859713060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88520954929289) (lf 9150296712871999160344) (lf 88520954929289) (lf 88520954929289)) (node (lf 64325524299813) (lf 98417699848234) (lf 64325524299813) (lf 64325524299813)) (node (lf 140202833862815) (lf 990895278289027086) (lf 140202833862815) (lf 140202833862815)) (node (lf 141303956250849) (lf 990888681219424304) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 53328528793625) (lf 6420241649148895789096) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 8707529810309797806088) (lf 33539064504365) (lf 33539064504365)) (node (lf 131407143526599) (lf 9932832788) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211569) (lf 15972810832) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 837753102903230488) (lf 1409392645) (lf 1409392645)) (node (lf 792726454291169416) (lf 9150548947436481200212) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 127008023044231) (lf 84671790792716) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121131109) (lf 891800692518862880) (lf 8121131109) (lf 8121131109))) (node (node (lf 96766755176584) (lf 1134999474738790440) (lf 96766755176584) (lf 96766755176584)) (node (lf 61026049810447) (lf 129754385448974) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526426882121) (lf 120955675049996) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445872510601273245884) (lf 130852890460196) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550660251) (lf 8264952076524132401176) (lf 12550660251) (lf 12550660251)) (node (lf 1564851) (lf 1153057306105086000) (lf 1564851) (lf 1564851)) (node (lf 70925010329689) (lf 14764703758) (lf 70925010329689) (lf 70925010329689)) (node (lf 3514795) (lf 130853695766576) (lf 3514795) (lf 3514795))) (node (node (lf 15100813457) (lf 9150539916047970631720) (lf 15100813457) (lf 15100813457)) (node (lf 12953559221) (lf 8707583853505326350344) (lf 12953559221) (lf 12953559221)) (node (lf 132507057873125) (lf 738675006653104154) (lf 132507057873125) (lf 132507057873125)) (node (lf 3162439) (lf 9445732885811436437596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 1080958477897957420) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 806229004821676040) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 738667310608580620) (lf 1925339) (lf 1925339)) (node (lf 1040503) (lf 120957017227296) (lf 1040503) (lf 1040503))) (node (node (lf 10182981044251920580612) (lf 864790094165835828) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 62125695672361) (lf 806237802122788890) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967070931) (lf 720660604922314766) (lf 14967070931) (lf 14967070931)) (node (lf 9408965512754617893054) (lf 891806190077001770) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832378005) (lf 9298113859841822457880) (lf 14832378005) (lf 14832378005)) (node (lf 4362543129) (lf 2023504) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490653) (lf 87970862596116) (lf 141302345490653) (lf 141302345490653)) (node (lf 3260687) (lf 990900775847329862) (lf 3260687) (lf 3260687))) (node (node (lf 88253503491431971867082756) (lf 8264979109117012951084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 96766150443016) (lf 12953575599) (lf 12953575599)) (node (lf 1648386740367253550) (lf 891797394520850458) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3244381))) (node (node (node (lf 9740205152083657170948) (lf 1144052853146370172) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926672416781) (lf 806229005090111500) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150867) (lf 7305703363693911605260) (lf 14430150867) (lf 14430150867)) (node (lf 8389615675) (lf 8781415881189735350308) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671562903) (lf 1080987065535823968) (lf 10671562903) (lf 10671562903)) (node (lf 106114751733905) (lf 990890335050367008) (lf 106114751733905) (lf 106114751733905)) (node (lf 16980386013) (lf 90165322481678) (lf 16980386013) (lf 16980386013)) (node (lf 70926889525313) (lf 8781641064469639168042) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 52229017165851) (lf 6641602572536254922782) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638710399003) (lf 720650709317566472) (lf 34638710399003) (lf 34638710399003)) (node (lf 15772442787) (lf 8707655917696434176020) (lf 15772442787) (lf 15772442787)) (node (lf 3211553) (lf 8781713137456840015942) (lf 3211553) (lf 3211553))) (node (node (lf 99517413499013) (lf 8265006131814288850990) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241696) (lf 8191345235418162102280) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9372022478413690945710) (lf 120956614574106) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 95667176431662) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 9298167925027583557696) (lf 1384489) (lf 1384489)) (node (lf 15302459524) (lf 6051198665889813790732) (lf 15302459524) (lf 15302459524)) (node (lf 2056437) (lf 8707628902695739670560) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 1008893187614048286) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 98417028366350) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 990868890010124300) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224719085) (lf 1062939679261327396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6789122479188201341064) (lf 8264898033328603856920) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702322458773) (lf 1062947929759514666) (lf 134702322458773) (lf 134702322458773)) (node (lf 9371954918371161194702) (lf 990900775847247886) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9482770506747171700960) (lf 990888681219489840) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1297089471455674392) (lf 8855211866882985787432) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 68723839311925) (lf 7305604282303086018568) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108016365720617126) (lf 8707854076080038838292) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359031) (lf 999920069864292440) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 864777999202385950) (lf 10000343173) (lf 10000343173)) (node (lf 25841543503907) (lf 9298240000213807661152) (lf 25841543503907) (lf 25841543503907)) (node (lf 1035945575462789254) (lf 6272613637970259607564) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980582645) (lf 87966836457504) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 864785696119324716) (lf 1204243) (lf 1204243)) (node (lf 131404458746027) (lf 806237801720135700) (lf 131404458746027) (lf 131404458746027)) (node (lf 66526963769429) (lf 122055186694156) (lf 66526963769429) (lf 66526963769429)) (node (lf 115457138711704186634747966) (lf 7305703380186586021930) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8043618172539877081226) (lf 7896044216647034552344) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564823) (lf 1062952878165819452) (lf 1564823) (lf 1564823)) (node (lf 70925010329633) (lf 15838576654) (lf 70925010329633) (lf 70925010329633)) (node (lf 3227913) (lf 8117459208518689669180) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 9150593959243499175976) (lf 1335331) (lf 1335331)) (node (lf 16980123837) (lf 90169080578056) (lf 16980123837) (lf 16980123837)) (node (lf 139104396091565) (lf 765696604417376282) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342663) (lf 8781713149551467921500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 1080969473014235200) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416811) (lf 846775145363636232) (lf 59926672416811) (lf 59926672416811)) (node (lf 761937) (lf 8707601870102859120652) (lf 761937) (lf 761937)) (node (lf 2089207) (lf 122056528871456) (lf 2089207) (lf 2089207))) (node (node (lf 117108257235091) (lf 864793392700719162) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161333678124) (lf 135800021516314) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16846119067) (lf 990876586591076366) (lf 16846119067) (lf 16846119067)) (node (lf 70927023841377) (lf 8781541985277836836906) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12684796045) (lf 9298122867041077215256) (lf 12684796045) (lf 12684796045)) (node (lf 12953526453) (lf 120958292295768) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668572) (lf 8117306064141126238228) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195157) (lf 1071965570347958342) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414894044026257412) (lf 9298023798844391161900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 8781496930589865377800) (lf 12819325087) (lf 12819325087)) (node (lf 132507192058031) (lf 84668301574170) (lf 132507192058031) (lf 132507192058031)) (lf 3318163))) (node (node (node (lf 110512261111943) (lf 810731505474502680) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915728511147) (lf 1112482575844458508) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430134419) (lf 96766418878476) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 8117360116132747804708) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 1117024658647875696) (lf 14429642899) (lf 14429642899)) (node (lf 7084346957107568115856) (lf 806237802793877540) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 69825498701911) (lf 792726996127137806) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926620958785) (lf 8191201142220318539824) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 52228882915343) (lf 8855211861385427648542) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399583387) (lf 990866690986328072) (lf 103916399583387) (lf 103916399583387)) (node (lf 1603340847750594596) (lf 891794095985967124) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3178789) (lf 130849266401360) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113757855906) (lf 9297996781644673400884) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557105825) (lf 129751499767816) (lf 106115557105825) (lf 106115557105825)) (node (lf 70926084202577) (lf 130852219371546) (lf 70926084202577) (lf 70926084202577)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 116557897359444) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 9372026958916594040896) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762355195910) (lf 666609716033650700) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2056439) (lf 96767761055776) (lf 2056439) (lf 2056439))) (node (node (lf 148436083138566) (lf 774711504548495400) (lf 148436083138566) (lf 148436083138566)) (node (lf 8707709976289488486540) (lf 98418102239246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108007568553853078) (lf 1071933684510752780) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224522429) (lf 11006574628) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 828750302635278472) (lf 7084324427007554584600) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002839869819446395028) (lf 98418102566960) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9371954918370892693662) (lf 5906235406) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9482770504547611443392) (lf 1153018270220746800) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 10805829777) (lf 8264925063722461151272) (lf 10805829777) (lf 10805829777)) (node (lf 11658900736126696767532) (lf 84671522357256) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15906726059) (lf 130851816718356) (lf 15906726059) (lf 15906726059)) (node (lf 3195197) (lf 14898937944) (lf 3195197) (lf 3195197)))) (node (node (node (lf 11074117765) (lf 1116979578335592478) (lf 11074117765) (lf 11074117765)) (node (lf 1342104577880981547) (lf 9372081019704308629600) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535120453641) (lf 8191075021639542636556) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980549861) (lf 1071944679627030560) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 864786795630952494) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176731410598) (lf 98416223518740) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53332287234073) (lf 129751768203276) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358887647) (lf 96768432144426) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10403094669) (lf 9150449835259330035736) (lf 10403094669) (lf 10403094669)) (node (lf 2023575) (lf 1112510067527876678) (lf 2023575) (lf 2023575)) (node (lf 70925010313297) (lf 7305604288900155785236) (lf 70925010313297) (lf 70925010313297)) (node (lf 3178765) (lf 12617187388) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 8264925065921484406828) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 765686708812726280) (lf 1564735) (lf 1564735)) (node (lf 1135039063399415980) (lf 7305703371390492999706) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260753) (lf 140753461313646) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355901063) (lf 1080987065200279648) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 135798813556744) (lf 33538124898317) (lf 33538124898317)) (node (lf 761869) (lf 765688907835981836) (lf 761869) (lf 761869)) (node (lf 113643749955258445950812216) (lf 130852622024736) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147957909) (lf 1008911879311720512) (lf 12147957909) (lf 12147957909)) (node (lf 132503030849705) (lf 1062947928685772826) (lf 132503030849705) (lf 132503030849705)) (node (lf 1567320846489067604) (lf 792721498568917006) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 70927023808577) (lf 999892582073499690) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 846764701211852940) (lf 9371954879332323426328) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12953526441) (lf 129754385449048) (lf 12953526441) (lf 12953526441)) (node (lf 140752589652128) (lf 6494019607249497178132) (lf 140752589652128) (lf 140752589652128)) (node (lf 3490073) (lf 1153030364848652358) (lf 3490073) (lf 3490073))) (node (node (lf 125905424130211) (lf 8855446056262632734764) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 990866690986868744) (lf 17114325151) (lf 17114325151)) (node (lf 140203773485231) (lf 1062934181703188506) (lf 140203773485231) (lf 140203773485231)) (lf 3375461))) (node (node (node (lf 110511187435657) (lf 1008889889079164952) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119232770189) (lf 135799081992204) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076821) (lf 8117414146134136815628) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114816699) (lf 8117414159328276348964) (lf 17114816699) (lf 17114816699))) (node (node (lf 7895918115861830975622) (lf 1144050654458658936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827363070096) (lf 990890335318802468) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1576312652513853470) (lf 11408850958) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304359002305) (lf 891809488611885104) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 855771900802187414) (lf 7896017198347805163550) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227824150620029098) (lf 5682263782215928414216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789605) (lf 81369766690836) (lf 15369789605) (lf 15369789605)) (node (lf 3375401) (lf 1062970465587003472) (lf 3375401) (lf 3375401))) (node (node (lf 8412526040113757855876) (lf 9298023803242437673012) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197695649) (lf 720652908340822028) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129722499121) (lf 738678305187987488) (lf 62129722499121) (lf 62129722499121)) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 8855301948771138011194) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595480224) (lf 990868890009583628) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141303419347121) (lf 8781388857392947822624) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7379454313395251101828) (lf 774706006990356510) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915728511141) (lf 16577036300) (lf 103915728511141) (lf 103915728511141)) (node (lf 16443416725) (lf 8117459182130410602508) (lf 16443416725) (lf 16443416725)) (node (lf 70926889492541) (lf 8117459195324550135844) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 48930482233353) (lf 7822131139562495524888) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466531) (lf 16577232932) (lf 1466531) (lf 1466531)) (node (lf 140202833862871) (lf 999895880608120846) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224751841) (lf 8707755012281399296048) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 999903581552459926) (lf 8855446048566051340318) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738222026805) (lf 666607517010395144) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820260004) (lf 1071938082557263892) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309867) (lf 1071978764487606352) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 138548129915004) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 9150548940839411433544) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 6493947545257412608012) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859795) (lf 8191201133424225517600) (lf 1859795) (lf 1859795))) (node (node (lf 97317584773261) (lf 1008898685172187176) (lf 97317584773261) (lf 97317584773261)) (node (lf 61026184060943) (lf 16576610318) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348809) (lf 1062926485121859596) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345000124) (lf 122056797306916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 155035032076315) (lf 7084360455804573614104) (lf 155035032076315) (lf 155035032076315)) (node (lf 1515687) (lf 1153018270220443696) (lf 1515687) (lf 1515687)) (node (lf 70925010329693) (lf 140746078945294) (lf 70925010329693) (lf 70925010329693)) (node (lf 3260675) (lf 8707863098672456384560) (lf 3260675) (lf 3260675))) (node (node (lf 12953329817) (lf 8855337967672552390696) (lf 12953329817) (lf 12953329817)) (node (lf 139100906021037) (lf 720650712538939400) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846250155) (lf 87971265249306) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 17180917848) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 1080956278874701864) (lf 1105927) (lf 1105927)) (node (lf 8633913991695816810634) (lf 806221308240166920) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1794255) (lf 6936714439023520940044) (lf 1794255) (lf 1794255)) (node (lf 16443416757) (lf 1062937480238137376) (lf 16443416757) (lf 16443416757))) (node (node (lf 29138736029715) (lf 1116988374764159022) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622121) (lf 1112518860265586708) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853203) (lf 81369229328398) (lf 14832853203) (lf 14832853203)) (node (lf 9445881521099734106302) (lf 103365502009386) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14832607387) (lf 7896161310237346398232) (lf 14832607387) (lf 14832607387)) (node (lf 3825639449) (lf 135804450734160) (lf 3825639449) (lf 3825639449)) (node (lf 70925010280481) (lf 720657310145576980) (lf 70925010280481) (lf 70925010280481)) (node (lf 3162383) (lf 130854501072956) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8781415865796572561416) (lf 4228243487) (lf 4228243487)) (node (lf 69826572574767) (lf 9445525683944693301274) (lf 69826572574767) (lf 69826572574767)) (lf 3277145))) (node (node (node (lf 9740205143286557491204) (lf 1135039056821846128) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416805) (lf 98415686041612) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783569094) (lf 8707628891700623392780) (lf 130856783569094) (lf 130856783569094)) (node (lf 136905708437688) (lf 765702101975515172) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2080579607) (lf 1008923973939626070) (lf 2080579607) (lf 2080579607)) (node (lf 97318390276241) (lf 1112485875721568288) (lf 97318390276241) (lf 97318390276241)) (node (lf 16980353243) (lf 10737680398) (lf 16980353243) (lf 16980353243)) (node (lf 70926889590881) (lf 990885382684606506) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 990895282853150860) (lf 6862945487022662680606) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 16711622809) (lf 630578719991365640) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 792714903646765076) (lf 15369789603) (lf 15369789603)) (node (lf 3293467) (lf 129755660517446) (lf 3293467) (lf 3293467))) (node (node (lf 125905692598437) (lf 9298239971626505338924) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567457) (lf 9127526408) (lf 70922862567457) (lf 70922862567457)) (node (lf 8855513644349823500462) (lf 10335485978) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 86871083409438) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 8412724209487914467392) (lf 15503515811) (lf 15503515811)) (node (lf 14295834757) (lf 1152998479010840588) (lf 14295834757) (lf 14295834757)) (node (lf 958563) (lf 8117333092335960277024) (lf 958563) (lf 958563))) (node (node (lf 1155211) (lf 864777999537930270) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 1153019920293822476) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151126) (lf 8781541968785162420236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224768221) (lf 990882084149657636) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88520954912905) (lf 9297870665461944008728) (lf 88520954912905) (lf 88520954912905)) (node (lf 93091568025198314593337364) (lf 135801095192618) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202699612375) (lf 12616957966) (lf 140202699612375) (lf 140202699612375)) (node (lf 141303956250817) (lf 999895880608383024) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 53330676293663) (lf 6641602578033813061672) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 8781316786604770230280) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407143297191) (lf 1062930883168370708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260721) (lf 17180917840) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483134469) (lf 774706006654812190) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 9150593983432754987092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575865450695) (lf 8707556834106585333772) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8121131093) (lf 108862389141536) (lf 8121131093) (lf 8121131093))) (node (node (lf 96767761850508) (lf 783720902826508332) (lf 96767761850508) (lf 96767761850508)) (node (lf 131403519221931) (lf 806229005626982420) (lf 131403519221931) (lf 131403519221931)) (node (lf 48934106505241) (lf 8707854071681992327180) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089087) (lf 140748495257636) (lf 2089087) (lf 2089087))) (node (node (lf 14698143899) (lf 9297969744653746339864) (lf 14698143899) (lf 14698143899)) (node (lf 1466535) (lf 135802303217724) (lf 1466535) (lf 1466535)) (node (lf 53332690018337) (lf 1062970465587003406) (lf 53332690018337) (lf 53332690018337)) (node (lf 3383707) (lf 140749300564016) (lf 3383707) (lf 3383707))) (node (node (lf 15101075617) (lf 8265105207707556298792) (lf 15101075617) (lf 15101075617)) (node (lf 139101174472885) (lf 8781370829800298774536) (lf 139101174472885) (lf 139101174472885)) (node (lf 139104127639781) (lf 8117306067439661121562) (lf 139104127639781) (lf 139104127639781)) (node (lf 3211591) (lf 129757136912476) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 1080959577409585198) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131685) (lf 1112477078017802248) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794187) (lf 8117306059743079727116) (lf 1794187) (lf 1794187)) (node (lf 974951) (lf 8707854082677108604960) (lf 974951) (lf 974951))) (node (node (lf 10182981059645284720658) (lf 1008905282241953844) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 62126769446953) (lf 806241100657721370) (lf 62126769446953) (lf 62126769446953)) (node (lf 16846151899) (lf 792718200033984526) (lf 16846151899) (lf 16846151899)) (node (lf 2105473) (lf 891806190613872682) (lf 2105473) (lf 2105473))) (node (node (lf 12684894349) (lf 9371900836136794882072) (lf 12684894349) (lf 12684894349)) (node (lf 8120705081) (lf 130853897093200) (lf 8120705081) (lf 8120705081)) (node (lf 123710025212065) (lf 8707583860102396117012) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293455) (lf 999907975236288582) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414894044227608610) (lf 9297996777246626889772) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 7305757404690416893960) (lf 12953575583) (lf 12953575583)) (node (lf 132507192090855) (lf 108861986488346) (lf 132507192090855) (lf 132507192090855)) (lf 3211615))) (node (node (node (lf 92918464454791) (lf 711652313672171544) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124849165) (lf 1112473779751305228) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 792710505600253964) (lf 14698586323) (lf 14698586323)) (node (lf 8523833403) (lf 7305703376888051138596) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893319) (lf 1117015862554853472) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607913) (lf 12013797408) (lf 132504104607913) (lf 132504104607913)) (node (lf 16980353237) (lf 990882084149297166) (lf 16980353237) (lf 16980353237)) (node (lf 70926889394241) (lf 129753781469226) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 52229017165839) (lf 6862963501421172195358) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064422427) (lf 891787497707782152) (lf 33539064422427) (lf 33539064422427)) (node (lf 1053968771944571042) (lf 9445525680646158417940) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3244321) (lf 120952453791824) (lf 3244321) (lf 3244321))) (node (node (lf 125906229502117) (lf 8855446057362144362542) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268019740704) (lf 120955406614536) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1974385) (lf 8707854079378573721626) (lf 1974385) (lf 1974385)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 98965711314996) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 9371954901322555981888) (lf 26940786663461) (lf 26940786663461)) (node (lf 125358554284164) (lf 6493920523659648335884) (lf 125358554284164) (lf 125358554284164)) (node (lf 2007267) (lf 6936768493214165762080) (lf 2007267) (lf 2007267))) (node (node (lf 147337511018500) (lf 1116979578671136798) (lf 147337511018500) (lf 147337511018500)) (node (lf 130304812884109) (lf 135800423710734) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553951430) (lf 999876089399083020) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719069) (lf 1071946878650286116) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 720660063086346376) (lf 6420241640352802766872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 6936804533563976614036) (lf 846775148047990832) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8265145767599913156766) (lf 13288128526) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9482770506747171700928) (lf 11811881008) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1297089473536073758) (lf 9297933724652820332584) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 68723839311917) (lf 693629114774667272) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040960235) (lf 8781641052375011262484) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 14764703832) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 900806796221415454) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 9372026976508780085344) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035945575865442438) (lf 6493974566855176880140) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712114405) (lf 990879885126402080) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 1008900884195442732) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969082534) (lf 806241100255068180) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 53332287332377) (lf 8707863078881247084556) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457138711704186634616894) (lf 792726998274670634) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10805797013) (lf 8264979098121896673304) (lf 10805797013) (lf 10805797013)) (node (lf 2023615) (lf 108863664291910) (lf 2023615) (lf 2023615)) (node (lf 53332555800657) (lf 15972810766) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 108864268189756) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 9298167911833444024360) (lf 2885984291) (lf 2885984291)) (node (lf 12685058221) (lf 8707601867903835865096) (lf 12685058221) (lf 12685058221)) (node (lf 139104127590573) (lf 8117333089037425393690) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178833) (lf 129757271130206) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134560903) (lf 1116998270033264704) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 98415418146824) (lf 33538124898341) (lf 33538124898341)) (node (lf 893009) (lf 8781388846397831544844) (lf 893009) (lf 893009)) (node (lf 2023655) (lf 8707863089876363362336) (lf 2023655) (lf 2023655))) (node (node (lf 12147925139) (lf 1008908580776837178) (lf 12147925139) (lf 12147925139)) (node (lf 11216124835161333661736) (lf 990890334647713818) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9224371956933029675162) (lf 10334978062) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023841345) (lf 9445624771932588654634) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 14832279693) (lf 9371909843336049639448) (lf 14832279693) (lf 14832279693)) (node (lf 12416622761) (lf 135804450734168) (lf 12416622761) (lf 12416622761)) (node (lf 123709958095008) (lf 90169885884436) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227925) (lf 1153030364848586822) (lf 3227925) (lf 3227925))) (node (node (lf 88255274414894044227608580) (lf 8855337969871575646252) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 8191246156226359771144) (lf 17114325179) (lf 17114325179)) (node (lf 140203907735759) (lf 990876586591518746) (lf 140203907735759) (lf 140203907735759)) (lf 3342687))) (node (node (node (lf 110510650499205) (lf 864774701003046936) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292621) (lf 806241099718197260) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 8707655913298387664908) (lf 14698569875) (lf 14698569875)) (node (lf 16980598971) (lf 96768029491236) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546503) (lf 1135039057157390448) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497320616) (lf 806241101328810020) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332690001951) (lf 891806189405683726) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926084087873) (lf 103365904662576) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 86441664369572614550765582) (lf 9371720695450234617886) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 105015911211163) (lf 9126920200) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603345246266892324) (lf 108861583835156) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3195173) (lf 140746079010896) (lf 3195173) (lf 3195173))) (node (node (lf 8412490009117514285188) (lf 7896071253637961613364) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728433) (lf 130851011411976) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084202545) (lf 140747824168986) (lf 70926084202545) (lf 70926084202545)) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 117657408987222) (lf 1335435) (lf 1335435)) (node (lf 97318121824393) (lf 9298276011418640646208) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468229558448218118) (lf 666609716570521612) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 2023651) (lf 8707655924293503942688) (lf 2023651) (lf 2023651))) (node (node (lf 148437156880390) (lf 783718703803252776) (lf 148437156880390) (lf 148437156880390)) (node (lf 8707709976289488437388) (lf 103366105989134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798001593970114710) (lf 1152998479011381260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527069) (lf 1062939679261392932) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 828750302635262088) (lf 8855211858086892765208) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002857884217955877012) (lf 135801497911344) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9371950412022486253726) (lf 122052099571726) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9482761497348356702400) (lf 120958090969136) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12953329823) (lf 8264952085320225423400) (lf 12953329823) (lf 12953329823)) (node (lf 106115557187765) (lf 8707556831907562078216) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040943843) (lf 6493974574551758274586) (lf 16040943843) (lf 16040943843)) (node (lf 3309885) (lf 1062971565098647640) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1155205) (lf 1134993976845107230) (lf 1155205) (lf 1155205)) (node (lf 1342104577746755618) (lf 9298276037806919712880) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 48933166964745) (lf 87970325725196) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980549845) (lf 1153009474127659040) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 1008901983707070510) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664260774) (lf 135799618863124) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769369) (lf 130851279847436) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304358887615) (lf 8707655929791062081578) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684845205) (lf 9298023787849274884120) (lf 12684845205) (lf 12684845205)) (node (lf 9076653869361316282518) (lf 16577511494) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555735073) (lf 693635711844433940) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 120958896275516) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 8855220876281263800364) (lf 11476983971) (lf 11476983971)) (node (lf 4362592315) (lf 765686709349597192) (lf 4362592315) (lf 4362592315)) (node (lf 1135037413930598572) (lf 792718202181648410) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293521))) (node (node (node (lf 13356032135) (lf 1117015862219309152) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 990890333439754248) (lf 59927477723179) (lf 59927477723179)) (node (lf 892941) (lf 765688908372852748) (lf 892941) (lf 892941)) (node (lf 13872496543863466033208) (lf 140748226822176) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14295441557) (lf 1080969473349779520) (lf 14295441557) (lf 14295441557)) (node (lf 106114751783057) (lf 1071955127940530202) (lf 106114751783057) (lf 106114751783057)) (node (lf 139103322218715) (lf 846764694902669326) (lf 139103322218715) (lf 139103322218715)) (node (lf 70927023743073) (lf 11409162282) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 990879889287708812) (lf 9298239960631389061144) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953526425) (lf 999920075568562268) (lf 12953526425) (lf 12953526425)) (node (lf 1859683) (lf 765693305882492948) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 120959567364166) (lf 3162395) (lf 3162395))) (node (node (lf 99517413499043) (lf 9150593961442522431532) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 999873890375827464) (lf 1581121) (lf 1581121)) (node (lf 140203773452495) (lf 1071941381092147226) (lf 140203773452495) (lf 140203773452495)) (lf 3391845))) (node (node (node (lf 110512261177481) (lf 1080947483117223960) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125925) (lf 990890333708189708) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832804051) (lf 103363488743436) (lf 14832804051) (lf 14832804051)) (node (lf 16846250171) (lf 103365099356196) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 1144052853481914492) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 1112510065246175268) (lf 434227) (lf 434227)) (node (lf 1576329145255452702) (lf 846773490995822606) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304358969537) (lf 891809489148756016) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 999887088878043286) (lf 8264952079822667284510) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 9224227824150620029082) (lf 5903624711100845686792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 990873288056635412) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 1071977664975962192) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 9371810779537410097204) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 792710503452491788) (lf 141300197630113) (lf 141300197630113)) (node (lf 70926083956785) (lf 738678305724858400) (lf 70926083956785) (lf 70926083956785)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p26383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x258a401c7870f571e9c359c189011e1aca3d3c0910f32370c0b58d068f3302440b6816f199d1e1e0c48091011e41040bf854d015e05c436b88288d73194c4d446658306215a331c65306ca198a1b9c17502490aae0a98159011e02bc40d880d06be3f1c154c335081107fe0d7840682e706ac2034171889e0244047844b012631e46e38ec11a1605c40b98373100607fc0ba8f290a3640fc7918d6f034a06ac0a9882b1df609741b780970e8a1f543c3823c83ff05cc332817082e705c404781ad015d05c66858b2b01263b045938091011e05c4407837302e6205415582a9055a0684820817f105213cc28486b9103e201440588070fea1e8c3cc81ff02be0fbc40680e906420d4c1a38825206a205a1f7c09101da03740be881707aa0f3c40c8fbf103507fe0b8880f06e602440d0817f0a12207c59684eb103a3c7425184a5104a258c406417382e2203c1b9809101260f6415b8339034205f20b8c0911b8e342c0ba816b1c4605c40b98b2b01263b0459387ab035206bc406881b069a0fbc3d387a30fea201c3cc8805064207fc154881505720adc2e183db0d7220a23d5c0911b8e342c0ba8f2902d6388c0b480931d82023c63c844f0896146c81f87ab103120ae68580911b8e05c40c48b2b01263b040478c79164e0aa441587ab86de3bec0a987aa905720b4428834d1fb919961b9883b0cca2cb441b882b1e3920de04780ac905701f441584bf096e20f44d488388ccb0dcc41d8011106e104c20a8643165a3c7425d84bd107a20ac1b3866490070dcc68580911b8e023c711816b0d6702bc40743738122200c82f837310360ede1e78409065205f21b9c8031a16417c711809102fe13cc59580931d82371c227844b20a220a428a83c501f205f41ea83d9103220541b9836f055a08dc3598efb102620141db8807102e1e8c7df505f8336417c78e50619fa21cf282fc803165a208440684bf096e20944d4881ca0bb03e482dc46d093535be0478c79005a05346b75059811e02ba82bc3d9056e0ce40be50558f621fb43a54f239e46023c22e8c78a0a7027400381249007023c0ce80ae8f57117479147a98f521eac40150518312024400f8011002e112c827817f0a260f740be89ab10420644406504f901e063c410418b901e062c406504d8c6e1062825c3d9056d40ee40d88250dba20a216dc20705b60ada816c6530cc53f9e3298fe490c7194c7f3485d8c461a9a429c3db0bcd1fbe3f7885d10ca1bd442a47efa05a1fbc37888528fdf1bcc37a885c8467218c11947c38fde1f0a431d03b10c540fe1eb903e861f0bfc18750498caa19c4362503389da06bc819504786060ebc1aa8641063540ce048808f20651fbe40387ee90cf219c37486e510a9219e43386f310b1411641386e91035410e2048327056d4106048850d02fd40fe0498091060a19f41c142eb8126023c175829d0126023c00f801105d616cc0fc829890c7216c37a8862a07b18f4353472d8e5a1fda18fc303063d40ee36d86dd10a540de04980911c230c1481b486186060d5418d418383062184374885283071b9c37a885882ff05fc19a81829b4b36941b78e10a0731904353503787960dea81ac6530c760d6c33147a58ac6164a3c9c7a510021e4a3cac67d0d911cbe397879506411f8640387e0a0670ed40b150318ce218a2817c645063940b642b86f710bd1cb6396875ca0570c1432a867d0c510c661818318863b0c0c18e486b90d221ac36b88569d6709c475950298dde21a215dc6710d8d0ae615c83330575409e2ce8759812606ec12246ad8fca1d6218bc303062d1aa635686150d51409618286770701408e32c80f108da1262810c6530c6e26b280fc6210b0d4076182837aa033194c80c4fdd87820fbc1908fdd0f45255e32989568817195c107856b0b21047e30a86230911045e08f8329022d101e2058325080d406e34c871f09e240661b286390ccd405e50b8a370de628ea80aca19147e1b5c520501393a21b744f1501186c608c204dc08f052a00f404d500f86ba08c4328c333080512463288490a01b0d84334500b807e10524d7c653135d26c6047803f013526be1b28668846721ac42f86e310ad08b61168327046526b61b28666935703b407585171297113c01149499292252c4a984a112b526a631c866092c70d9c334495786ce199a25ac4b5136226d425089ac896b12d44d784a3135512d625484b5135125264a38951094625224a3c4a9096a251a4a7c96312ae128c4a750098426158c2c850078c6e1982802c73f0ff61e32801c08f013540063fc877e9fff0abc2f34ffd8512026a7fdc16b1ff3015404e472b8e561e1a3bdc7d50ef53fde26686288f031fec3c04ff58092027a7f9c0551fe30a9c04f47759faa1dd27f7c09f0ef31de43c04fed89a2114a7f5c04f00d13fa6152823a9fcf0d947f2c6350cc93f8e00f8015050a026a7f0c36304551fae40087ea8f5b1fe43d64fdf8eee1fec3994fdd900e1e527edc223010d3f6602a809e9faf1cf47eac7f90e8d3f4e086833e9fa31fe43af4fcf8ec21de63fd8748891f1fb43bc446b88d6123a7e6c65704160cfa7e5c3d70cfa0dfa0f5c1dd03d6008a7e4c36301e2126c7e1811b08c2016c04084329f8f0d7c0d381189f8b082c2c84fc381e212627e0c05d086d3efe1a1838707d507660ec81e50045) (q (ReplayFast.packedGroup 6 0x153428d47478b46092a39ac6650f7d1c4632c86550a3d1c3e32c86550a291c1e3f287648e0b06ec14f46ff80720222364c05b088610ca35bc27b037607da359c28705e919be1848307004519a633485370a8a392a334cf950a7e390a333ccab0a6e328a2ecc71f0bb21c62332c7d50f2114e629c86650a5614dc7d646658a723e042918f888a7314b42a185391ef118ce7e6833f086610d4102844b08c2008c23a84988ba3010c24284128b8f16742294363810e02141b181188b5700e420a451d86c6047228cc51d088e14622a5c5d70ba2114a26dc0f5093111ae32a83d70f290fe632a86c887df02f4011436586ca08c21e3c30301ba0d6418d41918122024c1828190878b21ac1e288590da2216a1e2c6dd0dd221b21e1c86710ae21a43768864877b120431443a98ca6199a1bdc09d069b019c1a1c7470ff21cc20c1c665030640a442f4341a08a20920c8c3d506f5057e0af81ab03210aae155883084031fb439a41918402209c0c8817104660c3e41286e7104108ce329900c840306bc0af419182be0fe481b8451011e024c4138819033e203c119838f0722205c4098299053a07bc2dc870f104a08040c84233901e0fe40d7844f0122112c6dd8cff040205d44128ef50dfe146a100c62b0c960fe40d78821206e206433686cf019202440478093034e203407384bf06a619743f887f30fee20043fa87db0ffe1f643ae8109018a059426c868d0a960dbc0ba8cf4832302446e2415f88a2112c049819120b208cc100871302be0ae41e682db856e084c2f1415f819233740498e0908a2112c2f4815e8403416406480931c1205c42038705040210241e58815103208dc3c34201a0b208cc1b08341104d064604780af019233740488d9f032205d470d8201046740fc1e880c9012638240488d9f011e30dc00f801110320dbc70b83b1075a204c11b8259102a37e416d81f28323032466e80931c120244407817f069a062c10086bd02bf20541568e20819303240c8882702be06241da84070466057c0c486fd04020f1a155c82f046e20ca119c19102be032481988268403113c225851b055614520c8c08f031202ba0afc0c90312023c0af80af104d057e100818902be0f141878233011e02bc0c48091089e05fc225851501f205f41ea83bd09e60f14410881b105220640c8864d0cde203435b83a9023108ce3678fe704650c3e0c4808f015e0324413830f02be02440c4817f0a12062c1e2820108a2112c1e181710e161c1c2f48825101a207c40a84b106850f0e3678fe720750c3e100882902be062404880ed02fa0f5440c866f0c9a032441383bd066e05fc27983c502320c3c35b83a9900a201c3d183ee861f1b3c235903a83170244049905682bf0804064815f061e062c26d8858831705c40648189089e112c1d487a70a3e062c82c88288317062436e90590cb2062c412846b104d0ea60c48841107e1b7441e865308d616aa187c15f02e20804227844b0a361e9c41d88350dc621020afc201089e112c0af851b078d057e0c4808f0cd2171c36780c90312024404780af078e1acc413854d0786057c0b183a90e0e031406f80dd070a2064412881d102e0d3c3178fbf0f260c3a2e3c1890b57023c057818a840303240c4808f040202bc41386fb09b508060c4808f015e080226dc18909da1572235c3671fc90d0e0498eb91a060ab478d42ab81220f3c07c817c8403414440d418d87a21c0c20440c98192062404780af10420804155818d10190aae1e38201019206241a182aa878f0624048817f0f5506360478189015e0244049818d0d660f141e7840102fa0ec41d0833901f2204c40c82b7103e205425582371d710d0e1af834301be04621a1c01f0022005c22580f113550aae064808f031202bc4108685089e13c440e84db1e2a151478642018192023c0c480af1042206c3779051209e06441e2880d01da18ca064c189011e0d0c33485ab068606241008409079615743828407011e024c15580af102a20641d883ad02b213ac4098817103a08dc0648d5c868320943688828840316ac0b8835d06aa0d841af834103121c142e387a70f32023c057855d104a204440a880d102e192c3688201078e039c17f88290642141c3cd84eb103e1f6c40e84b10f8a11aa2e3c5c70d651c1604983cd208516ae1a18189011e19a438887130e0a1b3c2e381890122023c05786b31052208c41287990f4e19341e4866b0c56153435b8805100e1ff40b183850d1616ac3c3c3b11025171e1a1818908a20244047844b012641040bf85090f0e02bc414881f10360f3c389871102fa208c412833901da0adc40688150bd212c42e38f1a8f0f06241e29041068605c41a6885b0da20fac42b4669815e206a1f5c6530cd10f1604883b786520c940be434d81220eda1a1c189011e0d340b886d706864104057882886870d0c359434d8d9e0d0c3c381890122023c05786b3208205fc27988290c9a19ac40183c50d6e2034402834d100e1e8c0b1838507d5200e048818901da05f4192863382320244076817d077a05fc279882907de193433586b70f46201c40243438f0e0624048808f02d20f0c40186cf015e062c0b1815f070a031406e80df102e20741a18633061e1e4c1f548038f0e06242ae47878312023c3c388030a9a02bc0b8818b0dae1ba441488250caa) (ReplayFast.packedGroup 6 0x492868c28b03e9433e84c8452a19b0f5c33e837ca19705ac09290c990060652863c16b218b3f1409250c3803607e2858c47d216143063bc80a0a17f05bc29790bda16642ee0ca90b98ee21d3285bc16b013942d605b80cca16705bc04e50b182060332857c1bb04e607da856c5971e47024479150ab8122118422950a98b06413a853c58318f142962cb84650f7d428e083804900cd42860808066a13f0914124820707a60af284ec2a3013d1ca63958728818f06dc12781cd018e1c9284dc59719451ab635687428ec71d5c3b1421f82ea0282086c10d043d42662cd90978b3218a284ac645063d424e05b8372a12307cc0fb85810635423e30386990b79423620f82a10b12179a845c2591c11422605480390b060a2c111841903ea07dc323801b0106043c089831aa10f123420e4e09836e3822842c9ab0c52166c22950838b7616fc34c860aa103385c1a18064a0ff02fc23c507d804207da433c58310cd41ee20f90551fb141e626484cb108141de2ce8279048941d62d78452a0e7134c31450578d3e415a827c5970516413a838c175013941be0228583165941b6395875aa04f09fc8134fdd80723f723f2c6990b7118ce22185830b55043630184630b2e02a402d803908863f7420980870862044c08690230c661b0c15885e8843f02a402d803908863f742d58413010e043c2bc821f0b221f927e5c2a320ba1d2439f87811f96025a835c73d012d41a61ab86470635419e0539065851e26c2831c0450b0610627ebcfd7012d1b361eb867d0d99417e2b18590a0bb0a8c7ec505b8df21a9a7fac2ad1fe9416622485baa0af26ac22950518b2e413e30185baa08b029c4d85027808a160c20c859d037640a40fd81f706ae409a7e9c1131fa503f624a80fca08706ec12447e58fca10d2820c3d3108140fe27e87d30f6540ce09984d309aa09240e18628a05315fc2df863f0831409e071831aa01b18fc3535009898a11843ef50078f5a1cc27fec5831fcb16fc27784189fbb110c02d80849f97001411d45158d7a14527e4c0f301ee008a7e3cfd501393f16383874d01393f0e05b81249f7f1d2404e4f29836e08ea791c4651fd93c762098f1b8c86161a77dc03103ae03442b8847b08313bd602d80229d83030c0114eb9816e388c150809f0e921d843918d0b036a0dac1244e23848a091c0da836b0e4a1d8c0944e1b8e621eb420e480185463fbc4004e1780923fc2704c2ad0475371e2c4848b0841370e0dc80229b77010c20c45858afa16143144d9f8d7a1c6a6b7c10d044d357601c805b0886021a685c0b7025131e602184850831251e024809c8217042c088833e900f118c21847058b461d1c382824690030a8c11e47ff82ea0dcc003809c8ff70a9c2e647f98a9e1314232851a844f087c113833e8fdb024c02d8c788fcb11b47e447df8126171a3d3c4650f4d1f560478ffc8c9f12fc4a3458b8c9e162a32ec64b0cb9196e325865a8cbf192c32f46b58c9a1ad23cec3050f391e8604988068ebb11943ae47898f421e223a8c7a10ea11c8e3fd87228eef1fec3bb47c790021ffa3d8c8010fbd1e7e3ea879e8f371f943e347258fda1c92393c7ed0f611c863fc872086431e6c190400d8e4e0032391c72300191ca6394800c8e4b1c9400647218e420032683c09102fd136e23a84da8577195415d47a58cae1e924b1c65312c5340e3299006935b194c4d64cff8cae402209ac0910269092604982488487024c12146c58caa1b121c1c30507050e0618283808d9b195436646c78caa1b1a1bec30506f9091e04982468497024c125424581260912330c6530cc11b2e32a86ca81870c24061431b86060c6a2c9c6570b2533d632b8fc48b23195c2c845958cae16520e2c3070389337632c8fc2892f196424b449f8cb2127a24cc6590931127632c849c8f57024c3d54ccf84fe409a3e9c7e50fa51d6613987589957011424185850831328e2318452935713244d54c79806e06ec01147e78faa1f9a596c44508292cae02b8059067d1d1e049874690d31194262854f0a2d1cee014810500cd02363d0873a8117022c007808c8fd718f43524797820e14ec0cc4611809e21a20fec3210c221fac3cb41f583fa00540fa4b2788de135a4d5c4c70c5126a6395876692630dbc46b47618ff61d82436c02101c91eae2d287aa8e7f1fec39f486b83ce08b2434c107087e019a433c045082921961828fca8f0f024c3c3485f8cf60fe241ec3cf107a061242dc83102290dfe18283d506fd2166083806690af239446e86db11c1214632c905a90830c141bf483f86de385241ec3290801126e32c849a8ebf1d7c06687f90ea520ee1f182d49073023c13e81bb049120de2368628906b168c2f447db803607da3b4c01b03e51d563ed876880db1fec3aa406b80da00040354831866a1002416c82d09e120be241847f0fe920b6241882b88fe1fda414c65920b91d5e3f687569017249c1c78930900f169422948058326200e3af87f90ed51ff63e087738f421dca3fbc4530feb16842cf86288fe71a247b047d987c6065a3e5c29d11691f1605b80ca8f7f024422947ab8386092a3d3c6c30a351e8e35e85e88f3b19dc1be47998b4609f43ac47958ff61e723c9c10f01091dc63f287708eff1dfc3fc878a8f231fec3e547878b46114a3aec4c50d7a1d723b2c4c50ebb))) (q (q (ReplayFast.packedGroup 6 0x3aca075c8650bd101e6273815100f102e607780eb004501e60a980790172132426581f103fa069c38f85d90c021c1207bc049069a027a05dc45714c901e603c8957017101e605c83670d2e18e431b90f502a605340a884c90996113465584110832005403c811b066a21043a38249055e0a7a05cc27108be07440a680b90542458205cc271042e0b040e880b90c2e111c22684cb0992054c0a68151098e1c144328841017617b419a8333015a164c06187ed01ee0c32138c2170582074405c844d099613240a9814d02a2139c27284c519560a7c1388705048a07f400a904c84e30a84317421783a2132c0a9814d02a2139c27284c5042e09c41ff82af0c0a1c6c4328747002a1062186c14d0996131422f84591a4637746c28f8503cb05d40f243019fa23f543ff427186023cec6378d011ace3c3c6df8f13005a05d413887c68603116422b8c76842f074405c84cb0992054c0a6815109ce131431b81f103fa1c141508bff042e3cec6808f0f1b7e3c4c138849e842f131426584c902a605340a884e7017218dc0f881d103fa1c14150845917fd07f643286b50e3107c61ff86050e3d074605c861b0c26132427384c721ce43d2079c601227902ee1bf86b5036502e622684cb02a605340a884e5098a250433582af03e22544079824904fe093427384e502a605340a890f5098a132c0f882a1098e13243d580b914ce439a05cc4cb098e132405c8a6d21cd02e626284cb17fe15c426384c901722a0487340b9843e05d451687490016000c18080b7017602e43b08777183229a45358c15024e26ac0ea81d106da0dc42af8345061a085c0fe47ab89961eac22c8dda8f570a84262845922bd127e10f8a2d0e92000c159c73f012d07c632c865312922b545538b2f163e29f455f8b5902ea09a40f2c02d0f8d03ce4a0866b055e05440a9844d12a2092414f81e50992139c26380f3035617648b8858481e711342648153029a05444a08951049219ac157829f03ca07c407981b307fa0acc15084e5098e13142c2833112a61eac24f83a912922d7422f8a7a92a7113c3378413099613148b2895308520ea44a4915a928b03d401141e5928219ac157815102a611344a88249053e139c0a6894509ca079402281f892a729b45348a8122ba299a0f2c1e50831254618381c313552516430831b06b617623d5c037098e132c227844700b61fb433780c301ea3f044d5466b8cd61eaa4a0c4cb0992054c273886510821ad438c8325075120262c684368f8f3f0c346c7070e86025a335c44d088e090632b86550bd903de07b8ef904de39e207bc26904ca3a02079c4cb098a113c8b98187067a03dc07987ab0482008a317cc2d22de02dc61144c18cd618bc34687c7101112b625684c11282250c2548944928312c42558a28898312b45128941097e289a256c4ad0982254425d89528983130425e8a30895b129c25684af12b545ce19b83d90f5545c619183a8a2cf11646364fc18b1a3f0287ac44d184f18042dc4c178c6243d25ffcc2717fe305c05b9166a2df30b46058a2d196945b632b86550bc545ae0159169809201a28b3ca2d18e54596227833100c219ba8b1c43b087a2f9a8b0c4cb098a37cc6cd8fb722ba34d28afcd211b063e0c8aec0b7145928be16a91111fb128b610f8a2b9f9e0dca3d5c7470f560c1c4d549499292193c252ca2b095612945174a2b945a12dc518464f8972193c2588a2aa2b7117c5ae515982d2145a8abc055083d43c601990f0a2ab1ac427f5153891a454602a841ca29f00fc209514d8b3a09228a5c04f0839452608080b7019a1d4c7ea90e0a28f1b2c36283250c2a40b28a2c2130b2119d6339867508a5450e007801b03f54506152823ca043408480c8416935b1c7438d863513591cb62d187588d6b0f2c420462f8cd61ad2084c62f09720424396865ca27f190433b8841204a0c941e98ccf06311b1e2a586c6878f19041e3437f825a0dfa89ec5970b7944ee33883f8a273131489bc46508a544d613b89b0a267115422c8c7ca26319dc12447d5807a1f52897c5970b7144b62a68514a14300a4850512b890e0ef228ac4650a293f1e7e38730a12f17042dd8673212d44a682381f4a24f107425084ab0199449622c8c7aa24713c4890c59b0b32120c88fc47f0c5144763a887c0a237115479a4fbf816e3efa046c08d0f81446623c90e6a22f1a6427850d18b06434288ac1b703a1444e39387baa2233f543c5510f8ace158c01184350866118426d510d88c2408a885c4610865200612a8800a213165c2f45107888a402a7efcfdf03a1386e21f8e1aa20b15c480551038ac618a2880c4cf0b4e114a488c219122143fe26784cd21cd083610681c4a1fb133c22950fb8a5e05bc02a848d09fa1f5c87cc7512165437608390dc8fef118c3fb50f7854e028287ac3490cb543ce1568fd8a18b05ac02a80b72189434e05b90d28cfb19f41eb86c69fdf0ab47f78e08a1e30294877c28f200542f60b78529217943b622990eb89aa134c87350e984ee400a873c5790afe18a2872c029009242843988fd5216d128625984a10839438e2228412a1c305ac4a350dfa172028286ec049217d3efe02a816b0e463efa006c7070019436e22185d0a1b30d6418d50d7837609fc0fb50d588ea126a70dc611009e123470d40bf817e124c23c50d382da) (ReplayFast.packedGroup 6 0x18e44ab51e7a0e604d28a9c74b0e4e454a8f2c2b10d7e1792397c52f0e5d45c61b79170a3c717cc7c651e1837a008a8c8c5fb2321169e2658134848b169c12251df86aa0cfa8eec10501991e9e2a784c50f4d04261b7914081cf039c08450618cb2195428c42bb8dfa0aea089c037022641823e2c10106161f128edc3e51c7d471e8ce8803238d20160b6880521a5476608381011af9475e08181988f1f1dc43c747f587a21b2a34bc6970fe9475633f8380a3a7163c21b519d86de46728e8c26b1c15473e8698db0a39b06f42b751cb86de049a8dac2a5236947262a28d8e8efb1b0434140c18182008a112c225043a0cfa397c48d236d086e397877d043520ee135883aa38f05b43ec51c584b63ca28e1c5f11e5947062fc8fbaa37f14cc33451b584a246d28dec54508d146ee395877b222a0b2479451b987d214d40cb475f8202434c05b875ea36f05b427e51b587c60dbc16a91710f1546ce1e78400a363116c7bd51af87ce065a83ec01320f946b612e826f1ccd3b2e22685bc9d073b2c741825d1cd93b2e13782591d9546ae14686a30b8146a62ce82790b75469e292853d1cb1469632b8436a3470a3487c51a18b721134278519f970e2e5c8698bdea33b05b40934fad8a6615247d6515983764102830c225010504a68308128a0e71354839504184924104122514983f60e942df513f889a16fa887c4490b7d40ce322831881db03b408c40578152015a30fc61f221d18c6226903281d318c407450c1855a43021a7c6e9069d04261a981089003015440047fb8be61fea5ffc029229107c61c281f081df09b4077464f81fe193a03cc55300f103f602e80fc95ab00dc5ff4a29814a2b5213dc27b145120262318808874b0e9489f43ad875a45628bbc3af22ed29f62ce8a7c89b7196426d46638c6e198a8cdc4490b79466632c8436a32f3f3c09548ff91fa239437488fe8e431c843988068a32b132c6515193855a05bc860519187d20b528c7c3cd057946360b48134a2031c943a5485390a6178a7e9c093220135be2b18cf48edf1d5c3b74729814a1f52113c4410e75022e394823e810b110c2d540598992439a02bc057010a35bc043405780b2015c7e982270115462e14b9002a3131db403680cc8f2700d43c94fdb806e3f6a8c3c545230b040c0ca44df89be114a8c1c59d0b75460602490b2a2ff1e84314517d852a16fa8bdc5a3048d12c643e84b111cd43662b88410965b010c5964dc381c607d26d2c6750d4d36862ce82448f8716dc27847a98072110c209472d8432012401585eb80d212463988fd521390d26236849681d312c407483490f8612422f2c5eb08921792345c05f1b8519b6053809a8cb703c408c4451855e1cb21f6c091012636921e3cda102ea389a070c64701c243621a8c0dd078d0b6e31683510cb50b3e228844b01260b6c15c4171859e1bcc0b8434f869e18ac1c5866d07da1ea434551798122024c80e8381064a18541d4517786aa190418c4cdb8e120d847f34ccd8122024c66d8cdf06de33328bac6350cc1442e048809322150f6e1ed86ca87070f4c1c1517387a617a2425c58303f50e9e0488093074e409216cc84b05b220628b8d001047943068608e089bcb05bc6f242618c06098218ec3570c8a07a418e463b8b0616ea159c02705650d6e31d835aa2df0f3c2025165816e03428b0c19d035a146a1adc35b0751457e1ad863b0631456e2c182930b7d456632380e310c1445e303869b0b79442e1e9901c8d5b1ab404b4d29a216338c0b68d28a21705d40b58e42878f023c048815d03520f1c0b250f98d4616f27e5c2531f950f1e06e844f06b2054c18d83c70c8e13c242dc35f034e216a87ac5450bf211a2802c2d5200a025a874c33509311f5e3a887d6a1bf0ec420350c38142444416a434b85a60d2c16a474784c620ea2b9c5730e8e196a846c1b71fd141360db823ea087385c1538fc69f8305ac1f181011f813f1e88882d28feb1fd489c4fc1832642e44a34f8585460b4a759c03d0522400a1cec3e5073939e673c809e9d030dbc11f47db801e1f6a73cc74f0fce17323f4c01b081610ca3c4c7890fd11a2609a802104850e76344839c9a471d9c395823e98330dbc0944c1582d6437c0cb4bff843a06e40f94b59852616745144b2f8b0215ec3144b1f855a03da20bc039082d162e1ac80e10235080e10185610b15085e0b7821695ab00cc8744abf835a026a540c375048d29f613f904294d701547ea87ad211a027a518d15300aa43e43da49958b5a16c44ca4a2d8f5a3f5402a9151013a122c8ac4a2983760dd41244a278af215fc512c9ab09e127560dd824286c703c41b149cf8c7e12224e5c5450882041c3f68468939313142a691168cbb13143ef4349869219724e1c07d034a045a4e0c54308d1256e01f841892a742e40cb495180420054072486d808221b40fd49418bfe11a23ffc0490e751fb6046806a8f8f0cd4192811c8f57013c84347478f621fc2335c00f218518be17484068bb30104072855f804207e21bfc38911990dc601c841886db05d44a3434d84de025a1a2c49b22161262186c08108890a7e24c894884e31614022841884c30a2c89e421780923f1c03441fd956e0c2c57b41f184ba09a40778ebe83a307444ea89c9070e273a0e8c1d113960e3c4e141d187160e544e040ef84c2)) (q (ReplayFast.packedGroup 6 0xcc454e832f14e604840be8305015622341b78a79051a221c11b8889057e165c30190f91105019e03080671115186e4a3809d148e011c91c4067806a2bbc0308067153a0cb419883050612186c265813502d2061449b893b139b1164533493b865a0cbc191833108b229cc54582ad01421d343b8918714f524de26590a49097165c89b4195851629b2033c32f065a0c8c198888b00ce050422c8a6e823b0c1c181884a80c32bbc030803481ff0dbc4b74061a1e20cbc196832306622984030844116b501868788a9d00c2294407f8a4d028a115452f40ff94920cc41968323060a04840b5817d08aa297c0ad815714aa292c08a8a5b06de040c4814061866243c41478a9d06460c141818061153603fc54984551552056c0ab8a9f022a2a944e6836f0a8a246c4928937073213b449d40ff828a11545544061865e0cc4878803f011e19bc0308047153a04744a390e12166027c0b4845501fe051456c8acd098a0ab484d8ade81ff0c141848ad701fe2d7a08ec331007e023c3378047065a0c8c182874b0e9a08043b890a108aa06545608b11027a05540be8ad7166204745aa816b06de041c481419582ae05144e68abd155e15140b58194953b0c1c1828279229929b6111915694a7115c57949cd8202041c55e493f88b22a12498c45914f5222e22c888388aa29fa440c457101711545b246c786160dbc46546ab88ae2a22312c45715b9186e22c8a6c831f1164523406788b229a201ad26f15ca03240338a53006607f458c818f156e00d45918a9d02de3fe43a4876121a62b3c0a2927083fb0c1c1848ef480cf063c55b803516462b9403384411639019e9378101005203241838309007e008c02380670e623f548598a9c831f11543128b20806b00d493840ff89a204d201ac18f15ca0cb41918303061215342048b29163a07f430d80ff02062adc01a921a8c37063c57283230662186c08c862582ae49ba30dc6ab162e056c93741fd8646063c2a6861b205a2c74594832d0812131457280c90c4a0cc4529811d020e1aac58b81fd10ee220436e86f311061b1c43f46ab860a0c0c1f3880b09da24fa0fec15b016501de03880770cdd063e93789cd15ca189430d832d06460c1493a8401162e063c0ab803b164214fc93686ab200604f41428acf12622c2a0c7d275162e0cb41918401139a2b941828303031e2c8429f88d7119e0e1c46e418f939a0cb4191927508022b941988305028a07f446b88d5031e05f444641fd939a0cb4191927508022c5c5728145159e0cc4181836f161607f446788cd031e05f444541fd871a07f41c3827d116949d60aa8ab715ca03241838309007e008c0a18047159e02dc8638a9ca4e702dc86349cd939a49c622a8b20939b49bc0ad89cca4df116453b49cd95ca27342a28b1c923b026448e526d860a0c0c936926f141a0e1c501526f860a0c0c1c5839513e549b6182830313f228141c78a14939b2c5c196832308020c1418189cd13f228141c6926d13a12736182830324de27cc1c9926d139949be181838707122714936c099015d49ae84b869f0b8121662208858a4d31104652526788823e5a932c76b0329325622f8c94a4c715a42c84f819f0214a47c4526188ae2eb292fd0990b79497622a8c4ea4b7115c65e5259817a058a92bc45508ae32ba92ac2571e51494e21c85d0a4a311142e8524fa0ca3aaa392c1b70e49493623d914ea493181c924524b8d320a2c2c186070b8117c62f88bf480b3131c02c52498d32170264ac45b1929491e22e8f7ca48b26ac2a684f10e3611fc35d8628a487181c765492992520c7c2bf8647082141362a485f508d11c9605b836f0e4a1e0c826524184ae3a0291fc641063d48f622c8c8ea47742648ff4f6d88ae3db2836d06d23e148e601c866ea46f115c22a8f60a46b116c71b523388b24892918c459245f11747bd49a99352342a916c4591d2548ae22a8faea4531154656522788aa321a912c45d1e99423e224908ea447117c64c52218b52115c90fd2151931482631186a4a3e300c48dbc30b0195348e078849c8fa30dbc3e7c1b704ae348c68541d586160752092c52f091a05b48db87cf0fa21d8439392090249097e12f91f0958f26a40914a75958e2b1419f4a6f94de29b419f4a7394ea29cc19f506da0da08fa8abc03722ad487662d825718f5486e27580e4a41f483c735825d1cfd217630c885ca43340bc1dd51f3851a47ca8f7c28d0c0e47ba8f9c60723e5485e2848498a42b117c7c54fad8a7e3eb2909c5411ef1404e80989dea42316bc27851ada35a3cea1afc35f0231414e0b59052a41f09641378ec6a41b3d1c2fa8f48a4170ce41938118a413001c8435203864e480a11ac733046a1c8a898d1312081481e0b591caa40b09e476f5203864a0afa713cf490a9214c47134e81836e3a02900c16d19a147fe35185bea3fb0a8410a82f6a2ab05d48aa51fb936626e437089a4a3f305bc7fc51f787a217a28fac779047947ce1fb82fca2af0c0c18381f29fff168c7ff45c59fb217148ab4e499c92123472c51df8606477a41ac2af1069367e2a68d9ea3e30dbc11f800b024547be1fb82f8a3db1abc42b86dd0dc623ba125c305060e092a8f5c4d708a51ace1fa86b29fb7016c21a4a6381523f6a530ca6314c20cfa1bdc04906f547a602d8fda8e3b194c32a871c92af) (ReplayFast.packedGroup 6 0x2441d3881906de36c214dc29b10260e7603a89368537062c73b8603160e2c0c1269051227a0a6c90786a3126d0a6e2cb8465012624ea0c5ca4b1d42062c701829b089a133c2688db11166314c0a4814f1aae39fc05b8a5314aa39ac1c0836f18321d9c3cf839d1d5e154474988d70a6e3a7252ac29b089a133c26888b318a6062c701814f14963a845288a49850a2922528ca512005294e73f824d04a2400c7358a51802a4102459ca4b126d03ce26684cf089a119435e860101e616ec2f1869522050a6e232818b1c06292c750829b08ba314a14dc7871cd60b040478139029e114c6d88e7f0b2e47541b78251053622ca525c18b1c0605440c58e031496314c03a8a4d88be3aaa525c2c10126023c7358c5304a6204c0a982989493116c755418b8316291e4a38ea08317119426287871cd6062c03a89cd9d56115c749418b83120b040488cf11b620a8c0b588150316203a4ccc08f229e20be4179138931b1164629494788aa3a4a34dc2970d3603ca49fc0851e361ea249dd0ff08a524de22e8ea092630264456492b841e15ac2c94929891a40fc8a846f792521bdc50986e114751bde36f86f7144124a637986f10db2285a189c041062607ea466c8cd1f3614947bb491d8da2238a488d1ed11e5233629385311edd223629c8fa11ee214f47ca488b8b3215ba08dc339064e046a414d0e701091456262851510521d72441c5f91fe2142e88e84688a07142c281845286af160c02281f6818300dc0fb8357044a2cac060480b8d3203ca39ac9b10d8f052405845eb84d2025a23ac04902d6431c001837a881f11d407a80c2866318e48164307888647a2182c307060a09cc12142d188ae0092006c1b706de00c405b800d1a150a463bc8f28845f086402485ea84530c1c181804103f101d62cb9138804b0094405802500ea00d20c7c4410052041407b407582a20a42030c8d7119e0e3c4784025806a0094555807500c2419c49f4061881e071c030822f065e0c8c11482d1015a1164197832d056e0c8c1988a7314ee0a8c0c742d180c22c4c1978323081e071c1148061065a0adc1178b2500920c14181824f0546086484e898d133626643a782970cca2ccc1c382d0881f0474581406180c224fa117c32f065a0c8c1988a60823b0cbc191811d045e0a2c118407595560094207832f065a0c145818a7d032a219c11782b716262c9403f80750546205491c440f804a00d449f80a300c2462c0a48b1302722ccc56186c715b5092e126811d00cf09340338734845f0c1c181858303f1009601f80251399063e10c889e804b11640128043008a00e401f80351512291c5348049031e027c3a58201044e29ea0c7c32d06460cc4197806f14e60a8444182a3151629dc301828d07ea08bc17b40258086011401c803f004a00d4197832d06460cc41828303031e11645448a6714e229a453c830b11161104082811b01ee249449482a1081e092c4958a7308fa0dbc53f813b14dd222e01f893091070cbc196832306620a841568a7304971674125418f807200fc0c7483b8616263a3bfc77f05a51b1e18283030d8d1cd639a8af704b22c2a39ac26504a62bd2148c459151100d622c803515090a0639a8468822b04bc0b140bb8092427203bc04505260472037c28300cf0c1c182914c806b00d4160832f06460c1c181861b007e20ec0338eb3052207cc037823080cf00d4160883b05020cbc196833100ce0adc0a1817d02aa01dc5708af515322b2c151816b0132222203bc83b0176050c3128067052e00d41608281022a115c197832d06460cc458a8a7516822ab403b8adc84cf1de48e241159076019c14b8a52817720ec033829714a600d4160883b00ce0a5c133845506460cbc11480bb006a0cc4191883b02aa04541608219016221c40ad81011581099e22b8b0880cf099c01a82c110760cbc191815b11060554033822908aa0cc4191811515da2b0452f81011221019e41d81550286056c01a82c10502186c0238625111606dc446845515ae2b0459d8067155122360db8ae9152a2b24558905d016e00c4880488b95c62ad4566927315350a06140888a84cf20ec01a815b1106099c127845516ca0184588488b865e0cb41838305048609242d182bc910720ec0ad845515f9220621e90a0907700d4160832d0646100422b8455166620ec2d3888104c6094457a80618b3a0182440caef064600d4160832d080211545998b6106460f8c198815702322d6c5618103123a21da41dc32d06460cc45798b65155a0f8c0a2815715ba05f45628b5d023205ac08189049067233446a838f11c51aae05889b08cdf444441d4061860e0c1403045a7807e0a5408e4061850a092201ac03515de01842d34625811e20ca30dc08f007e19ba2d3c5a708ae2ab22d3c4590c350c2618283090b4d186e30d888083ab00c40ea461b8d56186c0a286248c37186c4404833806607f230dc32d066204840be816b065e0c8c18286ab08ae055c53a82ab14ca0294514888d162a0dbc0ad8b34855743945ff8439249901de0db806780623efa030caef006a0cbc196832306620c141818a9d00c2019c090817d08b2299c539816b1116220c03b828d0d460eec1ef83f7151e152460a819705421dac1558fd50c3501de090830514f20dbc419888d00ee17440ae488b88b2299c0b5832d0646)))) (q (q (ReplayFast.packedGroup 6 0x2ef227dc8f311ce13ec44a427384e62752567cfdb0862118c2054acd8ca6195438a4acb81c2418a562cac51593117422a8c98958b3dec104c459195908161048204958700a423e91dc810f05ac180926480a7014c0434ac18b42114a55ed1212422256a55bc48b0b123f6a55ac4571e892ac63308d030c6a16e2557c16f21ed2ab623585e48d4b0abc8bd43a58cee0e943524205840a008a3acc1990eda1e4426e46798cf21b122d2c2070579091602281bb0eb209cc12285a504e3161413886290c8e07ea555cd291b4637946694aa99c9238ca552c59d048d075e0158064839f075c00281ce953f1a048204a9d80022a6e78f821917dd2a668ce87670e563a0254ac48712b526b630a901e8acf159c0e2496194060e1c50a49558c4e188426b483f9e8a20fc6d4456d838a189c310856d23d525364b0894d0946255217dc9ad05f52a4e0b78a8f82d637c2545c3c719bd127626d8023085a03ec24e49ff9e9215ae6fb836f1de5083e107856b03890a46151909d049e0a42117c02b045d27de87f90ce93e31204243909682f305e40bd82249337424c7e7836c92f744844ad48cda22611a2427c16f0ac9213681184db109307ac53a48478dc228f2422c9ff13ee13ec4bd43c187320e444f843bf87820efc4cd453989e614e446642cd90920b3442282c5108d0b3616682c3109d21264268843059221224fac389072e0e4c4fa4a898dee1fee44890150ff62872043c05b088600e47ee8087204635bc7ed40cd80720332390c04f087a1c82542ca79013529fe1428a7b936229e60a880b094ef00ac10c8fea94eb00e4221805b011129ce5e98a55843200020f8c16d14a903be0f880ee91231abc44847e38dba1f8a08ec045023929c62fe91e294df17f48e04a6d8bfa470a534c09123291d7e014875e8c9f06248df453f8a7e469a1a7c3bf069d129632784a494cf093c8464a538af6294a05fc4cd017d1e9e0bd87a681eb03d486a471d8e3a406a3bac67908a508be82e8775045d1eae21f87aa94cb023c01c8289019929860ba852b1251297e12791ba94b7015435e84650bd2178c150858920f52956869853302024322077c0ef1d92094c77c4a53837a29362c6888a94970a5439a422f845e08641278439220a4452524c21922d5291e0158fdf22d1161e3138586948b0a542dd4a438bc6214c42f4a1f87d23d224e6c4490b71263631386170911251e68186b91b7524fe82a91509277006c00a8086926f1fec80a88b38ff622ca448c937202a1fec44849378db21b843698a1e91671bb452247fb8de61b743fd48918db21b4450d47fb8dd2290a3f1c6d10db628523cfcfc7013d159629791848003000474943a782de0dea14dc43f009e1eac803873a819b0214221805b0c3e24fa000c0cd00023a9c2b28db11d3a0e9c6ab878505350e9e1d3879f1d120154678479f874e436c5da804919e10e9e0008ea70aca36c46788175013a1d243b08459074e314a14dc4590536380a3c2c16d230e200c8694565828a26321e4c43b14610e9e0008ea702a2055c0a28e03239e355a000c00113990e7601c85ab0826190c169c5650b0d08f62cd844900b61ea4414846d0861065e2fc91b4819b1154750403b89a242aa000ca47032e00ec066824d000200140478285051e01d47358e771d5a3fa4395874f1fe233c201dc197019a0b4c701803b011e056c0ab80751d2639fc6ab81451d5a08f40148db1176a02946788e771d3a0a9c1a5c54518290b4e0a68d57005a0a6e0a88c52832f251c750922d18a605440478e931c0601d4756815b1cfe065c1268285051e39ac73b82a507c617e416a878d0f161e047ea823b00124274678419782b639fc04780751d5a055c6ab81451b6202dc11e829b1392453c7578439209a1ef42a48771032d0a6e23d8e9d0a8a040c8c491d6847b2c1c58183e707c63abc73b89c90d32181c241847f24bd065e0cb816b19e1086e0b5818b8fb21db43b587611faa414a075d12108a500ee01d80cda45a314a029c46100b610cc6b7808680a3199416a403b807603ac02881431b6101466788ead02aa355c028816b029e380a028c39d1f9e3f0a01dc0eb1d5a39fc0288149007604f470190031b6233c40b5839d05361d247358761240d014673f818b19e23a8401f900300a22924735405180a200fc801824d0f0201b46ab8ea101d63ab4156823b047a0014005836f1b6204e470190b11d3901466ab8ea101d63ab43a480511cd60ab404f80090002001c0248bb50066400c74e824d08fa08ec3c187850eae1c1c0668c19020636c409c8e0280a303ac7568749073a1f8c3c68b01160a0e9c04f8053009201445da80331452400c73b824d050a3aac2f987fb06960b4c1e4821a874f03ac75682a7226a39da1cec0a1013a0a9c15680491cee39ac5148bb4831705146ab8e7f02a2380c0758ead1b6202dc0c5816919e20e74735829b13610e76156836f232e028214dc24d04ee0a1473b8eab054e0f8c2f990c28317355c67881511c0605ac0c58439229e13ac74e8e930a8a22520c5c16b21ca22445da84431d263a2474e8ff92172461a075ce9301d6314c0c58e7708ae493a075ca4d08ca165c0758db101223fb2075c18b1cee165c301829b0b7a09e4735828d1cfe1194090836f073a206488580ea85370a6c0c58e77051a39fc13c8e6b073a) (q (ReplayFast.packedGroup 6 0x63a52fc4c52259073e0e7864c932f115c702486b84aa47420e7ce1d08b230fc717843d156629dc39887ad22961ce4015900700c6023c0e785ef0bfe3fb42cb807515ce15c452f8a7f1c25073e803815b011e38bc21e8ab314ee1cc43d6914b04021eec39c86650432018c23481cf0b2e01d44cb8aa90c02202c3f2824d088a21aa554c08f00ea2aa24cbc6cf1c4e098c1f282d6839f2acc7178a7704021eec21e8469200e056c39c86650e661e043bb8219038e018c6198b1514ce30dc8838571045a38a472f8e1304c61a6414282d7039e0e544cb4c378a86338a619c15b038e38ac13182d707ca398c34c91070ae2073c11683951262265a573c7e515512ace8038ab3186e2b9c2d38df89567401c717804f00c62acc05984591866160c63c8c13022e30ec113810505361cc44068c3d1faa01d46218ff317f92ace8038e2f00c641bc55980c5011e013c8168e0100ea381c80d87311faa3fcc66c502d95660a6c6ff501f8b061702559d01f0b4e055c559501f82ae350a80dcdff044e350a80ac27d0d5539862fe85f91cc130de22c8c36a00f11547264fed9cba17e470e4feb8c32135a7efc31f04c620ea718c4571c611dfe1528219049e1dfa7e7c1f703ea06f432386289e3b3c742d54fc7875a256a7cdc64710c1217e04884d50fed20de321883681a71b5c36e88fa819f034c00180ce8eeb217c3ba83f894ef10f453b4f9594aa3c927bbc093057120c619488309edf391c0808d8e9d4b1154752462f86560cdc20143b3876618ba794c2f302e52be60128af89e37115c7834ef98ce218d482d4ef59b7e0dbc75b4ed784d6396a200c32b066e1002764ce8318ae095c6344eaf9d5e3c445388f8a9d5f29bc536ca6d1e550d6e1ad81f89d5b194c32a87169d573aac15382a519f13aae68082ad1d6d2516194894496530ae41e98a7c82130944084465f86a6197a096c19d02592bd614691168b4f169c57a4b07811e171a136c26b04d92b3e02d8ace87830e5c1e048b38dc222ca2c7c29316510e861d08b068607118c2c742bb87a20aea060c3030181031e24780c68e4b095c3924a65851e2992459c5ef116514562a685148f8b00ac3e243cb82ea369a1cfc3cb06aa0e7c2014ea7879a47da328c3270ca106360c6835d05c217b231bc6370b713a861298ed684bf1d843c0825e8b8b3f543d685c49d3b009c07b4e9388b23242744c657066e0cec32a82b70bd93a0634885bc9cff002c0e64ac18f5a12a48a841ed899e2b020efc1df03da008a73bc64f1ede14a47b842a986520aa2735c0910996426a56ac619241127ae1f391d6813b01540b7809d21721f624f4c32706362b523d2c2130f4a178a4efc9e913d6278c36c89de9c933d241348f2e93d71b7c37889ea93d327944f486db13b9164e199859310a5105642584148b2b102c82f81f88ad3164c2ca85690d8611942f44e33850a400a701c3b722dd26ee277900c831b0d74177818c8c9b115c72d464b8c9a192c4dd43a58cee0e940a090389bef03e490b4df1864e417a172c35d05ca100a6f2c35d05ca10026d8c6630b811c0e1d8870286630d84198470385e61c0c0b9465f897e197a1d5c3550756100a56fcffb15be42d26d4c3b72365084e2f182130bd1183e7e9917e8aef24ac01145758aea183c2bb4da3852617026abc29324750c4e34986a120c6160c24084f7062534a65198a350dd22842223c8f111de1ba446e41fd8f5211fc241808500b6110c01c8447089e132421781fd0c3e18a2685cd030d721062678c59d050643e2217c6590cae10ba591c27f1645016602c913e99bf28ec51e86e9142d334e301913c905726ac415418586520c940c2484ba1fe212a629c4c50a9a14542784bb586aa0d740fc431385260c4a5b2c64106352c5610c802b16292d86199832504612d7e22b91b096bb0f9413182d4958702dc5614b5b811e03325aac47b21b12d0613c908f0fbd014e01c8052967744c42de4b3582ea465c1b64b3394560db24d3c11f12b5081e10389a704612cc63a48b2b8ec2049a594cb591647167453e81bb0b0601148a449a7864a0af2435c9d710d6269a2c7c05f0b1e10ca590c2a1163b0a146d04b198c7e2c5e23784888eff1dfc5334aed8bf22bb258ac04922d20d0c7f8482d81720462272c4eb09ca13bc4164b138b2e180c8d14b118086106405f89f69617408c21b47a388ca18043d146f98df244ea584c36120592c1e34081330d692c161e8885e96070ee481c4945867208c2096c12d02fd03ee07d8944960311b41a24afd8cf241242de4af784a2450257ac58320c64484277917c95e702dc8654a23851e416249bc891126e288a3bcd08b0ef23fd2577c57103a92bb602a82a70f3d2ba63748f4885a30b445a54ae5804a2d2a46ccfd922224642469c8d3070e2362133c2a304ce41724fbc57f13ed16b6287885e881323bc47886d111e50b4e2d682d285c30f34170840895c70f441fc4ae19d2e327412c8ee2843b00dc10e458b8102162a56fcfd50ea52b5e22b8f20843b087456b4add8b2e16fa56dc675207123a67a28c7704a2319a334c4551f5109b6136825518b113ee334864f0a56390227bc1bd0c5113d627d84f7113613d4449488d9e923d0c2988f3a89ef13dc27c88e884230f3410891de8a7314e44464ad980be118c8e94ad7837207da4eacb9706de) (ReplayFast.packedGroup 6 0x37ca308c457011e01d469a42678b2e1f92046c4570119065e3c28f42811b1714045819700aa099c7dd80010c220234514815b1e8a30dc777408d811a055c5f48b8d0206056c0a28f45173e3fec05b874900da47c2308c0011e5617e41538ff30e9e19943a3815b1e89023621e802b011a055c6c790e5028a37a21cdc24d1fdd099e2e2819701160e6c4a1826721e2055c0a28001088a2f9c5c58b9d229e00c4081847b15bd099e02a815b000226fc2a2843b11063bdc61b8ebd0b3a0a140a282671b8a184423449bf9e2e26fc79e4a1f8a8a220a4dfc5f9054e3fcc88887469287022c0ab8001005602340a287959b1a0aac6f3408d887a428c04689be8737022c4a1839b21e22fda1cdc00102b63e947968f470a8a0f2413183e31f7213140ab8d9d02060c2c8eb876d0ed601b43ca8fd523e20e6c7fd8ff9016a0dac8c68df49287022c21e800100563e94083837b02d61a260a28df48c2344747fd41979a6a022c0cb859d050a055c00086110d3216f42f786070d1234ac21d84690f821dcc0ad8d0f19963424355c3e323ad1a262a28d2a8c230a140ab859d0116184401f902902b60c7c5bb90f11a1e332c20389290c1634dc69c830b0bea27ea308c2850b3a022c031843d005634ac2a2861104021eec23485ef186616f20cbc08b00021a244a1808b0d5643c40ad81968d571aac51586990d56181c2de8ecb211e022c01a802b1a56386c699854d13921c3c8904943851e250a494c9291e5e0f9c77b49439a5610ec6848d370bf246f44a187b88d131a2450f8a2ba1e22dda50fc15b0116065e0a28d371a12335c67e81971a1d250e3c08cfd1a12299c69b468980c6055c08b843d011611146658d391a56040c01f84130a9213ac4a1427584ea0dd434442478cfa091a2e2c5c5143d0c5e1aa83168523015414841d58016075250fc45508ae3eba4dfc43d143d19be7f982a70cdd0ef64ad8a95077920e61f181988b8b115441c85c521e232b22e2c839195a022c01a808f051e1714828800116c63e5c5f7802b1c36212c7d445c5811600047d88f9717de458c0158545137e18442e28d2c943f151430885c58b8a11a2466c4650cea23324dfcbef009e34b43db87bb1faa08047fd90a11bda04f46c945c58b8a1cc241cc4551072022c7cb854508763c7c6968a311f5242b47118ded1f663fec2ff850a9073022c22a8838932f0c2c23e8103019d20e67cb843b1f623c7c41c90f492db167414285ba92530f8c50f48cd88ca45b4435cff708a520e63db8fd51fe634b23ccc2790b790f1e30183c68c9b00e4111828b20c6160c23f91210b7e1a447e743c7851a1a4c89e408b88b2022a189c293062616fa10fc5110ee9022e0458c3e839f14fc729412d84ae3822045c12d200e073c01f90ef1c6200fc0a289b121de44d40ad87d502ae115c6d3824d19d238546a78e05107e015404541cf9c5e04b44d881cf050a401c047821f0b4644e40a28da708ae33a472389291cad073e717821f200e073c67384571c3a05146d3815b078e3d147078e14843f115c09689b11c5e087c1428e5a843f401c0a28da702b6384c673821f1c3e383c7a2421fa00e056c10f8e1c839f401c09681451b4e056c4d8824d039e2e94326926117462db40478a7f00ea2e840958ba88c9b073c80381451b4e056c0ab8b7f14fe498215aca2b20e104ae151812a825b073c09680a5175504b60968e1c84cf17bc2fa85bd0d323cba096d00702b638bc80380b1011e193467383c704ce17f443585a30f3209f441c9139056a05140968ab520f2369c76b87870bb625d40ba896c90d702c41e38ab508ae385470781451b4d099e05890070c9a339c1e38055011e099c2d1913910d617f4466896d88ae395a466c43b0a562334843486b88ae391a133c997028a369c1338e0f1cf1099e70582671e890f1e0198597078e0a547fe43c78b2e023c03a886b050a202c0ab81452052101c2ad8da7063e0f1c4df826312da24a46a58e5906160f942a189f892db05fc6a38aab061625b24dfcdff1c0224a621d8a60878f38947a18e27078e10ec494486b9c26391472a905d0876454a326d00719ce21ac3268055204e055c0a28da7000239747f987490e9601b43938d4d1c8a00c405b843b224e220a435cce7200e0ae410f8e6110d639e41518609013226fa10fce13043e2bc42d3421fa0ba1d243c082a3043e4954000421f9c56299c6fd412b86de05d410f87490ec21e04703812a9d7300c475c4e7988ae3852435c86b1cb5398e14a83569cbf1ee43db87811faa3fa40048ff08bfb17f472d4e238b2e180452d4e0f854609441b791f520b9381e0058238953f2a7c12441279f8a049a045c0b7036e00c40454ac7958e08fa6fcc6810701338e18588d0975f01b43bb8efa96ff073c5d18baf17422dfc5d289a982120dbc4d44cd98eae033a34ec7630245073e22b81ce85a71a7462941cf839e116461f41cfa00e396c03181cf051e0b4c6698c3389de11148a742d39c5e073c619828f007e056c0ab81c700c6441c2bf831f19ce05146d3857921de00ac027803505a639745788e291a9a26ac18580b70e4a384c2ce8b411c4616f472f82a105be13b42fa8e7913f61b8c50042d3838e00ac02782e305a638a46a680b70e4a388c7094c3784ae3fba619c64d00022b9e031906e95670ab47074aa9855a))) (q (q (ReplayFast.packedGroup 6 0x32c2530c455180d296e00084570836116404684a1014e2da465e8c0b007202a491480a708b2329421d8055083602342508a610a9e13140a9814d18fe308c1858baf18ca30dc65f86030b2e296c03a8cc10a8620825d7c2790b3a2d048148cc1063e150c4674a61814e329421d8a611969128605384a116c7116463a44a188b2107c000841b011a2d8c0538ba51752302c21d80a700aa3fcc44187490e9601b4393814d02a645442508c2318fe12ac067c30b019d2ea60538cbe974b029c6524ba38c8e12225b1c45916c62e860538c0a97131a542dc4b6388b200045b180a70836023463a8ca508ae32f45ba8cb508ca19741488c6496eb10ec0538a6194c204ec6164b6d88ca01547ea87ad013e3fe415081690bce371c43447a38b2e1e8a5b1c459083d20e622a8c70883f48a4053cb63083e20e43ea8145014a458c05348399072107a5b1cb630876107c04a841b02a2023459084571f452d8e20f8145014d142e85985330a1501463a782a300a12cee151818e883f107c21d827495db011c392441f812a106c20f8139014d27ae22a8fb0938311545f740a788ae029a41cc0950836054404640a79382029c5768df3083620e24e0c45713d6062404a841b011a029c3ea80a51072270469a90e517e920e63ea80a520dd029e4f58189083602540468839014e2c8479549eb814e106c0a8808a9073115c41c49c193d6366a41cc9c10582029c41c8aed164237ca41cc9c10836022c16080a715da2c840ad8f4513d6366c7d181030a8a20e43b58fd51ff634d2590c15b007e418c2c182950b4e13ac2778fe50ca6195420085c10b2e1c643054aed88362d8c4e0c151014d1d9e2ff89c0814f025420d80a7083d1c860588eb2814f115c05380a308aa1c845768ab50ece37bc04d8dae95db43c43ea8ea2956b3c8404d8e748ecf028c4d88ab50ece053c576809b1e8a383c6974aed9cfa383c6774ab5850a09f475147679cd2026c775472188aa37b43908031014e053c22a876721e228a47a28eeb156a34ba3b3c721014e053c051803f08aa1d9c7908ef71c663aec6828adf80622ad602a87248ecf029c22a87671dd211541488d2c8ecf028c4d882851f5d1c8605380a3029e018c01f845513d635046ca8b6d1ae238cc6b487671ac1029e22b803f08aa27ac39080a7029e43bc3ea91351e8a37bc5f88d951dd63a8c4dfc04f16411c8622a89eb0e4235046e08def1736053c4df8db719aa0a8c0c78de2937f37246e08d41007e2c8c2ce82851b5e40a41168a9d1fbd263e18f898e8e4311543908b3b137e3ebc22a8d2d029e02dc20d8ab515be2bb48378e7495db00a402a905d05461d243a5818f0e4608040da8069042a398c74d4adf8052015411787251ded2ad65e58e0f17a126fe4f58d69029e35c43b3ce0f19911c8622a89bf0e422fc4790814f1a5e02dc01f84551e8a1d9c15a8ea31f5606ec13e8a771f6a0a9c0c78f9894ef11943c385a3153d1c8605b803f08aa053c59187211a0a33bc5ba87671a191c8654e80b7000200c45f791690e422ad439849bf807e11544f5808f1ad22e246ca814f164616741428d711aaa40a410c8a7704c63324576873106022b7c6cb8d910ae226fa59dcebb1dd6053c01f89eb1ac22f0405b8ec50ece39a459d88668ecf086453b82630ecd2e760188263061639fc131830b1df51916322895a8ecf0c2c5d78732859306dc01880b706de306418587670ef61cac0e682c9047113de2cb81ed08ca16fc22983b90d42133427b81fa96ff028c04d42b580aa0ad25b6cd9521e22e22598c36f16612d8e04a808c9677106c22249eb82ae27aa590c0290e492bc6142859d1fc62cea56fca770432098c3988a47156b3f540da8b211fb12a567d5852b1f3128ae04d82950b06219c8318b2d00fe370a4dfc9bf0b7d27ae04a841b0292107a363c6c71c6526fe71186a703db11940f6494388aa2dd2440c4551a091ef622a8cee827f195405e91e7027e433220fc455011a107c656845708aa3ebc2cb809b052a160c4339063215218ec2df80b10c0201fc0fa80e30e23047c58145c588aa34b220fc457011a48a422a808b1a5a3ebc7d8805510ce10e422290f11e3e287c7cb439b87c61e5a13ac4551f2d023604585c5011a09d4440845707350f2619e833702fa1c421cdc43b0a8a00d465e8a870b2e302c02a83c9196a13142328075215a0074616816b1ff61d2c3a68fd50e4e1dc43db841d083e461c234848b0b12308c2f785e3090a31e4360911884eb115c04685c501161ef44408cbd079210ec2a28055006a32fc4418001150e32d463a84c504ea33044e486990c0e2d0489085bd0736319213ac3c9196a13142a280550876220c63a904d0f6e1f047ea87731ff63fe47ec90f3185a05a41508c65028209d461189eb18fd22060468ca48f7b023460546118a9214cc65d408d8b8a023422b86110116250c000888107923edc04583c9087615140ad8f43137e2fcc8788f2504c6055c6cc803102061aac185876d0ed61dc403687771faa1ef48f88fd908d2002c16481cc937f00ac083837b028a2a4a440cfa300aa022c0ad8f9d1e7a14cc8fc874b040222045f390f1013a3c5a440c063110211142e88d8c928734ac21d8611011634cc092814519ad184622b8611011e44e42d18075011600040ab8eef1b3605140db80311f7e) (ReplayFast.packedGroup 6 0x1f4c6c88ba10e5e0a443da455f809e08e4608815b1e76165c047913902a205fc7488dd91c72098c6a0816b0abe1d2476e876123951cbe7068db50e5e3b626c8c15b1e760544142855f1016236e1318dfd23723a623dacdad0256399a3a8cbf1080e223c4b88285015d157e14280331c66202c0b98bf112e10f2e0b783ca8473013c0938d8f1b2208e42af8d210122165c2658453009e160c43388db087236643a88fcb1db91d4602a804f210e1ed43a8905d1dbd36667e58ed88abf013c69082391b1e049c02785971b3209a42af8f3a9b33049c6c78d910472013c59190a71f96079246dc59704fe333c2ed85ba83cb3b746da81e51abd08e60278d21024e363c11c8d9111b6099400048db8276053446d476780aa1d9a46dc04f1f06013c46d873d1b0600b404b48db80aa013c7ea90711bb512a66d690711d2108e60278e3b1b32049c6c78239012a02bc027841b0b2e368483185830692099c57386b90ab62fc420388e111b623747e5902709523b626d0c04f0836347468f90630b061234297834904ce156c4734d99824e08e404a80af009e106c5e0c5972272418c2c1851515ce2fc45e04239809e38ec0008d911b1e013c01782651a42015411c804f1f0536560278d211fae35026c8cd8f024e013c232865d1a423f2c76f4d71812644e260cc43f1ee52d1620388a496872d145a18628892336ec33a912a845f14bc73b40658432427424880650e95031e1178b9680cb031c032476381a21d8c60c4b2d809e300a093c04f024e3dea3b3d15320e108e67eb90b2824f11746b882d10ece0154027841b1b2208e43018d95165a32646ed8f8302aa0a3c0ba8f3b024e0dac1b786a51dbd365e6258dfd1b5a0554147816b1e76049c1b5836f0d4a399a596cb2d0af2010c2cb846522da1e94360912b21c53656027813d19313646027823921e2326211cc2391b1f013c7884d7188ba08e4168876700aa013c7888b4d1b06326404790f1051e419c5f090511c76040442590bd1f05352e0068eb69a83015402790b31ff637624a9c597205216ec2df86011b4908e60278f7b0ece01542cb804f1ee611746088d4b1e7635c400082391dbe0a146a08ddb1d72360c0a48e3b07c63fec0b5853b12a535c679d841b10ce026c51584451a82028c0b04d41a15a04e47c18d411c7508e602780551a9608e479d4d61829e02c48c5452984ca094c733423984c6427415181b70e921d343c0877104720dbc6ed90ad02723e0c71d816f0a521f626a5c155029e050c6c18e3b24e6376a028c0512139351e54f84529a8314a404e447789ae15b423b80229a0b107c66ad00d20c52e764aa845287df02441f746fb8df644ea1bbc06d0eee2e72060c0930072160c591827f037629f41bb80c090a7179c42982b69977273c2dc4cb38cea3fac3534c73a0960adc28c833510a131c63d285b8986702448764c218ec63f0a608c04f193129ce5398ef697e32fc479d4aad955a2f825f8c92923b638625d4c04124b2039258ccb1912b524c604c8ba912612f464ad85b90c7e36925d4c8a1071e228a58ccb190b712e8612882631ccd2ab652a8f10943f295463a4767809e3482258cced0162098c0a78f3a8877340467c82511e75107e2cb82930c750c4e2c18bd0809f116402740a7a0c6121c24090990b060c4a027c457083e013c053841b0ecd107e22b84b1014e107c027843b031200d465e8a870c9912c60538aad1742015421d84b1194a287c63a44b189622ea25e8c6a31b4512c622b84b1014e32f2540c6cf0ab512c620f84d90876062402780a70b2e160c827826715ce02bc4948407103601d454085ef0b7212c429988dd179713a483144b198e617fc2584a81883e10ec0c48ba1014e013c2c1904f015e165c57382671252101c40d807500aa16a465a8a810a152f06203881a974b165c2af4b758b06099a573c29323fd157e351915a818303040fd443b88ae029c027855f087642a465e4869982205d461042678c02099a3b3d06f197910ee22b843a894332ac0228419239a447a21dc0a7004a2e9465e8ba1083e029c63a804f10ce10ec2af841b0116029c5438b75094221a466087b70ecd128630084a090d3157c20d808b009e029c7ea87ad1fb23fe482e9151054205a42458ccf10d2318a556c43b19492a0621c88671979157e2af80a724b5296e23f9062945b1934837455f8836022c027841f15ce16a4012804f014e2da4543864d014e302c543804f0b0616a40128c751956418c23f91211aae420c63f827f027631947078c2c8027004c2af451f90ca147a512c59b21f916662cc91cc896332ec03a8cb2861b0c344d784b111dd24fe2ce82831501128634c82670aa615fc2bc840d144911263ae8a5f02d2122c49f8ff8848f165c30182af04f246a46d08cd3101618f449581c3048d0ff634c85531d962b3489185bc85370ff41d4424781260abc35288cd155902362cb880b23463d22027c0a708b248a414d800114b6013c21e841b08b2023425080a7098a153c6528247197e11946058a2d0e621cec22442478056029c1238449829a308a123c5c30a9e1314027843d014e089c22b81050e6232f43d6914b0916302c0c7837b163e28b4150816918ca112428c82791682091a14dc459014e32d422c80a72452116452d8063014e106c6528445053617446114baf88aa)) (q (ReplayFast.packedGroup 6 0xd2c09480030192373c7688f5b02d60a8c050874d0ee211648c38c8b02aa35da064c08b00063bfc0648dbd0c2601d4781878502b23592257c34b02861afa1a5c0031ea2000c68b8003025212bc086808b1e0a3cdc6e78ed11eb60f8c151834a8e5f1cbc7378e7b04a23992397c72f1d86093c77b472f84ae098c75a44af8d7e0514001868c8253000c87881291626096619e84ae825304a4878810d000609643978e851a22320c79d8dcb1d9a38b401780970e7a3f44903412982522c4c87880030e5e12ba35fc003087d04a6878800302521afc64181412449096612c8c491cf60974732474388b2312235fc00302820cf2094c00321e2043435f82590b2e1cbc6888c831ae63d2c7168129012e1d0c7918771109e3d3a397c0030e4b43c421f425984b2487235fcc4908b23a122afc5490a8a3d72086c10d02a243c435f86250abd1c1e23b84d708e62b6235fc10d014600cc719814f0292054409c80030d7e3a1479d8dcb1e9a35cc7668f4b061602dc018847d0ec51afe001810d02a21a3622a8f5e8cdb115468a461388aa3c021f8c60304f21a9423588348323180c157827905f104361f886130886016c23187a90d9207f4403842f1cd611fc84d87df021a054c0c882d1105106463488597053244f42e98683032240743fc90e8821b0b4408646138006176e7a8843f88b2322a12cc25904de3b0a1f8c3f1087e110c02d87a9010a201c181857f08da12242af810f064608ac53a4589860615968118a7504560ca424c455f810a1ea4221805b100e15e4231842f106e11b4181811f021e1e4c53a822b0652126487f86c122c110fe001843f095f4894641443f80060cf2210c24f1f0910762218fdd1aba0c0c7f043f180060b441f8841d1906000c1689225083b110c231842f02190fc616886030006165c1f8916d021a0cf20f2c59722da114c42581e487e3118c19ec45508b2321a17dc2b10d7e0fc417d42b586de264211cc14f0b2e0a147f1809d163a176c09c8d4681e7165c23280f308a507962668cbb0831066618f86470afe0dc20c0c0011b8a003475e41279ad2049c0188ab482db39c46b38d4b1b7d049e6e08ab50e4a3aea04ec13915e1000e2cb804f013a180c1688003011e43c4147905119a618f40c084510cda15ec093815b119a055c40581451e7605b45b88d1f19c2331c6938cd102020f9c4024181813a000c16890f1011e180c027841b0b2e049c12381512346055c89c81451e7605b46768b7119f2331c4df8cd082db013c02a816d03021d243a587610402467c0cc8c19214106666c08d3f233a357a0c0cda7174e383471c8d4506de02dc59a4003813a42a404e85970c06000c8d1812682db3fe41e5804f1a8238e2001c12700063042063c535235d000e00180910b2e44e4027809d05a2106c0b68247235a348402780c700aa013c7ea8e3b21663e0a0b6c13b0005031e39e8097028204a2001c04f000630ac063845d1bad031e0278f3b000630ac6d6826f005e02743018597018e369c04b873d0e861dc466887ad1faa013c02a8d411ff23f6423284c502d20a84535875d0bce37842c483e70842122c28b8521033212bc6ea40c7809e3cec0018c2b1b5a09bc017809d0c06165c0638cd116da41aa001c127000605b46088597098a11943ef809d0c0645b40278f3b05a2106c8d6814d0ba231e424284390af215fc3d286c10c52348483f805514d6122c39e841d012e1ebc01787611cce481c6fe416d8b2e000c26284650fbe013c79d809d0c0606040b6815c8303312c60e8c5d15be300a0b6c04f235a04a404b873d16da3482094c02f005a354a001c04f1e760274168841b018e091c0018c9718ba30e48ce87070e9a3fec6014003883602741688247009e3cec8d6800319c233b468f8cf9005e1a348ce4003809e000c7488e39005e3652063c04f013a106c16882471bb605340278f3b018e300c6768cc719f246b401780b706de04a404b40c7809e3cec02a80c700aa013c79d91ad000607947488d81005e1c92001c2b50602000c83540c7989630740068c5c813b013c2cb80c70472023c14a8127028a056c0a8913910163cec0b68dbf1bb2369c6f08535013a33420b6c0c70472049c0a8829502b6202c203804f17e2055c2cb808f227205142d38f3b0cb20cf419583370c26187432a8aeb1692060418d884102da21144b8838d130108e611c8c10818f049c11c804f018e10fc0a28c02887f031c0278d01018e08e40278597165a023c0a8913902b63cec21f8ce119a2347c67c91c70a5e347221fc15b1e76165c047913902a20a146708ced19a205fc68f880b02da098c3a840c78472013c2cb8055018e31bc04791391e1e054470c815702de42cc6b3874d0ee2159478540c78472031c856804f087e051464b443f887e304402781431e7638ec7b9852f013910fe09c8c10818f08e402785970abe1cbc04791390ece02c40ab80c717be3dc46ec8e391b0210fc87240c7809e056c79d8597011e44e40bf83cb018e3fe4142874d1016221c3b888da8ecf165c11c855f02a21cba063c04f018e2e843da40c780aa013c06390710e961c9c3b3824f0255031e02780c71b691d9e76c87ab17791cbe0278c4b16ce324c615843f0ece1cb464b8d7118b9157e11c804f0b2e30440478151227205fc0ad8f3b0abe0f2c7fc874d0ee2) (ReplayFast.packedGroup 6 0x1b1c107860100ce251c29c8555011e118c84d83d7196617bc03d80f7045a00fc2d480250b2e3a24219801901ca37e411682d90751039601f8955011e19ec3ba84d722560ef419286190b660c644d880e5034a02c2219c463196613fc33d868108ee11a421c83030866201c2b6849c88ef1edc7ea83a914aa193c7ca43a9934626e44db89b50da227fa107c0f700ce023c84d83d708c6165c1d4820f050a3b2c54f86750036135c23984370bc217a4150847714aa179223bc08f2136165c1428a9f08c6006c765867509ae11cc4038439163215c423b45e79dee0c2c6624477811e426c2cb8285153e06d422a8d2d08ee291a2f2cd091b8a35ac8ae8f248bc317844328aa4841f01ec03380f707ae00fc1d48597011e426c2318b190afe08b4107805f10a610ac2b7cb17229d0ea6231859722da01ec07b8067045a00fc047909b07ae25542d48025092215fc363846322da00fc4aa808f041e017c429842b229e44ac33d86750d0217a415b8325079a0ea438b85550a722a24797821913fe268a107c46309fe19ec33a85e3042617a410782b7093a0c941e688070752103438b855515123cbc10c84b51f4d13fe231870689f716ec81e8eca87af01ec07b83d7045a1804033808f2136134c268813d04ea12a64d88139016109d62d9895b0a7215542448647013209d223bcf3f04c63c7a1ebc0670b52009407b83b188c6165c8b6808f213630cc5e8896d03821bf216cc455153909d646788a7039623aa0e0c4630b1a15bc0e0885281ef019c03d80f708c6165c301916d051e09d4047909b0b52009423185970c0645b41478ecb0cea16ec31e86a701e6135c2398ad908de00fc0869067229e11dc023842b0bce178c15086af1286027c3a687d308aa2e6c5f684fb02ea13fa13ac2d90b7503de033808f213616a401284630b2e180c8b6828f1d9619d42dd863d0d4e03cc1d884d708e62b64237802b007e0434833914f08ee10e421585570bce178c1508ef90b8a03dc25282748763165c8b682d98b520094619406780f6000c16c83b11d0a312c5d88463004e1d8c73583d71ce233b402485e50d4612a47388afb012e14a403387de89531cf47ea84a90cba427473345e580f60b641d88bb119da01241eb80ad189639c40018e850ec639ac01384631e7617ac134873d1faa12a403a865d0df10f5e1d882d900063a143b18e6b1b5a312c03d8bb1004e118c2d48af90c062c4c1eb8ced1e76399c8d68049012e1cf47ea91710bca12a22c4c20108721cea1d8c2d900063d4416c8c990ec60b6403d858916261a8c556822d015a204484d83b104ca2c6c03343b19626118c2cb889d05063a2416888112136131c26480750d4622b40178e6b1bb6439c133889d012e1cf41d884e10f5e229437788a680cf093403380588b1300bc3b1846305b201ec79d826f0b122ab411686bf0df6025c3d6873c8f5f349c1808f888f5b34841808f828df739ac6ed458980f61d8c23185970c0645b4168858907ae0b6479d8e6b0df51e9667c83011db91bee5f08d211bb63e0c37d8ede892312442dc4767870e0e2c450923f11591d8e16c82ae8ea345a40358ce1020e347237ecc33171241ca1ebc65d07ad0b6616c80008bcb0a842f242d988b20b6403d8b6885030a0416b46bf80ea197414c88428b132c4c301859700ea13142c485e5003a15fc2bc910b0d7d1be614c88128d7f11e4348877c85b31afc22c926905b2032422c807b0dfa08b40568a1f1022426c26484c7150e1be237ec2d90192116423184f307ae2c4c7358c2d181631fc63286fb82ea2cc41b646f98b52009463a90e704ce31e46608c23194a14c408287ed12810b6622c80c900f60b6411680ad143e204403a8cb485b3118c2d480251626043458986031cd616a40128cb5185a31fc63280750bca095c1b7910b05b1193e6e2836d1a1117962c48075003a118c2cb916d2212179c360858d0afe11e22c4c075003e0074231859722da16e434f8691149a11e62628629092611fc23c455f91da1b9447745138a2610da257c52b194112b60598559114d0d2e6059181187d04362cb860322da20d413c86a5235230cc43240a188ba3c3203dc07b01420d2c08643d787e209e4405410d80f6028408683d7162602bc20e43d780f60284735810d21b605721a5c08f03fa426a0c8c16b013225ca050c07b014218940c840a181420abe7bd845d1931028605085a9004a01ec0c8c08f006606442318443085e10520c8c597011e328c878805b0f52110c2378589100d028603d80c91cd616a4012810d21b602840ae41298206130a064c4550411028603d846300b604343d48085088615e44038303085e20dc1e380af1fba3f846ae407b80f6000c7a8407b8002000c68b807b021a0284049800308b2322c0198285200603240ad868c8193022c0018f5b0a8a3c1459f85a9004a3cdc13183e3019217bc2ff913d1ed61a6407985571eca27440b7883d12e503260458003019201d440584070abe24a42ad89d08193022c2d480250006032409480f3080e157c494855d13a104a622a8b3c8193155c32789dd0c023ca449489d080f716a401280a10006180c8788247055e09e43529077002a24ac7ff85e508ca466c1eb846b0df61bf437c819105ee01ec03f8413069212b4913845d1eb102860018f510006345c257810d0116))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0058b7114b22ec452b8067011e426c231828f20a2012c086906721d62f7c5de8df902fe0f2c4ea825712dd002e033800b00f60134061400b802a01340058e7115f616a457c807b155a08b4033808f2136118c00c8dad008e0a1439a8ced1aa602dc5998e9103da133407b40479b5a3cec7338df917420dbc0234019809a019c03d8019050a12a200cc0150016019c6768049009a39c42d48af91e7601ec5568e6717420a8c3cf85ef0761002e033803f00d2005479d807b009a2ab4116808f2136118c2cb801902c2002c1428a9f047240a44a981b5063e15c409581d3005645a4523873304c601b47868d671b7e2b0c785412b9a02331c258883a80170064033803f00d200ac00a8f3b00f60134556822d011e426c23185971d1237e400581ed099a04ac21c84150c362b445868aed157104ae2cb8e8900ce00fc01580151e760b4407b824d025645a4399877703223adc1bb8d5e832300ac0db872d039a0c2c6b3400b80ce023c84d80691bf201ec0268019002a2ab411681910ae215fc00581d3887215ba005c02b1e76083c12391690e661d843bb800b03a6291c1858ba11acd091e79d8cd119f210ec15a420f805609340959169148e1ccc3b0800a8323269c593895a8257334467c836f01e702644514019802a01ec0268aad045a03cc033807b0e6a0a1400a82d10032052407240f380ce023c84d806900f6013439a82851bf2005479d8aad045a118c2cb80f308720c0c8a7900b08de16dc2d984d70cf617a415b8325206624c2079c067011e426c4aa8463029203ca005c00b036e36d41b98edc81e70054033807b0e6a0a1416885971d120934015808f01ca1d4430087330e6212443bb8571222a1e946da40e581622fc45a2406980f60134116806585a2019c03d84a9011e426c26984d1076204f43008274809b005403382d1009a3a3c676806502aa1a6c034814f1aa63a648568dfd020236b42a08af280cb019c1688015009a33b4024808f08c60a3c2cb860322da414484d809521d6419c6cb8160809b019c16880f30056019c168808f08c60a3c66986750c06426c00a85971e76012c02684d708e611bc01f810d1362419c8a784ff02fe10e421585570bc63be4690806507960dec2528f7280cb155c7bc8edd1bb238e47b882570a760642026c06705a20a3c82884630b2e180c8b6808f21d6426a00ac00100ce00540ad820f00f6000c5ec807b0006019c00a820f009a023c03a80651e6e3d946e78d171e0a098c53f812b1da10196001820f00ce005403d804d0056345c782804914fe050476880651aed013604780750b5200940a88145051e334c123808b02fe055c0728bd7172a2dbc0ba804c841f019c00a815b00ce023c84d8597002a29a403d85a9004a079410684631d12131c264803f21ce139420c420d89920a1453c8a5083cb023c84d846300ea165c301828f19a645b440590570b1a290a0e0c0c301e70a5c079806882ef1a842df40ff8d020df207bc08f007e439c4a94015802a0002061c03f1ac1005600a80c30b520094033829700f600fc6b080f38b2e023c2328453099a180c828916d13ed030e03d89c10006030c34640e59eca373c0f88d768187019c00a869b052e05542d4802500f601a411689b1029e156406185391386115454d89151b26040472640c3807e0a5c2cb9029011e426c0aa856e80d3023c84d84630d360a5c2cb8603078e334c1f8916d14861a842c690730c5200fc23784ff0856453a026cb95179e2eec12b902501fd012e2cb808f08ca114c0f68603051e45b40794015800600543464047914602644c84015802a01ec4e040198c02039200ac067011e426c2d480250b2e0f5c00c81ed099a0704023828514ee29440b08015038606b40ce9061205218a2023c1c100ce023c84d80f707ae006426684630b52009403d85971d1200fc425841502c208b44ad895303ca12244c68639009a2b640e282d915b218042da824d031210e4047909b1bf2133401584630b2e16a4025817b056e011c28c85ed1f9210ac061894a808f17bc126818908c6174c21b804700d21ce410086650f7611a40bb82d70132228c456834f115505de797853d0a863c52026c4630852109c287840f0bda08344a5404b8bde13cc015808f2136118c2cb85a90a421414281850108d2192c3dc87bb0eee0804034806b22d20024023804b009a073421b82ff0bce0d1c2ea8281077e0c843aa817712ce25ac1a7896882f705ec36185188383019c047909b01ee0f5c00c84cd03da118c2d4802500f6165c39a82851d1237e487383bd045a16340e0888b0c0216d400d88090a020b640a480b1080e228c45688a5114e1bbc1c58f4881e703cc27d40e588c6165c8b6808f213613340f687a30d7a178c109858d056e18a41e686950c6e1c5a00cc067011e426c1eb80f708c601ec01f822d041e1804659801902c20b6407282851c66254c0d581ad0a72340c4db8993134a26d41cb8ae881cb01ec07b8067041e180400c82d907ae023c231909b196608b46fc80e500ba155429c89b713460c6426b84990c2a269c08f831f0cc216cc25a899f13260e6479e43198c3211cc237831f0cc212d44cf838f1e79039603d806701ee0f5c01f801902c2083c30085ef045a023c84d84ff0c2a269c2d989b1035a14e433084328033019c01f80f700f6) (q (ReplayFast.packedGroup 6 0xa042cb8165039a01040b28047009601744d78b61201e03dc140800b08c6165c2df859703c63c8c0b0877501a63d22030c8f711ea1ba446f405d808e0104140804b08c6002c10f805d04ea216c025805d12c6165c2df804102ca024410f909b0266165c7918047001609fc05e80f700ba012c0b381a91596118c33580dd022a174c585405d843e0104005812b00ba16d4894405d8256002c02380410096059c0b2819f00c20174584863920c5018689f81f520fa0e7c09a405d808e03dc00584630082012c0b3812b033e059404881ff0b2e09fc05e909b1e4604cc2698b0500c204c47cd805d04220a7c2f6842d09ea03f2030c0f7009606e429c806083733d2444684088257010407b804b02ce04ac0d981650b2e06e2095c04102560592140c09102c909d62da8adb03e9087e020804b02ca087c897424790620d7a114c4d708de418a025c00b0c6608a4020816501221a5423185970c0245b40058a53023a012a11cca0713f60e3c50d42298b2e309a10fc00b08c6024433a8d048427117463741e588aa3c7a0efc011003e07da098c0910b2e077c0988ca2822b02441688a5302290706207802283733c8c2aa4187a19a45cc80e413f9f6611547c7412f9a5204bc51c86f3142904be37686eb0dca284a085c6d30dd6285a074c093201e204c81d80e881fb14e42048fa08083002c0e0804081a723fc069891d11c1039e4078825103a203481d80e681ef074c0854041801618cc02040e99e5e3d2472481e480bf076c09f404180be03dc3008047001603f45b08187034e176435c800b0082011c07e8b6103f2007c07b81f52136017c0c381a70bb211bc2cb83d10c0207fc0cf8a53025e02f42da80ad066a0b4400180e9099e44aa0c3c04701fa002c5b080f70c02017c2cb8041025e02f40fc81f50b6a04dc00f909b1bf202b40dc906301be06cc1ee86b901b903f602f81370b2e011c0058041025e02f407b860108c640740c380fd201e042c10981b3037207ec00f89528373180416885b50371084e00580df20c506e60058a530b2e418c89585550337133c3be410b808e02b207ec18700be002c020812f0b2e011c05e80f70c020b44529800303ea07e433585b50042007c0dc909b0216176423780ad01fa07fc201832906c2066c10980e981d214e420440e9893214e427a88e711de233c074887c8337118c2e985ad086d03f60d986b906d20cfc07e8554830f017c09b800b008204bc80e80f70c02011c0ce81a1033e066c10f8945030e26bc300804108c608a48a181fb10da007c11c80dd0cea26ea11cc4630ba6144a114c6010b2e16d406e81610a223d240c18ca281bb058406e421f8336067c0d0819d026e002c020812f203a180423181f503f217642da801f213605847a4821f0d7208e2109c1ed225507961288c6a83b7337c3f18a390dae284a0ecc659234907360998ca2827f01ec7a44115a136192483940dd84723d2202fc00b0c66017a06bc1cf039902f62318e8880bf0b440058041008e294c2318597017a0c5418880d7002e017c11890d71d12084c84d40d781ee180405e903500160c5402380b3080e0b440208a5301ba0cdc5b090d7022a058c06b80e3012204fc8f381df06f20e9431480bf03b1037600580bd008203740ed83ef02c5037607b8601017a40d40058311062a011c059840705a2010452984630b2e435c08a8e8902c6035c06e8091027e1a2c8f381df067e1e7407e81d98aba14e411c81d91e5d0456231859702c604543df41d98ab202cc25688dd059622da05ec047016603dc30084070016118c1148b61017a005c02f901106ca426c5d481630aba42b426a81330eea14e40f289111e9102f6114800b0082118c0b18091017a07644a94239a3da23fa114c00b008204bc0fc801f2136011c168800b14a6118c2cb8e8920c6121c109d07302c5083e433800a841b0f9450841e58a7226ec0e740f781ee074e319800a83a307441c6837e83a3232c1c988d4839f073c4b08a0c839f073c1ca838f1409073e4f9838b13f107368998f3a81ef002c07b81c181c6418a086c8df11c21b6447240f7808e03dc2cb846316c2002c086916d0082294c0fc801f092103de005804701ee0436197810c8323084c15b85e882c320cc469838b072a232a097c1bb04fe07ea095c091025e426a086c323046208a207bc4630b2e45b45299063092216e424080f7059e17a207bc63f206103ce2c1800a80cb118c03240e5803e07ca033c6f7202e28cc36e8a1080cb002c145806500ce088c055406980d207441e089fd071a2822061c891126e1fec45986e5144101ee03d80c314060e4c50a40c387320e5c4fc407b938a27841ca89d080cf180c158806680d30f7c4fa81d080cf44241e882f680cb180c158910907a20be2025d0731945011e854800a802b3eb40e7400b802a000c7a880670016056c005859700ce006403d808f213629a410681571bf2005402580b1008e26c2025c06702a2002a023cf3b155a08b405880e511461a643b38931062e229200cc2d103c9002e00a806700f6002c52b81c1002a01ec0058b711762019c047909b0b2e3cec01f8019045a2ab45e48263008e2e5c0258b8706160ddc3c6804d050a2ef41648420809b40a44c7404b9e761cd41428df913aa03ca023c01500f60064116800b00ca2ec200cc0151e76) (ReplayFast.packedGroup 6 0x44005859701e645f40208603003242b42df8293002602bc00bc16300ea2f0440d89290115004e00580f30b2e16fc14990630d7202f402086030032119401b90d71d12004c00b801f03f20384041800b0b2e000c008917d011a06b40c140138b2e16fc14990ad20c600dc8be846500ea114c0f684cd00260194335864701c61222032d1e122560592009c01301b62e8a00cc0190c0201062cb80f30b7100660058597033e002c0738293017a00dc00c80110006023403284070b06342c0d580b30b2e002c14985b903fe0102032c0d70b2e000c00580110032039c03285b9017a00dc06290630906342c06986550bae174c8e68341105503160018011018a02ce05984591e9e14b47a540c5803202bc06b85970006002c00880e700ca16e405e803720c6120c68580c50ba647340d680e8818b02bc0d681da80cb0a4c0f785b3018a023407e8d03018611ac072806481fb17fc7a840419042010420440e98306076c32a89ab0a95035e0058597033e002c07980110006165c06b90630b721ae42aa8539011a05dc2048041088d035e00c800b01ce0a4c83186b90aaa14e40b980030022002c0738293011a03cc2cb85b903b6060c32a846b0ba6152c8e6867b08de18a432380d681cf03cc56e40dd81ba3bdc63d82531d8503961f2823881bb0374128826918b50376636825d1d6903168b38efc817b0044222820e816732242988c82811b3a4c7ab4065a24a3cea020cb050a950066130800a8023002c319800b023a0194020801900ea02cc231801703b2007c008801d0016294c2cb808d174a40dc0cd84790b02099c5da84070f4e100a032c0410032002c08e808d00ca18046cf40658082002c65580b300ca010400c8075011e02b440d8929001604740468463002e076400f801d0cba39ac529859708f2066c80e8b610cc204cc1ab408d88c6010400c8075002e076400e800b14a61a7c04640b388c6010400c8075002e076400e800b14a6413c13082d10b020236348847880330b44005804116ea002c02080dd003202342318597080e0a4c0ad90f9016602f4062832b05c20902062c597011a101c5738581052643e43518a531356039484d82e101f902f61548b6106ba3f340c6408d88c6165c301828b1626413c8b68ea710161604202822101c90066005811d0082002c5ba801901ba0104735800b14a6118c2cb8065017a023482b8093011e341c0579025101e206c40c8929199a369c545817507d9023600580411cd6019405e801901ba294c2cb808d22fa02cc0b38e6b2136341c413881b101e24a454583950716205c40c815d206a0d440718865018a039a046c00b1cd602f452985811356426c0478d07015e203c413881b12522a2c1ca8397102e07bc409406580822e94005401981ba0104735800b14a6118c2cb860308a20a2c5898019209e0984168916d030e202c03285810d22415c05583f90cc240ec17e8813011a07a40e840dd8082002c2cb80f315ce099c82780dd01d20c8c196840281d3037400580f301d209fc0208597209e099c23181150d2216d45718ea703210456020800b195603cc2cb80410b72002c8278ae704ce037480780e91cd602f452990a713562184175909a81bb002c07980e904fe0104735859715ce02f48278267031203741968b6102e21a7c812811482e30374192804101e6099c1f5800b209e2d8419680e90b2e2b9c0c48cab0267002c14a80411cd602f452989ab022a426c432910b015a0f1440a881110360b1c79740dd8b522b9400580f301d20104735859715ce02f482782670312294c09981e3135e03740b3ccab13550376005827f1cd6407414a85a9213602b441288191036205c1a78387104e3d242da913b01b904ce00580f301d209fc0208e6b0b2e2b9c80e80bd209e099c0c48cab022b002c14a804114a616a44d58661213602b441288191022206c0b8834f104616d441340e980160104735859715ce02f4827826714a6118c2df81b905a2415c008801f011e02b40fb8b61227603a205ec33701790396529832306aa26ac84d801101c902f62318597067618748b682411082180c53e82b68083002c3198040802b005408a8133242638e2048c3cb24023382025ca33009628d2020c00b00820a4c52985970122011c07985bf05a21a84349816708c602f424984cd15b2328c11881de82cf165c00582930b7e1a4c35082d114a60cac31484cd02cd018603081cd0dda1bcc47d41cd91c21b9447140bd8c520cec05e81d90462003c35b41b9a06a26bc0fa41a9916e0b1445f419f8b0645f20bbc30f104d0246023809100160104149859701e616fc349822902cf165c00582930b7e328c008801f077207ea00ac0151f0238fa048c00b00820a4c5298597012209ec84d80bd09a6135408e9073165e05da0afc85723da244437a88fc826714d42938e36822b152429f85311c9503ee08a80fa826323d447c86d111ed04ae51b8a350dae284208ac10d11f21b5447b410d8de21b7c47e40fb8abe23c2020c00b0b060104047800b007a0a5423189528113118c02d81d9006e022440381dd01f6089207ec81302be2044161881481ef37e4340915880bb2d4c22c8a908083002c2c1804080971b4451b404183a60104025805d0502118c33a8cd50015037608680dd0de61b8447e40dd91ea1b7447c405d8082))) (q (q (ReplayFast.packedGroup 6 0x218c81a89b3037328040e48ea4833706543678003051a14c40a9819b0d6215540b841a388b22eba0cac0030bea06540ad81a8832b068c2fa8003032a050c8788155036739746fa8bf703e236720cac0030bea065465f41a988b232fa0d1c5f50337054c0cd419f8d9e15520cdc00313d5065622e8fb083230a343518ecb0d9e13c402583310255063679d8003012205fc0c68afd12ee13b42de898b0b3a47541c88982831b02440bf81870fea26120c3c09102fe2622063c16f230242e406341718d9e05c451b83df20920f6c0978db105ed05ee0a1809082f308347154173880e24a450841138226299a0b8ca370fea28420b2c049186d044e3c485cc8167412451b408d86da1f5c8aa40658006018406183c3015a1b2c33c86c506660c942dc86230cf6417c115845308ce110c53a8cdd1fb501460b281731e2100de028803702a2053c14a805da0c618ec339900c806f00dc0b88633011900de028806502e2017401b800320922f2c085406580a205c402e8037000641242aa810a806f00dc4318064806f00dc2db86631fce40d4089405d80ba429c0b88179016503ee0c1885509bd02ce02e80510d3e1a8c3488171006e03ec001817b0ca218bc82385950166296c314417b80060144824805d02f62f2c0c1c6f700ce060c37a86e31481060e03386f7143a1b6c50c417b80a21a7c330405d835601720bcc07f10cd05de1098f0c82e717dc7c6405d80a2000c824811500b905c60b8827f0b06460a0b8c05102e213bc831411b823640420b8c0fb015a000c028904902e605c41499063022a1554806810b0a7219dc46b813713fd05ce0288171052621744e7906282e303ec00182b9015a014482481150aaa042c7978539035223b207dc05101f604fe351828b0b06418c23f8c7921124164935906f021b0cac0ec8b65228503ee00180512092418c08a828b0c7619cc80683f5027e017629c855500cd0146028815100a20434001858320c6045423f8cab0b8216e484c828b0cf218bc02e405181f601440d5809a80a3000c07d87f500a206ac08a855502160232089c7690225059e145901e81f703ec0288003022a160c2dc867901860236046804f1f1d05962ff85f51e59057e667811d96521692028c05101f70a5480f40518c66000c08e8233203e093413f828b0fea0f7c07d8f2f1f1e3ef469c8ef317f217e402480508267252c01190370d050176061805c823b18cc08e40ff81fe1efc80e411da03e0a2c056800304fe0ae408a80611e5e3e3c7de8d390bf20a9c46241158d72418a086c293203d03ee0d581af01f5042e085810d11ea1b6c47c410b91e623bc36c88ec81fb065432640f794aa2fda07ac3851d9103ce68181b881d3113407b40e78dda042a072c4f3045d02760a7809c814f10f460c407780ee029a070c659106d03762268a9e81b716840cd40d78c0a4792062c45924ad02f62c79026816715ec2cc4075808a09c2029cead2489011e2268abc80830ccc2b44017881a014a009c3050489004612d8a988017110c11e4003800600442d48017002601042cb800b0c0203cc522869904b101062d480030022005c009800b0082011c04d83b5215205ca023c0030022176a020c5a90006004400b8013001603cc0208465008e023c04d829500ea28948278b0303ea219c06b807f0101011e0058041215a2c8c83188670d72011485480f30b52000c00880170026011c83786a300ea13a406e80bd0b6a02cc03f8812817b1fbc7b540478b2e002c8548041215a2c8c2328e890006004483188670d72011407985a9002e004c06285b5016602f403f80d701b6011c40940db808a035c00f903b03f61b0458140d7808a119427b8952818b42a42cb8d050c4219c42c98190816711942cb81f521ae07dc3208e89003e06f4512886a8107185c31086a681030cac19d82308083004400580410102026c433807f20dd02062d480030022005c009804110c603cc005859720c6219c040906f0d22138c274807f011a057c32a84a10ba6177c3f784528103002c02080030022219c831906f00fe0d242aa8539061a3d6422a8f4a808f3cbc7508c90808303cc2d480030022005c009800b0b2e01042da81f520c60d5c4958081008e28ac38840818d221a8c63c84a106562d92023c00b0b52000c0088017002601042da8357003e03cc02290d703ea40d4023808112a6037404685d70aaa14e480940818006004400585a9002e004c02085b501e60ee40fa4065806e40d47f3866b06ce020a020c0f30b52000c00880170026002c2cb841f148a023483186b90c7e13bc35385550a7219c4033401989da156200bc025166d004e00885970032119400b801300320044005859704c203cc2df8293080e418c02082e5066a21440ff817a8083165c0088019002602f4005803704c203cc2dc85bf04fe0a4c2038651041e418c02080650d86100c1d5866b022501962cb80110032004c05e800b04c203cc2df827f0526418c0ff806480e3116464240658ca200dc2328c730bda24ac1d681f8808311940d181b10e0601c4639851b0a3217b422780f50aed004e00c84650022165c00980178c021af463840138082180c005859701e645f405e801908ca0044009820f00fe020485685bf052609fc74489af002e002c2cb917d0022000c0bc808d0366034c1a085028027) (ReplayFast.packedGroup 6 0x61a097c6190b0d039601c8f1c8123031c911808f012203940978a7116962d3471d8be1026211ec8d8847f090612143fb8d8309961d7c6ed41319c763dcc297914f16be04c40ad90151e763b7c8e381451bb504c621c8be1155a000401582171a4104be71d9223012204bc0988157022e05c443f4131812202c2097c0c7012202c409740e5888a453c23d80a71c762f847a881731ee5029e5f080a71ea10246911808f018e0244538818500b6110c04287a9100e21345ad4091a446031c0c6818716b60244072923481230214221805b007e023c86d8131012207840f3802314ea136c4168fdb100e37c2072c55701ca02640bd41878f5202144d88d5d030e005a0c6c0c7030b06147b9412f8aae04bc4764091828a02440bf897482f727741358f3b02f6050c0bf8986825f03940978e36830f079c20e41859c763d4487d8d2082f30d0c39d41738f5612343d9879b020e14bc2614171a3b22e1c09fc10323b22f6a00ac01511d903b60c280ec826309ac0ad8f3a825f03942918e34818f031c7db412b82d61f6208ac05b2046103c4244019888602bc00c85aa821700e402d84431fba436c1b1880681f71d1c3c786aa81cf3e0c0638459196d031e22b8f8281873de422e8c9680f3118c03c878680c30b441458cab00c102ce0cf8047801e000c023805101861ac405940c38006003c7c64047801e1b3c00180472092030c04790f1051e419c06386a3028a055c27784e712b6453c83a8467084645d408b894903063dd471a83df0d6214d40c640c7801e1b3c00a80e70d62061c0a18f3b1c762f840638d2081cf000c7bf8be51c7a349406380491e7642f40aa81011b0d030e00780470216012c358812f0d463cec34f80030d9e412416888f319322d340618e3b07ce045450b82e900c2277c137800081871a8c79d82d1027e02a40008d2117c209bc3bc920513c501862c18a5b212d012e0018f8c808f0b4400786cf0006018414790670b7a012c29a801515d6011a025c5c10afe1b3c57e80c302562c2402540c38b8215fc3678afd01f6039c584819480c3003c00180610d62030c059c0b3025f14b47b940c382160b4400786cf00062d3403391210d72030c7b9410b801e0aba07dc6cf15fa17040738a3d0afe1b945848a3a80c3003c001806101f614b47ba40fb800607342e085bd13ba160c2ce8ae080c3000c0078b5105a21b3c030806722423dd435c80c38b7a14b409787f50335019e51391a080c3003c0018c9d08ba3dfa02ece8b1e720c2c6bd4037810a006600b87a8801f003c367803700ba01842db89b1035a0062030c03f083213a42aa405d806e1b3c2ad803700061b3c007904900c2017435881d280bb00dc0278003001e01740e884e90f523da202ec067006e000c007806100ba07442749063045a3cb407b88a880cf019c01b804f00061b3c007904900c201740d880c303a21a7c274866106e21ea42d78f091e72119c1f280fa818701740564067806e1b3c00786a30aa900de00186cf001e4124030805d0a6216a401280b311da1ac40618037026214c4351829713ba0ed403340378006028c01b822d136603dc79640c3800614c403080b30d621b3c007904900ba030c085813182e6101c0bc8e2082171b3c3508661076a060a061c0030a62018447686cf001e4124061869f0cc206ac0c140c3800614c403080b30d62068a041c04f22cd003e03085310d9e000c041855b000614c40308083001e05440cf400f800614c402e806101061b3c00780c30cf21fd42dc858300c9030e06181b10261020e3678a35016604ac36882331465018602e800300a1017603085310d9e000c085805d0d62156c059405d821601840c886cf000605c4824855b0a6223b402e808303060ba417689dd136606a48bb8a01039200020d4c58320c6429c7cd81f481071a7c367866080bb14c447685a9004a1b3c041818305d20bb44ee805d136645dc0dc40838106217432990350c6a336c3148a01142219dc505838708aa3d020b8c00300c2042c29886cf0ab61b3c059812b0d5e012c1b081cd0379042e03081910a621b3c00185f5241a39741f38a8102e241240ed8115030606a44ef81b3197e042c137825d05be00046678ef0836743c40a28157036504563678115206a218c66d800123f627e40e581c9141e16dc4e841db8bea27aa0d4c1830d9e0ecc08541718a621b3c0b887f5035105c62fa85310d9e039c22a8fb102e2065451e86e51475065636986d9147105c61988b090afe4682030c1950d6214c4030400f8d9e000c35c8d0315620fac3308d0b06e227342088329064e186400784450932498c21b40b38d9e28dc3fa9049035101862fa86cf000602cc030904903a5018600185f501661b3c0ed81710fea06b403041dba28e074e0d688f882e323e40d880c281671b3c0b880b3039904ae367812a83a3000c0d141cd8d9e23b4174812b825606a68a3812e81eb03d47418c808337039c17488f30da623c2073c0e7108e28520cac00320ce06a20c8c5310d9e000c146819503360644358855b02e106460cd81950d9e000c1468afd0a6207342ad8190839b066c0ca86cf00060a3457e85590a6223b414689dd0d9e019c1f982df05da27bc4d981bd00960ebc1d18a0121a2282c55281c9046e39b20decb091fce15fc2e040678a621b3c0958067022a)) (q (ReplayFast.packedGroup 6 0x54c0ec860f0532002c740862880cb003c79240478096016c0c080030b5204c431987a9010a15e4023802500a211fc032846102a60764364865d13ee0a6467f8cf50599019602986cf0096060402881af0f5211fc2d48047004a18cc001803702620194351869109d24124414862f030501460258181010a000c10b810f042629d423081a8808f012c0c080850006014c367805108861ea43198037026202740d7804708c2054c2a7865d1e760a645d0806713b9011e23f85790afe000c02880650d461a4427485b71e762d0c023819f04d2325a032c6cf0356019204ec0850af2000c0598461042e1b240878cf514e9012e1068181009616a411780a302a204e40a4814f013a3bdc309888100aa1154093422f841a012c8b3804f041b3c44025c1810006014c028804b009e083421f41e7809e0cf2061c04f2479012e69081810006014c02880c302a2079c189804b214e3cec1538d8307ca3264134802d2009079e06181531e76014c0c0800300a2030c7c682a702a208bc3c58fd51fe63d42061c18101862dfc15740c38302000c02982af0146027415c81e6816702cc061422f87ca2d7416a826918950836051809d057223140ff8d1b054a33da0ffc2a705463b520f3c1a7054e17dc46241a79d2e3d541488ee28303069c0c08f1303ce04c410641e7834e07fc0c0c1a7030204c40de81e6835f110c0d741b1826203120c0c18102a206c20c0c05303ce17fc0d381b10146053c0c041b183ce069c0d841e7834e3e2a0d7c963032229d20d3c05324420544367814f0d52115c0a881e700a6053c79d86870d9e17ec1f28a1b034e06bc4af8a3504663dcc25f8a3e832300e481041818d9e1aa47a2804f0fe623da033c9e50a421bd437389df13a60aec4f3405380a6019c098822e80a7019c051814f0262052409c82391dee014c5bf809d1ad63c1402a818080a7019c11c805302a2064456b423980a6019c051814f02620524027823900062dfc04e82b90462066446288d1054e017211cc15101b108be0a88053009e19b2112c2a3054e3bb2110c5f91a6d019e029806708b23302033c0670442000c1178225010908be029804f045e322a112c461006e1b241128d6f042e043c53a42318bf23da2110c053044206f2117c45900a5088622b805283231154029c05301460644110813916fe053c04e81491b7e39c479d82311d6d08860a8821f845e3c320c8c05303222dfc0a78f3b014602745d081490272000c11041c188621fa40e0419180a60544060cf7b08b63e2a029c067243e03047978b25163615440bb89c90d32120c23f91210fca15e487380530d760642060cc99243e019c9178f8f02a63cec2a7800313921a64566813b029a087c6ed8d83005a17ac05b802d08f61d1439e87410e563f543ab80d1061608e408480c11fe62a8c67c8ced04fe0ff2060ce8501823b3211cc003169e3a5c89085830fc908de25584bd22a108be22d8f1283bf077c789406780ce04c411781e900ce028c04e814f02a2052409c85a9046e3bdc22a8ab51ad237043e88eba846f07a4001822f00ce028c0a7815102922dfc0cc8455046e17e46c9804f1e6a338c7434237809e3d8a117c1e900ce028c04e814f02922dfc09c8f3b045e39c475b8dbf0463359c77a87ce845f07a40018067029e3cec05180332006093404e814916fe04e4110c1990442360c76f89a91bb508866c38ddf1dc63a5c1648ce280cf07a40018067044200dc1098217044a3302110c22100ce08ae0278c8a8453013c913422180ce3262109c10f0425087e112803680cf11640f4922f029a087c6b38f2f164a2c6c01685530d32054c1fe806702763cec126847b224236fc3f280b70b0639c418586ad01a1087e7c181e9245e012c10f8633044108960fe85530356069438e8a74844300046908265054e04ec24f8dda843f48bc0f4800316963e3c5a685530d32054c1fe8067224211fc3f290e70b06132414c84670fbd085e01c84430f52021402d857f091211b40c2844b0861084e22187a9010a29d4319805b090215e467a8435068a084619c856482bf057c86b420f9a0205d46df41e983d20244795420d88b231da0ffcf13009e3c1a0f7c4411e2d07a604884571e21079e22d8f0c83c7195c21a41e1810a110c01c80cd1e3a112c2b186c883bf117c63741dd88ae32520edc04f0c25074e1b68db28397013c600418b8a5e062a0cfc9dd13ae12f425384b3123e276c81189d8818f0d2c5b44091818e067c0c380908363013c22c8c8c8347013c7b04187809e3d9a06cc04f246d031e0d880c7088616ac3d48643030e016c01f808f01b2436c5ad861f02b6051404c811513d23f6c403859081b3023c01f87a9088606142d5864316b6122402d80d901be2122063c1b10396067c04880c702a206cc0d185fd02ae2fd46cd81f103a305146f941a3837202c4234815703463acc3e08f450ee63e8c72d86ab1b3507360828d4e839702440cf922a837306e47d141c98a5614947cc41bd88b232f20dcc44117e906ce29585331c8d06c60cf8cbd08b202420d4cd6f0d91068e11688a914aa2fd20cfc4570121066e19382bc832b303c2a98c0683230a6c38a418d887217445c5418580b611c42368acf004505ee9238c9a812302447c5417384fa06b44d8417198422b0a048c091244605448d841318146) (ReplayFast.packedGroup 6 0x31a40db80471886041c851837b0e6605a40b587810e4630c405a813506d6051c07a823e808f315c230865d18d201240a68153184a320409d800d1861010e02380ab08c249a40218117017e329c6268c1f187619740158101163e317a05fccbd0cba02342a28107033e21f42fa854d1981023661a8aa91825010e93480ab011a02fc0218ca4817f319c62a80ef00562c7a021cc79090a02fc02184c508c205044e4857f0af20f246859099210a18a440e88250d22128c25c84f102b2207c40685070f8e4074341408da012315462080ef00560dec0a0816b185d011e0a68461194a32f4611865d031e0ab4632400f88aa003c22c84570396011c024804f191232348378c490056023404591810e96080442c8c84811b013c6448c850a56054c0278c89191e31ec0638c910bea02340d38c28808f1164023400f88aa0b4422b800e821b11047d240c78d32181c0b381d8801f031c007810d041106be32c81e2821b17bc0de828d0626468c8d586a319e206c42cd814702a60564055855b051a0fdc8f781af07060eea007c0c7041211640074061a14e0a2c2c1806102ce416408641b18b82466c2de8ecb037e13c2007ccbd0bde003c34c81670322302c02481b1049a07340ed81ff03b1076e024926903b6315c6548cb9188600ac08383a683b704c46328cb5232600020ecc3ff0aa61c6c38f86cd22be073a0e6cc4718b23fbc64041b18bde003c34c819102ce081c0d841bf841a44820d8c1b1195232e486e8c42836301240988cb521ba3292007c5ef196a003c66041a99dd20ab47d840c7818e06a40de41af863a40bc90182f4835308240a980ab08b205640cf8521039a2bd41fb860723e6113438e40c783be031c22c8c0d1986319c7fa8fd50f6e06e40d740c783be116406341658b7e443c0ec9098818f06a40d880c7039a492c0b241b1837e0594022828b20c6160c10381b1038744847f2416583ce3d0c65c8c0918c6059462841bfa4d211a43db8fd5037d06c65418531152106a60d881c31faa219c3db8439035211a20d9c1b303b6151472b41af835e11a2106c40d085d077e0ef8459041a31046068cb721ba329a106c279195a031c0e68b410d32490a063d26908d21edc7ea80c71969077e22c81de840f181c1fe41df83be07fe65a81e78a5632920efccad029a067a0edc1b31f3d07363088c3d0a6231120e1cc7d180e32c4627816518c106fe6328cbf1fea302a0d8cc0719623fd463041af994e14ac65b41a9895e199a0d3c13708b2067e93484690f7608046118c0b0ffe32920ccc03f050a167458390290c6105ee142812682ef0114667858304fe06ec10381f682230444193832902f605da0c8c59d0f31060e2308fd281df03bc62041819ede041c0e6417b8086136c24c80230c4e12040e2831112a105de21b859124c62e7207fc37d0cfe03fa0b6c28f011e11845128b11090e120484c90e70b7e16ec303900c82c31104695414b88823912099c4410f2903162c1906301c643448a181fb05e2102c0628a23233104c60008e13186e38a2093c03f0b3a40a4047846108a63f4c26680dd0036070c0ec8628817f120405f411f84f216740228583199e18ec16e90ae81df041c65340d199b21e0a062d0630b0627c2059cd1b00063462050c2791549008603782830b3a24fc1ba8249004206fc0e182bd231e0cdc19283d923ce1a8490c85be802b012c2ac8014810709a41358c9a80d317cc337401d803a054c0598069010600740a78229042e0282059c14b00390286041801d029e0312041c01d029e3264034c01d02a648c2033c4b701a1011e0278c86803b007477b804700d2011c098801d00ce04c40bb406788b220e2023c04702a200747889167003a363a023c01d1dee019c0ed80470c1200e46808efd00aa028463780a3027205245bf8e3302d9019e0338151003a020c00181de80cf000c00e821f03b60076033805b088602cc221805b0b5600743d4811f08fe005c3198579034a1bfc67a86c91fb62c042308210816702cc077811f8c12011a087c44300b63f6c58087a8816702cc0338003036102ce0338f3b016601a6221805b008e436c2d587a9090611fc00e8017009618242a986330d3216cc2bc81990356069403486ff2056064438c401d8f5211fc24181fd00b600e402382d108c6012c36481d90aa6173c2c685d30fee18a400e801f0d1e1a0c09991790e3102ce033844300b602cc00180ef842e021408782130af21bfc2308cf50d9102ce033813102f604c464a40678166019c0a880c1809e10fa033c04700ce182405980c101de19b402780b281df013c88d804f0072079c051813916fe26c471981990b6616d415c81ff12b622e4464811f071e0e0445d40c1816605240f340b380ce3cec0598151029a360c6908c991ea209a401680970e7a3f547f98f8c8167348479d804700ce182401c85ef245e3264051813902922dfc71989b1033216cc2da895b023e0e040598d731eaa372c4d48ecc81672e840d38161054e0f7c5174067800602cc06080ef02a2019a077c00301b2030605980c102a23262060c003018102ce22c80032429027667e82a51a6d019e027806588ae3232029c2a3054e31a2028c26d01de23a2025c60d0006182a023c0530302012c02d8047164a04c431987a9010a15fc2bc805103fa11fc788806508c2)))) (q (q (q (ReplayFast.packedGroup 6 0x12a46b08127024619a422a8ded1336364a091c00f058208b452a87bd08aa3324686830b04c6013204cc1bd0246003c160800302ee08b452a80ad08b204cc8049269026a02640a9814702b205fc08b888510e22aac08288688133003c04c814b1902098c62b414b80922c54441852b18a104d652a8003020222a444e90430b6632a465c8c790a56067a099c003026349a45d78b1524b9048e001800f0582116408080ad02ee295411688a90c161b3c60289cb17fa115460381952012229c0f38c08820317e465f40f584c6410a077c45914c1031653481d281670b042f7809081333cf41318c4c80533bc43968000800f0dbc0b58b2b0e92001c85b4009898a11941e4854d14be1d7430286bd092a124c0be86970051001e0048007158d017e34c8607032100a61e7871a801f003c5e6800f0052017c04c800308ae3caa04ccd09009e02cc04c80e91e3502ce059809908ae0314074c151164103160f7804914da3c9c28581511c3d026601f8457013102ce262846108ae02cc03d8157018a169c5908abf0e1d03167988f191d7e2aa46b640b3807e02667958d6114fe055c77b8ebd1e5a01241568c371ce6063c6a8407b84fa29ea02fc455001e3c7a014cb63001f003c014804f17b100a6007845500522fbc0a8815b00be000c231815708ae2eb45c68f4517d22de403d8bc5028a2e7c030c16b016e0dbc8c388030245017e0148455001e2fbc0ad81510166026465582890faa051422b80c50b4e0184831832b0ca619545278a5d0c0e0bcc27784eb0636151402f40c5975a2fec0dc8b8d17d22de45cf85f10a8a05ac23487fd230d0266062815b0182054408b80e901de2f545f58bb9171e0c2c04c40ef82b603040a8811701ea040407780008203056c5e940ef82b60c2c04c8bbf028a095c5b980ef173102662a28103125a21d40a284ed013224bc48c83970722249c708892481eb056c5c08b83170a051412b8b6b16fa03be0b590c081d3115c062815b0182054408b8b8b17ce05140ad8545020603bc0748bb7172240243c28bb281df3d145c99009032d03a613b8145226a056c185892d123213ac276895b125e0e5c1c88927124a0bcc35a8191135903160a88baa816700a422a800f02ae2fba014c00f002711645b4400f88aa003c00980290006170c22b80c503460544045804f1af205146e882ab01650316001804f24a23d82014c013001e1154001845701de05440dc8157022e03140a2846300f60544001815b011e03d414480e91a6a000c0c080291be643948e48042805301240c08d4f1c2a20fc6d38e47005202dc113891b046a063a07accf31c0a35648728db2818b055c0a88003028a34d4015818106f6031472d407b8006056c7a28151011e09dc2d184510f0e1a9489c80c109c2139c1d081b300f503be0018fae81d303a48ea8ca281830c7c24186448027003c22a8013018e013c68b814502a2022c928804f01820aac6e740c1809e35d469e85450181031e0278f5e8027003c22a80128183041c021c16b21764382009c2d108ae03040a8815b0026055c0218cab05121f540a280c71a6a169c08f858320c60184195861d154e2a841c0924909de13ac794831b0a8a073a063ca970b4e33a2021c15702a2056c69a814519ce00046658d0f19ae07c43e28d330eb64024395924119f9004e0ad81510026055c077804319561f540a280c70b4e018419582f106364342063c181018e00a46cd40ef828a04ca021c15701de051407980f500860dec0b58df481eb0514079815b01ea00ac00040f586f62c7c0b58db902f62a4a079c10702023632077c151030203bc0a280c681df00ac0148d58818f0dec062c16b1be5004e0a88e5d02a2052c0ab814502b6031465582890faa004c0638a5b00c2418c2c182f109de1f6c0b240c79a9e060472b802907960dea009c15b02a2118426283c90b4e391c6a781810052063c1bd8b1f054205a40098e14818b052c6d38e5b018a03bc6a680c7016e2ccc72140ef9a86266c70040c79b4e01240158d4d020a089c05b837b0e662a2c03691b6818b01248048130818334b47d880c1018a031c0148d92818f499c0638f97020e0e9c7d440c7a4ce11840638d8b16ae3e6415581011bc62c7c0cc8ee6818f041c063837b028605ac6f640d3805600a46aa40c7820e11840638b1f09a23ebc5838ee8818b00fc06982890faa03147d740d3a4ce034c000802b01de041c7cb40ef86f60e9c0b5813d1bd5034e0aa80d3005603bc0838b5702da3e62077c13d018d034e0aa8ea315fe05b2063c37b163e05ac6db817b1bdd030606080d3018e33948338d2e81a739448338fb4818f031c14490451c9e39046a4811f1566063a063c0491c9a4114833824d04ee3a8c7f78eea818305247264043805600a46ad401388c2004c13984930a3d003e22c8043001d02fe18589188087115c0018cbc801f030422a8043001d02360d48f97031e364a021c45905a2115c6058cad008602346618a8d0169023605f80ab197a49a426284610cba0a2c2c190a72492045c079808d183e30ec62f802902022c7a046c5830516492452d90a720c632ac0468545020e21f440684e908a6059c0b291210fb6195454882ef01a502fe26284610a9e1c3c65e80b5808a011e14590630b06070a021c4c5009211840218cc31952315c32e84410056) (ReplayFast.packedGroup 6 0x28a405281451362022c68d8f391daa374c1268006811b01e4011804f001e0064040c081044648f4026d0db0f52021453a857d00990206011800f03c23db203cc00f0152019c183801902a201c601180c280cf003c01181e1009e3db2011c04f0045017605b80670195015e84a831f09060dc2011c01900ae00940118157087d008e02b802500f2008c00c808100ba219c0748439001e007404580710a8a11a43e0877322ce116460d86ab18f5017603c8057004a0064040800f003a022c011805d028a02342a28f5a811b0204007801d01163c140468e7b19d636ac1f182a718290236007801d0116008c7ad8d17054e35dc07d8f3680bb1d0c007801d01160174007801d011611646368c85183631ec60082a701f502060ad843e80f3015c0128725001d01762a28070804b16a4012800f003200e4221805b21b61ea404280370c6606bc890847f0af220a43488053003a02bc03a804d14ea35bc7ed8211021d014e0428579006e1ea4054804d14ea0bc417385bc809b110c01c804d00a6196c07883270b22043a029c05b1fb610c482f844b00a5015e02b805d001e007400c80390886016c86d87a9010a005c30480af03d201d60478461028a070202bc05700bb115c7b34057801e00a422c925a809b1fa48868ace8033115400c80c6804717e47824019809a115472684551f62115402b80190bf23c7a00cc00f0886006422a80231f5234b4299800f155e05bc153874f0e9a1f9c3e985cb156e13f2011c05703c90066007804d0046006402bc45508b2003c0148cac80a70c9c416404d801e110c02d81af0072007416880a900ae1e4c6ae83350666043c82f8cf5131a105a014c443014a402c00b914e8047110c02d84610862124c364900b229e190c6b7848901be1bfa00ac14f0e41003e22b800e802700f404781bb0246008a007c04f001e004c5ec400f8026013c7b3800f009e004c16080030052014c00a803f01d2055c0ad8e8b01823ce402e821904c608c4883822d134226542d9804c802b014c014800f009e004c16085f901d2056c52a81270e5e410c00a4053809e004c21f40298026013c346401599d61dfc67b4013802600545fa4013802a009402980130006003c160807514fe0ae40148b7b01ee2f1c1518080805301d4000800f16ee0a9c0018075005200fc1608d6100f202341278a67036e044c8608e5f0f06400427c8469091e1e2c21c818d0842402c5778a72811b003c1608a7f178501e65f9803f011e003c1608461098a054422980b1200605142d883c912f501d600782c11509004e00a801280a700544e0403b8b3a00ec0bd4029801e17e45fb4015801e01d400a802900a6056c7a28d351dde0a8c05d825123ea0dbc0e84053802a48aa014c1bd002b01d400782c100060ae400a802901d229541168079001e0b040294081801e0b04074822d00a729e444f4029802a01d40078029214e014c22c8c65194a2cec611405388b2302a014c00f058202b403a8003057229541168079113d00560018075001e0b0400a80291496171422a808c8053005400782c1007e358403a80030052014c52a8441021a058400080f51e79014e0078075000600a404c805308aa020204cc00f00ea000c00a802914aa1154001800f05820204024809f0f3e1d2c12682010e6a034c8b440819a6233ec3bf8cee805317e4110810d005101e604e82a705463bc2029c4550449005600782c1015a01d4001841b00f202640e380450b06418c4338081018a014c00a85570d9e0472029c099001e01d416080ad00f2106c00180450b06020406280b300a6418c80c8583008a01d400782c100060ae4462860b0d9e03544c6807b023604d206ac075001e0b0400182b9102a2d844a2886720c6160c0228025026e037409a901101aa081206ec425085604447e640818bf227aa03cc00f058202b403a80030572106c0808131008a160c8318079018a02cc4a2851d2032020406e860b0d9e04d4029c05301dd04d646088c7118621cc31683530ac215ca06ec2c101b90206831800f05820204001820b19ea498c4c6803b00ee058a059c2c1000602ca098c00f00060b040568a55045a02ce15c80b3113d040600782c1015a000c03a841b0132071c022858320c6219c03c80c50202182c3678551023b003c16080ad057202cc460889f117e15d44a290190f62231c3f8862d182e197c45c858b10e5040600782c1015a000c06ec2b901662312062c1c705820ae410a80b3118223142ba860b0fba1ec436787e10fe2080c16d88c3118e102c1ad40b3813a014e22c80528133003c00184590262298203dc40b19ea16440fc81f7064e191c149831a80f311640804075804a003c1608099023a01e40dd827d00f612a44d880b1029e05cc0ce80dd00ea003c05981b9026a11a43db8fb71a6a0c046f94075837611840c190610a2e1e84249807480f3026408e800f05822954116814b037205940598d35009201e474f8ea90a5611a444187b71d623f542d180c480f302cc1608a4904021eec23481b30122182403c804a82cb003c1608461098a1e1c3048a6f14f222a20a5c11d245504d654a81c90a6e3e7a091c157028a103a08ec099004a003c1608003050a1cd4091803d0376333c08e8b291ac204ce0cd90908247048c093c00f058229fa091c00f05820a1439a859d007e)) (q (ReplayFast.packedGroup 6 0xd4018803b0272047201dce170e921e0403681bd02422b0c04e81b100762c8c053808282a700c40774137814602a483380f0816b116c0cf40b388b6061a054c19f0146062404a845b0069028e0c4800c80630624006803101461f5400e40318312003404a8035003a43c40a781bd014644d42e18037029204e422d803080432d64010401f8a76007a030c62500c10246160809080a30b04028407783ee41a40fd400d804a003403b845d003a170c096810910ce05dc21c81cd1d3a04140d18099a14e008a03bc15305a20094006814d0152117408f80b3214e06fc04c80d900ee3fd40de874904ba0aca059c0b310ce10e408f8137020a3a7415680d9023602d209bc167026e02d2059d0630516160c02281c703860262054c0a9060e02cc516923282a7106c1688025001a170c0a685830516047c43384450152088c844821d0d660afc19b8a2d246105360848024827f05d40b8413b8afe121c6dd413583ba060a006c00d1589033e013837a801b033c006412d803a03ba067c14d01c1024e08280da80bf0414049805d0b121d0202ec26f01261d143a0877b0eae033c5aa81d500bd00360d1800d0002136401a80e101de041402e81530379017604987410eae017402f4093805e0d3202fc02f236d017605b813b02390036006801d01c10036006813b01c10036006815301c1003600082d109b200d40ae81bd04de02a401785c30072015c01b8109023a03740d180c50616015400680d30126017c2ce82791a1640a44e38fe50af226ac2e384670a9e01744e2875309762b0202ed16500ba11ec4e287c30831042622f819e81e700d4003802481b700ac02482192101021e08390e517fe12cc021406981e604fc0b24031833206540c6819715be0442003c007009e00c4084404182ca03ec0bc81030a5e021a018c1890b860104018815b01ba06f406285a700d2067a018c72901e1001e0278007003303a40ad81bd000203c41f181570346040c018830b0032051408e401982d602dc00c40c182d603da046c15b037900a68788189051e055c08b814502b600a406080db026a06cc155808c81b706f406d80fb02ca05ac0818031061602dc03c801923e20e2434e4007809e001c084c157028a03bc06dc1a30556047205fc17301b60aac0894079820602fa014c075021a0aac03c4007814a00cc801824d02ae05140ad8a290b8606f401480d30212001c07b410980aa00040d1800d0239034618580d10259014e0c481bd07c6091c45e400b8016436c029409d822a04240b94083962a01d4026809c801f003c04141d3801e083a053c00f014d04fe007813e83a3003c55641cf801e14a20e6c00f1d55072e0078f908393003c7c641c7801e29620e0c00f15a506fe0078b46837b003c79d41b9801e326a0d9c00f1ba906c60078ab88353003c62e41a7801e327a0d1c00f1b05067e0078f8a8337003c5f14199801e3a520cbc00f1ea506560078ee0831f003c7c9418d801e36120c3c00f1e2506160078f0c8307003c7be4181801e325a0bdc00f1f1105e60078bde82e7003c6af416d801e36020b4c00f1b0d059e0078d7e82cb003c5c34161801e30720a5c00f1b1104de0078aba826b003c6be4131801e3e1a094c00f17c9049e0078f7e8247003c787411d801e376a08dc00f161d04560078d3e8227003c6da4111801e3772087c00f1bbd04360078dac8203003c6ec40ff801e375a07dc00f172d03de0078dca81eb003c6df40f1801e3c42077c00f17c103a60078f7281cb003c7c140e1801e38ea06ec00f1699036e0078bbc81b3003c76d40d7801e3b3206ac00f1db9034e0078ede8197003c77240c9801e3b8a063c00f1ea903160078f508187003c64140bb801e3d32059c00f167102b60078f56813b003c7464099801e2f72046c00f17b5022e0078e908113003c7384081801e3a6203cc00f176101d60078d5280e3003c6254067801e3a5a032c00f18dd013e0078d20809b01240bc8e16806b003c7bd800f006a38ea020c05b011e0214221804d0afa07ac67a81231fb500d60a88025801e3262011c00f1ef500660c9876f0195005e158804101ad004e13e814508c2016c0ad84c50376060c00987a1086e45142c8824306662102007c00f004a006400e8017006a008c0308459009d018623186c90b1a016c22188070072023c805914f01c206140f6902321d20222027c455004a115c0078019003a005c00180af021632ba012c457002e000c0c34023802e003c23186c90b1a110c00180e48033116400c401f88fa04a200cc019003e003c05289b1002e000c53280d8803f032400cc00f05a2005c01c802308a232ac11180190886016c86d81fd0f5202142318a75100e10bc531847f0afa0384811865b0fee217c360832506b20edc00f851b03e613a414380ff01b5008e00b8003001e078400cc01902b608aa00cc00f002e000c011808b009e006451480a502ae26c40a2824d004a3ccc6898ecf000e3732012c4571e8a37446bc8ed300c2346200cc019002d008e00b804f02a200660018064802f005c0128022802f019c0118019001e01c400e80390886016c86d87a9010a005c0268d6f015e05147ed808f00ea0452011c04f00463da2038c00f00f243c4012807080f3003c00c808d02b6008c03c804f010102360078023003201e4027808d0052) (ReplayFast.packedGroup 6 0x4740b5836f1272240c49984a30a1224d200cc90d120e128c48440178c0a297c169875d18a603e40be849b002e2b5200ac0610199003685d8ff880172d7c0cf400788b6049a002c09d004e001401f8095001600342e1800700360a9c00f80150346040c01280190042008a012c09b052a219c2c180bd00fe01f415c81f5122e244c7e382cb12410086081853b15e603147f98001023a1d240a1806d0141007e058811700d238cc15c8872800f009c00280b5000e008a00ac035042d0016002800b001a170c057801b054e007c0778039006e2b240128023034600b4081802b00420ae44398053028e00543a4873f012e092c0e782530b0632ac52d811b1aad00860d18103005a002c2e1802919e2163c010804b002a27243a4847b0e7e01b485a809704ca0432015cac9004a002c006801b000a0a9c00f80af0b8603bc01b8023007200ac233802f057200c40a3817f15262222018c0af037a0f8c13488bd115e0574200883d0532132c18480eb20c500be3ef802900de0a0c35180dd00b100a600585c3024200a40de401f80360a9c005800d015e170c304801f118a00bc90582bd066a0c9408c402f90fe040c0d140278036009c04a8035004605540de83e3054e14ec60a80a2804f009c00d85c3001600340578005159200940778037005e06f404c8028805f0564011402b9eee2052014c269018a00047f9802f1fad009e0a68095003600d4011853b054e04f40aa81bd07c6116c60a8110803f170c757401d89b2117401840159fe6030487b4005801a038400f801d006a041c031800b001a02c42e18005002a026c022858320c601940af82a7009a0ae40b080df10e500560838029000a041c031800b001a02c402481850112019423a802b007e38cc07a90a3027a02a2002c06300160034058803b004e385c3a4874b0e9a1e0410087712146001401289b1002a09340de8fe907c61e5c13e80d88077041c01380298106036c038813d08ea043200ec107003e0074014803589b203ca00ec439003900a6083806300160034058801f0b8618247578025007621fc09e8116804f002c0598184803f00340709231004e002c083802921463a741bd873305420a9c0e6816b0e7e03d40a3801f08be02246678186805310e40838109003b219c00d80db0001006e078800b801600f402282d10036010c0e380470069006e005801b013a041c00e82ad08be3a7421c8867033d0076069800b023e00d2005c0010052006c005809d00b6007402e81071b7205ac04380cf24a6358a02ec0290036002c02d801d009205046b1805f028e3b1a014c01b001600a402dc779000100a600e80291dd1007600e809d0016041c00d80270086025400680ab007a016c08b806b028e01741d3837b10f205ac22281112012040202ec05d023a266c0d1406b822e02540558107004e437402e90a310f21ccc222873f003e022c804819880bb029c0cf900901c9016e2e8805b087211141d3837b20120504547403b820e00ec011405b8ba210e41bd816b02820442021c063001600a400d802301ba03f4084400b801600f6918801a801700f400d85c301de0004069908b08be1cac0cf800b0e9e43cc062403d803602742e18001005e00d413c80ef0016031401e8159028206f408e826f1fae3fea01ec1a30206431408e8147037a015c137805d061601e44e188b0806b042400d402988ba006a005c2d10f52110c02d808508fe06bc87386910015007e1a681bc803b117c00dc035013a041c04982d1004a0074433843908ea006c2c19063051e419409d813d01c612040e090d105e2425a00dc093004a0074433803500c6111404e80290a761364831847b0872160c08f828f21ba00fc02485c3007a26340a1807b037a01dc0da801b003e0ab404f87490e9a1e443c0877109ba08ec1cb8796803f05cc06a873b08c21cdc21b879b0916007a014c025013a001c049801d10ce10e4831811f006a0274083804901b20ab404f874b04021cec0358167042a038c868401d806a027408380250052007429d80430146041c29d80430092018c000802b0152428c21c914f03460474069847b01a2050c0de40a98e661cc40368fd5013e0ab405f8173028602864cb81bc805300d404e80250126041c01480230a76010c05080a3827a0472050c035013a024c012828f0052008c083853b20ca018c0068117000202840c886850146068a050c5c30c0e0b8c2ae80a1163a248c33e840b12ba17244ac40a38a76041c024847d0eb213741ef87c90f9a3f54100809f23fa075a04ec00d01c1024e0cf845b003900f6083803b8a76010c08e4035803a03bc01290f1016900c60ee81b8803b03cc011400d801a117401a80a9003a04b401d80a3013600f455f814f052a04e40d581a5033a292c0de8049001a02a401885c302420ae40e6809f0e9201b43c080930a4626f44f6892312f20e24082817503a62bdc69d409382da2b0c080403b825a00d40128149001a00c404e80930a4607342e182b9003a0744116899d035a007411681d1007604e40d081d312c9024e0458123012605b204ec0a9050a0074006803109520272096c12d006b02a48338024801b062401a8095001904862ce827f14fa333c0dd909f07a604ca04ec0e5034604fc08e403b94aa227a018c0a3029e028c0a4813702a602a40c480a3012a))) (q (q (ReplayFast.packedGroup 5 0x14ec22d821b022100661f180ff017605ac7fd874b0e9a1c9c3b887d9046e064a00bc00b02aa003a008c00b027a003e006801d026900360058001001a055c23284c50f0e050416080af001e00441f48159080e0a7402888b4802300440c7400d89b205040ab8001058202bc006400f94be1d7407c82c1015e1d740ac817d037a36a41ec83d5001e0f8c38287ca8023117c0d3400d801a14bc073400d82fe2a4c0008005112a156c04886cf152605fc44a870d0e161c4c38088971132223c44d862b07c60f84260400b8346067c5af814d0016045c0818001058202c4406800d098a119489c8787136205140ad80bf037a0a8c1f1887310ee17746d4876521bd00360a6800b022e040c00082c101620514549817f10dd002e0cf800d0002002c008808f03da44e423284c5006610e48058413028a0e7423f83c905a21612008c001001a002c00b8103018a015485f80e4801710e416080af0016131423280390216104c3c3851508be030c0d481a704aa0062005c2c1015e10e408180390216104c1a4800b002205bc246889301da21ea00cc2a311b1003608180012442023c00c84c508ca1e1c00a81450036044c06b816b089200342a380ca80371314232878704aa0a8c062844920ba20043a78665232215ac0464019802e039451880c4802f023c00a401188be0602005c45f01850006078800b0002004400b8157000a04a40b482ab0d11005e00280a500661ca4514815702b60514801824d00ce03240b481bd021e0dbc0db8103016e41b2008c001001304240028cbe8003002c0a68157001605341688009014a056c0de8033200605145148729011e299402b801702fe2a4c00881030032482c69180010036007c4ad914f025e159c0398026803f181427584ef12ae0bec38f8de507f620b449d8439018a0494072401b8202043407b830b091a25f2000ca9302fe156c00d80210a8e25fc185800080370404086852f061625fa008c173031a01d408a801102d900660ad81bd00362404012895b135a04bc1c084971206007c00c83870e122412012c60509d613bc17d901d003d005e39480a502b6015c019900314ca0514514808f098a11940f69139002e0f2427283810b3e0e74685895b0fd604bc27881a3020600949058073038a009e05c8ec0804b06f408e816b003e380c6fb850d129a253c01086d70da224f2010c14b015a020456f80ca803f2404487838f120500260a6800b0012051400f90dd0081007e0bc816d0556040200dc55b121614bc2a3817a8013002c01f815b037a01a408b82d1011e131423281ed0f0e05141e48381017e2664417895b088a002468587eb09e2) (ReplayFast.packedGroup 2 0x2dc7e0819302521db43b5806d04be3f548f880c91ff2019c00980c680230514004400f801e001400580070395003e0ad800980160022006c16b0315002e0058001001a004400b81bd001e04f401180150ed63f5422d819b21c2044200ac53b073604ac07d4011801a00040088017037a058c04780150032)) (q (ReplayFast.packedGroup 1 0x532000c0e10002001600281c88003000c002800b0396001c0048001001e06f4002800b03960044087800d02ae05a2006c005001a04c40b583e30206) (ReplayFast.packedGroup 0 0x13c07480050006067c5af800102a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26383 : (runProg 6 (evenMask 217) (s26383,get4 s26383 0) p26383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h78 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s26383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z5634,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1653,(R Z6892 u71 71),Z1653,Z1653⟩,⟨Z2887,Z7406,Z2887,Z2887⟩⟩,⟨⟨Z187,(R Z4748 u8 8),Z187,Z187⟩,⟨Z1129,Z6082,Z1129,Z1129⟩,⟨(R u98 Z2152 98),Z6990,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z3150 121),Z7519,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z576,Z4924,Z576,Z576⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6385 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2409,(R (R Z7110 u71 71) u104 104),Z2409,Z2409⟩,⟨Z3298,Z7654,Z3298,Z3298⟩⟩,⟨⟨Z773,Z5247,Z773,Z773⟩,⟨Z1498,Z6750,Z1498,Z1498⟩,⟨Z2585,(R Z7267 u104 104),Z2585,Z2585⟩,⟨Z3519,(R Z7807 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4022 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,Z5751,Z1026,Z1026⟩,⟨(R (R Z1791 u33 33) u39 39),Z6912,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u121 Z2939 121),Z7432,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z4786 u8 8),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1148,(R Z6128 u71 71),Z1148,Z1148⟩,⟨Z2224,(R Z7016 u108 108),Z2224,Z2224⟩,⟨Z3202,(R (R Z7553 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨Z618,Z4968,Z618,Z618⟩,⟨(R u27 Z1377 27),Z6470,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2435,(R (R (R (R Z7148 u52 52) u71 71) u104 104) u116 116),Z2435,Z2435⟩,⟨Z3317,Z7675,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z807 78),Z5348,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u78 Z1529 78),Z6780,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u101 Z2740 101),Z7296,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3613,(R Z7826 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4250,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1069,Z5870,Z1069,Z1069⟩,⟨Z1836,Z6943,Z1836,Z1836⟩,⟨(R u121 Z2979 121),(R Z7468 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4820 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,Z6210,Z1201,Z1201⟩,⟨Z2243,(R (R Z7033 u52 52) u116 116),Z2243,Z2243⟩,⟨Z3251,Z7577,Z3251,Z3251⟩⟩,⟨⟨(R u78 Z704 78),Z5013,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1394,Z6590,Z1394,Z1394⟩,⟨Z2451,Z7182,Z2451,Z2451⟩,⟨Z3375,Z7721,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z872 65),Z5431,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1558 27),Z6812,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2805 u102 102),Z7337,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3696⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4666,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1105,(R (R Z6014 u52 52) u116 116),Z1105,Z1105⟩,⟨(R u101 Z1995 101),Z6965,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7486,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z501,(R Z4856 u8 8),Z501,Z501⟩,⟨Z1236,Z6294,Z1236,Z1236⟩,⟨(R u78 Z2359 78),(R (R Z7074 u71 71) u104 104),(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨Z3273,(R Z7609 u104 104),Z3273,Z3273⟩⟩,⟨⟨(R u78 Z720 78),Z5054,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u91 Z1427 91),(R (R Z6658 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),Z7221,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3443,Z7784,Z3443,Z3443⟩⟩,⟨⟨Z916,Z5492,Z916,Z916⟩,⟨Z1614,(R (R (R Z6859 u52 52) u104 104) u116 116),Z1614,Z1614⟩,⟨Z2850,(R Z7376 u104 104),Z2850,Z2850⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),Z5661,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,(R Z6896 u71 71),Z1657,Z1657⟩,⟨(R (R Z2908 u104 104) u116 116),Z7411,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z191,(R Z4770 u8 8),Z191,Z191⟩,⟨Z1133,Z6090,Z1133,Z1133⟩,⟨(R Z2166 u108 108),Z7004,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3174,(R (R Z7535 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨Z588,Z4929,Z588,Z588⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6390,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2415,(R (R (R Z7114 u52 52) u71 71) u116 116),Z2415,Z2415⟩,⟨Z3303,Z7658,Z3303,Z3303⟩⟩,⟨⟨Z777,Z5297,Z777,Z777⟩,⟨Z1502,Z6758,Z1502,Z1502⟩,⟨Z2594,(R Z7271 u104 104),Z2594,Z2594⟩,⟨Z3525,(R Z7811 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4046 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1036,Z5771,Z1036,Z1036⟩,⟨Z1800,Z6923,Z1800,Z1800⟩,⟨(R u121 Z2945 121),(R (R Z7440 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z396,(R Z4795 u8 8),Z396,Z396⟩,⟨Z1160,(R Z6146 u71 71),Z1160,Z1160⟩,⟨Z2229,(R Z7020 u108 108),Z2229,Z2229⟩,⟨Z3208,Z7558,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z4981,(R (R (R Z643 u5 5) u14 14) u45 45),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1381 91),Z6490,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2439,(R (R Z7153 u71 71) u108 108),Z2439,Z2439⟩,⟨Z3325,Z7681,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z816 78),Z5382,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u78 Z1536 78),Z6788,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2753,Z7304,Z2753,Z2753⟩,⟨Z3619,(R (R Z7833 u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4314,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1093,(R Z5958 u71 71),Z1093,Z1093⟩,⟨(R u101 Z1896 101),Z6950,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2998,(R Z7473 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z475,(R Z4824 u8 8),Z475,Z475⟩,⟨Z1208,Z6234,Z1208,Z1208⟩,⟨(R u101 Z2310 101),(R Z7047 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3260,Z7585,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z708 78),Z5022,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u27 Z1398 27),(R Z6612 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2455,Z7196,Z2455,Z2455⟩,⟨Z3384,(R (R Z7729 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z894,Z5441,Z894,Z894⟩,⟨(R u27 Z1572 27),(R Z6821 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2824,Z7347,Z2824,Z2824⟩,Z3742⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4722,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1109,Z6034,Z1109,Z1109⟩,⟨(R (R Z2036 u8 8) u39 39),Z6969,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7495,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4882 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1241,Z6314,Z1241,Z1241⟩,⟨Z2367,(R Z7079 u71 71),Z2367,Z2367⟩,⟨Z3277,(R (R Z7619 u52 52) u116 116),Z3277,Z3277⟩⟩,⟨⟨Z724,Z5205,Z724,Z724⟩,⟨Z1446,(R (R Z6727 u52 52) u116 116),Z1446,Z1446⟩,⟨(R u121 Z2525 121),Z7232,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3465,(R (R Z7792 u52 52) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z924,Z5505,Z924,Z924⟩,⟨Z1626,(R Z6866 u108 108),Z1626,Z1626⟩,⟨Z2856,(R Z7380 u108 108),Z2856,Z2856⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3986 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),Z5734,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6901,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u57 Z2929 57),Z7418,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4774 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1138,Z6100,Z1138,Z1138⟩,⟨Z2195,Z7008,Z2195,Z2195⟩,⟨Z3192,(R Z7541 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z603,Z4937,Z603,Z603⟩,⟨Z1347,Z6426,Z1347,Z1347⟩,⟨Z2424,(R (R Z7137 u71 71) u104 104),Z2424,Z2424⟩,⟨Z3309,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3309,Z3309⟩⟩,⟨⟨Z796,Z5315,Z796,Z796⟩,⟨Z1509,Z6765,Z1509,Z1509⟩,⟨(R Z2642 u116 116),Z7278,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3550,(R Z7815 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4198,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u116 116),Z5820,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1813 u97 97),Z6930,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u57 Z2950 57),Z7458,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4800 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1183,Z6174,Z1183,Z1183⟩,⟨Z2233,Z7025,Z2233,Z2233⟩,⟨Z3219,Z7564,Z3219,Z3219⟩⟩,⟨⟨(R u78 Z651 78),Z4991,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u91 Z1385 91),Z6510,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2443,(R Z7161 u71 71),Z2443,Z2443⟩,⟨Z3351,Z7685,Z3351,Z3351⟩⟩,⟨⟨Z823,Z5394,Z823,Z823⟩,⟨(R u78 Z1540 78),(R Z6798 u104 104),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2786,(R (R Z7316 u52 52) u116 116),Z2786,Z2786⟩,⟨Z3645,(R (R Z7838 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4470,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1097,Z5978,Z1097,Z1097⟩,⟨(R u101 Z1903 101),Z6954,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7477,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4834 u8 8),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1222 u8 8),(R Z6262 u104 104),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2317 101),(R (R Z7060 u71 71) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3265,(R (R Z7601 u52 52) u116 116),Z3265,Z3265⟩⟩,⟨⟨(R u78 Z712 78),Z5029,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u27 Z1403 27),(R Z6624 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2471,Z7203,Z2471,Z2471⟩,⟨Z3390,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z906,Z5457,Z906,Z906⟩,⟨(R u91 Z1586 91),Z6833,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2834,Z7367,Z2834,Z2834⟩,Z3753⟩⟩,⟨⟨⟨Z174,(R Z4735 u8 8),Z174,Z174⟩,⟨Z1115,Z6046,Z1115,Z1115⟩,⟨(R u121 Z2100 121),Z6976,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3132 121),(R Z7504 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4887 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1246,(R (R Z6336 u52 52) u116 116),Z1246,Z1246⟩,⟨(R Z2376 u102 102),(R (R (R Z7091 u52 52) u71 71) u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3281,(R (R Z7628 u52 52) u116 116),Z3281,Z3281⟩⟩,⟨⟨Z735,Z5211,Z735,Z735⟩,⟨Z1457,(R (R Z6740 u71 71) u104 104),Z1457,Z1457⟩,⟨Z2541,Z7242,Z2541,Z2541⟩,⟨Z3472,(R (R Z7798 u104 104) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z928,Z5587,Z928,Z928⟩,⟨Z1641,Z6871,Z1641,Z1641⟩,⟨Z2862,(R (R Z7388 u52 52) u116 116),Z2862,Z2862⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z5747,Z1001,Z1001⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6906,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u121 Z2933 121),(R Z7426 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4782 u8 8),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1142,(R Z6114 u71 71),Z1142,Z1142⟩,⟨(R Z2219 u108 108),(R (R (R Z7012 u52 52) u104 104) u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3198,(R Z7545 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z614 u108 108),Z4953,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1355,Z6458,Z1355,Z1355⟩,⟨Z2431,(R Z7142 u71 71),Z2431,Z2431⟩,⟨Z3313,(R Z7670 u108 108),Z3313,Z3313⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z5327,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1518,(R Z6772 u108 108),Z1518,Z1518⟩,⟨(R u101 Z2732 101),(R (R Z7283 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3575,(R Z7820 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4218,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1063 u5 5),Z5850,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1818,(R Z6938 u104 104),Z1818,Z1818⟩,⟨(R u121 Z2975 121),(R Z7463 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4813 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1197 u71 71),(R Z6202 u104 104),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z2239,Z7029,Z2239,Z2239⟩,⟨Z3236,(R Z7571 u108 108),Z3236,Z3236⟩⟩,⟨⟨(R u78 Z699 78),Z4999,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1390 91),(R Z6572 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2447,(R (R (R Z7169 u52 52) u71 71) u116 116),Z2447,Z2447⟩,⟨Z3357,Z7703,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z859 65),Z5402,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u78 Z1545 78),Z6804,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2800 u102 102),(R (R Z7328 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3690,(R (R Z7844 u52 52) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4546,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R Z6000 u104 104),Z1101,Z1101⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6960,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7482,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4847 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1230,Z6274,Z1230,Z1230⟩,⟨Z2329,(R Z7068 u71 71),Z2329,Z2329⟩,⟨Z3269,(R (R Z7605 u104 104) u108 108),Z3269,Z3269⟩⟩,⟨⟨(R u78 Z716 78),Z5037,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u91 Z1423 91),(R Z6636 u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2485 u104 104),Z7212,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3417,(R Z7776 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z910,Z5477,Z910,Z910⟩,⟨(R u91 Z1596 91),(R (R Z6852 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2841,(R Z7372 u104 104),Z2841,Z2841⟩,Z3760⟩⟩,⟨⟨⟨Z182,(R Z4741 u8 8),Z182,Z182⟩,⟨Z1125,Z6058,Z1125,Z1125⟩,⟨(R Z2112 u97 97),Z6981,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z3142 121),Z7509,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4900 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1251,(R Z6370 u104 104),Z1251,Z1251⟩,⟨Z2392,(R (R Z7099 u71 71) u104 104),Z2392,Z2392⟩,⟨Z3291,Z7640,Z3291,Z3291⟩⟩,⟨⟨Z757,Z5228,Z757,Z757⟩,⟨Z1489,(R Z6745 u71 71),Z1489,Z1489⟩,⟨(R u98 Z2573 98),Z7262,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3491,(R Z7803 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z933,Z5601,Z933,Z933⟩,⟨Z1648,(R (R Z6880 u52 52) u116 116),Z1648,Z1648⟩,⟨Z2869,Z7399,Z2869,Z2869⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z5636,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,(R (R Z6893 u71 71) u104 104),Z1654,Z1654⟩,⟨Z2889,(R (R Z7407 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z188,(R Z4750 u8 8),Z188,Z188⟩,⟨Z1130,Z6084,Z1130,Z1130⟩,⟨(R u98 Z2160 98),(R Z7001 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z3155,Z7520,Z3155,Z3155⟩⟩,⟨⟨Z578,Z4925,Z578,Z578⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6386 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2411,(R (R Z7111 u71 71) u108 108),Z2411,Z2411⟩,⟨Z3299,Z7655,Z3299,Z3299⟩⟩,⟨⟨(R Z774 u71 71),Z5257,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1499,Z6751,Z1499,Z1499⟩,⟨(R u98 Z2586 98),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3521,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4034 u8 8),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1027,Z5752,Z1027,Z1027⟩,⟨Z1796,(R (R Z6913 u52 52) u116 116),Z1796,Z1796⟩,⟨(R u121 Z2940 121),Z7433,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z390,(R Z4787 u8 8),Z390,Z390⟩,⟨Z1151,(R (R Z6138 u71 71) u104 104),Z1151,Z1151⟩,⟨Z2226,(R Z7017 u108 108),Z2226,Z2226⟩,⟨Z3204,Z7554,Z3204,Z3204⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4972,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1378 91),Z6474,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2436,(R (R Z7149 u71 71) u104 104),Z2436,Z2436⟩,⟨Z3319,Z7677,Z3319,Z3319⟩⟩,⟨⟨Z811,Z5356,Z811,Z811⟩,⟨Z1530,Z6781,Z1530,Z1530⟩,⟨(R u101 Z2742 101),(R Z7300 u108 108),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3614,(R (R (R Z7827 u52 52) u108 108) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4254,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1089,Z5871,Z1089,Z1089⟩,⟨(R u98 Z1848 98),Z6944,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2980 121),(R Z7469 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z455,(R Z4821 u8 8),Z455,Z455⟩,⟨Z1202,(R (R Z6218 u52 52) u116 116),Z1202,Z1202⟩,⟨Z2245,Z7034,Z2245,Z2245⟩,⟨Z3257,Z7579,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z705 78),Z5014,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u27 Z1395 27),(R (R Z6602 u104 104) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2452,Z7188,Z2452,Z2452⟩,⟨Z3376,(R (R Z7723 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z875 65),Z5432,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u27 Z1559 27),(R (R Z6814 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2806,Z7338,Z2806,Z2806⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4670,Z141,Z141⟩,⟨Z1106,(R (R Z6016 u52 52) u116 116),Z1106,Z1106⟩,⟨(R u101 Z1996 101),Z6966,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z3100 u116 116),Z7488,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4857 u8 8),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1237,Z6298,Z1237,Z1237⟩,⟨Z2361,(R (R Z7075 u71 71) u108 108),Z2361,Z2361⟩,⟨Z3274,(R Z7610 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u78 Z721 78),Z5055,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u91 Z1428 91),(R (R Z6660 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),(R (R Z7223 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3445,Z7785,Z3445,Z3445⟩⟩,⟨⟨Z920,Z5493,Z920,Z920⟩,⟨Z1620,(R Z6860 u104 104),Z1620,Z1620⟩,⟨Z2853,(R Z7377 u108 108),Z2853,Z2853⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z5689,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1658,(R (R (R Z6897 u52 52) u71 71) u116 116),Z1658,Z1658⟩,⟨(R (R Z2910 u104 104) u116 116),Z7412,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z192,(R Z4771 u8 8),Z192,Z192⟩,⟨Z1134,Z6094,Z1134,Z1134⟩,⟨Z2170,(R (R Z7005 u52 52) u116 116),Z2170,Z2170⟩,⟨Z3180,Z7537,Z3180,Z3180⟩⟩,⟨⟨Z592,Z4930,Z592,Z592⟩,⟨Z1324,Z6402,Z1324,Z1324⟩,⟨Z2416,(R Z7117 u71 71),Z2416,Z2416⟩,⟨Z3304,(R (R Z7660 u104 104) u108 108),Z3304,Z3304⟩⟩,⟨⟨Z783,Z5312,Z783,Z783⟩,⟨Z1504,(R (R Z6760 u52 52) u116 116),Z1504,Z1504⟩,⟨(R Z2618 u52 52),(R Z7272 u108 108),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3545,(R (R (R Z7812 u52 52) u104 104) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u116 116),Z5789,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1801,(R Z6924 u104 104),Z1801,Z1801⟩,⟨(R u57 Z2947 57),Z7442,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z4796 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1162,(R (R (R Z6154 u52 52) u71 71) u116 116),Z1162,Z1162⟩,⟨Z2230,Z7022,Z2230,Z2230⟩,⟨Z3209,(R (R Z7561 u52 52) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4982,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1382 91),Z6491,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2440,(R (R (R (R Z7154 u52 52) u71 71) u108 108) u116 116),Z2440,Z2440⟩,⟨Z3326,(R (R Z7682 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z817 78),Z5383,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1537,(R (R Z6789 u52 52) u116 116),Z1537,Z1537⟩,⟨Z2768,Z7311,Z2768,Z2768⟩,⟨Z3620,Z7834,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4322,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1094,Z5962,Z1094,Z1094⟩,⟨(R u101 Z1897 101),(R Z6951 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7474,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4826 u8 8),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1212,Z6238,Z1212,Z1212⟩,⟨(R u101 Z2311 101),(R (R (R Z7049 u52 52) u71 71) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3262,Z7586,Z3262,Z3262⟩⟩,⟨⟨(R u78 Z709 78),Z5026,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u27 Z1399 27),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2458,Z7197,Z2458,Z2458⟩,⟨Z3385,(R (R Z7769 u104 104) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z898,Z5443,Z898,Z898⟩,⟨(R u91 Z1580 91),Z6823,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7362 u104 104),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,Z3743⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4726,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1110,Z6035,Z1110,Z1110⟩,⟨(R u57 Z2067 57),Z6970,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3106 57),(R (R Z7497 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4883 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1242,(R Z6320 u104 104),Z1242,Z1242⟩,⟨(R u78 Z2368 78),(R Z7086 u71 71),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨Z3278,Z7620,Z3278,Z3278⟩⟩,⟨⟨Z726,Z5206,Z726,Z726⟩,⟨Z1447,(R Z6731 u71 71),Z1447,Z1447⟩,⟨(R u121 Z2529 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3469,(R (R Z7793 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z925,Z5507,Z925,Z925⟩,⟨Z1628,(R Z6867 u108 108),Z1628,Z1628⟩,⟨Z2857,Z7383,Z2857,Z2857⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z5735,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6902,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u121 Z2930 121),(R (R Z7419 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R Z4776 u8 8),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1139,(R Z6106 u71 71),Z1139,Z1139⟩,⟨Z2207,(R (R Z7009 u104 104) u108 108),Z2207,Z2207⟩,⟨Z3193,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z608,Z4938,Z608,Z608⟩,⟨Z1350,(R (R Z6434 u52 52) u116 116),Z1350,Z1350⟩,⟨Z2427,(R (R Z7138 u71 71) u108 108),Z2427,Z2427⟩,⟨Z3310,(R Z7664 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5320,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1511,Z6768,Z1511,Z1511⟩,⟨(R Z2644 u116 116),(R (R Z7279 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3564,(R Z7816 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u116 116),Z5847,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1814 u97 97),Z6932,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u57 Z2956 57),Z7460,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4801 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1187,Z6176,Z1187,Z1187⟩,⟨Z2234,Z7026,Z2234,Z2234⟩,⟨Z3232,Z7567,Z3232,Z3232⟩⟩,⟨⟨(R u78 Z654 78),Z4993,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u91 Z1387 91),(R (R Z6518 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2444,(R (R (R Z7163 u52 52) u71 71) u116 116),Z2444,Z2444⟩,⟨Z3352,(R Z7698 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z828,Z5399,Z828,Z828⟩,⟨Z1541,Z6801,Z1541,Z1541⟩,⟨Z2792,Z7317,Z2792,Z2792⟩,⟨Z3647,(R (R Z7839 u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4526,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,Z5982,Z1098,Z1098⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z6955 u52 52) u116 116),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7478,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4836 u8 8),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1224 u8 8),(R Z6264 u104 104),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2320 101),(R (R Z7061 u71 71) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3266,Z7602,Z3266,Z3266⟩⟩,⟨⟨(R u78 Z713 78),Z5033,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u27 Z1404 27),(R Z6628 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2477,(R Z7207 u104 104),Z2477,Z2477⟩,⟨Z3412,(R Z7773 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z907,Z5460,Z907,Z907⟩,⟨(R u91 Z1590 91),(R (R Z6835 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2837,Z7368,Z2837,Z2837⟩,Z3754⟩⟩,⟨⟨⟨Z176,(R Z4737 u8 8),Z176,Z176⟩,⟨Z1122,Z6050,Z1122,Z1122⟩,⟨(R u121 Z2102 121),Z6977,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3136 121),(R Z7505 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4888 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1247,Z6338,Z1247,Z1247⟩,⟨Z2382,(R Z7092 u71 71),Z2382,Z2382⟩,⟨Z3282,(R (R Z7629 u52 52) u116 116),Z3282,Z3282⟩⟩,⟨⟨Z738,Z5215,Z738,Z738⟩,⟨Z1467,(R (R Z6741 u71 71) u108 108),Z1467,Z1467⟩,⟨(R (R Z2562 u34 34) u52 52),(R Z7257 u104 104),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3475,(R (R (R (R Z7799 u52 52) u104 104) u108 108) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z930,Z5591,Z930,Z930⟩,⟨Z1643,(R (R Z6874 u52 52) u116 116),Z1643,Z1643⟩,⟨Z2863,(R (R Z7392 u52 52) u116 116),Z2863,Z2863⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1013 u52 52),Z5748,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1765,Z6908,Z1765,Z1765⟩,⟨(R u121 Z2934 121),Z7429,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4783 u8 8),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1143,(R Z6118 u71 71),Z1143,Z1143⟩,⟨(R Z2220 u108 108),(R Z7013 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3199,(R Z7546 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R Z615 u108 108),Z4954,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1356,(R Z6464 u104 104),Z1356,Z1356⟩,⟨Z2432,(R Z7143 u71 71),Z2432,Z2432⟩,⟨Z3314,(R Z7671 u108 108),Z3314,Z3314⟩⟩,⟨⟨(R u78 Z804 78),Z5328,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1521 u14 14),Z6773,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u101 Z2734 101),(R (R Z7287 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3578,(R Z7822 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5851,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1823,(R Z6939 u108 108),Z1823,Z1823⟩,⟨(R u121 Z2976 121),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4814 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1198 u71 71),(R Z6204 u104 104),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2240,Z7030,Z2240,Z2240⟩,⟨Z3240,Z7572,Z3240,Z3240⟩⟩,⟨⟨(R u78 Z701 78),Z5000,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1391 91),Z6578,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2448,Z7175,Z2448,Z2448⟩,⟨Z3359,(R (R (R Z7708 u52 52) u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z862 65),Z5416,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1548,Z6809,Z1548,Z1548⟩,⟨(R Z2802 u102 102),Z7332,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3691,(R (R Z7849 u52 52) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,(R Z6002 u108 108),Z1102,Z1102⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6962,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R Z3074 u52 52),(R (R Z7483 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z495,(R Z4851 u8 8),Z495,Z495⟩,⟨Z1232,(R (R Z6278 u52 52) u116 116),Z1232,Z1232⟩,⟨Z2341,(R Z7069 u71 71),Z2341,Z2341⟩,⟨Z3270,(R Z7606 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u78 Z717 78),Z5039,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u91 Z1424 91),(R (R (R Z6638 u52 52) u108 108) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7213,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3418,(R (R (R Z7778 u52 52) u108 108) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z911,Z5484,Z911,Z911⟩,⟨(R u91 Z1597 91),(R (R Z6856 u104 104) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2842,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2842,Z2842⟩,Z3763⟩⟩,⟨⟨⟨Z184,(R Z4743 u8 8),Z184,Z184⟩,⟨Z1126,(R Z6074 u108 108),Z1126,Z1126⟩,⟨Z2117,Z6983,Z2117,Z2117⟩,⟨(R u121 Z3143 121),Z7513,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4901 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1252,(R Z6372 u104 104),Z1252,Z1252⟩,⟨Z2401,(R Z7101 u71 71),Z2401,Z2401⟩,⟨Z3293,Z7642,Z3293,Z3293⟩⟩,⟨⟨Z760,Z5236,Z760,Z760⟩,⟨Z1494,(R Z6746 u71 71),Z1494,Z1494⟩,⟨Z2574,Z7263,Z2574,Z2574⟩,⟨Z3495,(R (R (R Z7804 u52 52) u104 104) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z934,Z5604,Z934,Z934⟩,⟨Z1650,Z6881,Z1650,Z1650⟩,⟨Z2874,Z7400,Z2874,Z2874⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z5656,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1655,(R (R Z6894 u71 71) u108 108),Z1655,Z1655⟩,⟨Z2894,Z7408,Z2894,Z2894⟩⟩,⟨⟨Z189,(R Z4768 u8 8),Z189,Z189⟩,⟨Z1131,(R (R Z6086 u52 52) u116 116),Z1131,Z1131⟩,⟨(R u98 Z2161 98),(R Z7002 u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z3158,(R Z7531 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z580,Z4926,Z580,Z580⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6387 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2412,(R Z7112 u71 71),Z2412,Z2412⟩,⟨Z3300,(R (R Z7656 u52 52) u116 116),Z3300,Z3300⟩⟩,⟨⟨(R Z775 u71 71),Z5261,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1500,Z6753,Z1500,Z1500⟩,⟨(R u98 Z2587 98),(R Z7269 u104 104),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3522,(R Z7809 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,(R Z4038 u8 8),Z35,Z35⟩,⟨Z1029,Z5761,Z1029,Z1029⟩,⟨Z1797,Z6915,Z1797,Z1797⟩,⟨(R u121 Z2941 121),(R Z7437 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z391,(R Z4788 u8 8),Z391,Z391⟩,⟨Z1152,(R (R Z6142 u71 71) u108 108),Z1152,Z1152⟩,⟨Z2227,(R (R (R Z7018 u52 52) u108 108) u116 116),Z2227,Z2227⟩,⟨Z3206,Z7555,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z4979,(R (R (R Z640 u5 5) u14 14) u45 45),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1379 91),(R (R Z6478 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2437,(R (R Z7150 u71 71) u104 104),Z2437,Z2437⟩,⟨Z3321,(R (R Z7678 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z814 78),Z5366,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1533,Z6782,Z1533,Z1533⟩,⟨(R u101 Z2745 101),Z7302,(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3615,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4258,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1091,Z5872,Z1091,Z1091⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6945,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2981 121),(R (R (R Z7470 u52 52) u108 108) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z459,(R Z4822 u8 8),Z459,Z459⟩,⟨Z1205,Z6222,Z1205,Z1205⟩,⟨(R u101 Z2304 101),(R Z7041 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3258,Z7582,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z706 78),Z5018,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u27 Z1396 27),(R (R Z6604 u104 104) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2453,(R Z7194 u104 104),Z2453,Z2453⟩,⟨Z3378,(R (R Z7727 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z878,Z5436,Z878,Z878⟩,⟨(R u27 Z1560 27),Z6815,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2813,(R (R Z7339 u52 52) u116 116),Z2813,Z2813⟩,Z3722⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4710,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1107,Z6018,Z1107,Z1107⟩,⟨(R u101 Z1998 101),(R (R Z6967 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z3101 u108 108),Z7492,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z509,(R Z4858 u8 8),Z509,Z509⟩,⟨Z1238,Z6302,Z1238,Z1238⟩,⟨(R u78 Z2362 78),(R Z7076 u71 71),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨Z3275,(R Z7611 u104 104),Z3275,Z3275⟩⟩,⟨⟨(R u78 Z722 78),Z5194,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u91 Z1429 91),Z6662,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2519 121),Z7229,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3446,(R (R Z7787 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z921,Z5503,Z921,Z921⟩,⟨Z1621,(R Z6861 u104 104),Z1621,Z1621⟩,⟨Z2854,(R Z7378 u108 108),Z2854,Z2854⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3974 u8 8),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z973 91),Z5691,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1752 98),(R Z6898 u71 71),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7415 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z193,(R Z4772 u8 8),Z193,Z193⟩,⟨Z1136,Z6096,Z1136,Z1136⟩,⟨Z2175,Z7006,Z2175,Z2175⟩,⟨Z3181,(R (R Z7539 u104 104) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z596,Z4934,Z596,Z596⟩,⟨Z1325,(R Z6418 u104 104),Z1325,Z1325⟩,⟨Z2418,(R Z7122 u71 71),Z2418,Z2418⟩,⟨Z3307,(R Z7661 u104 104),Z3307,Z3307⟩⟩,⟨⟨Z784,Z5313,Z784,Z784⟩,⟨Z1505,Z6761,Z1505,Z1505⟩,⟨Z2632,(R (R (R Z7274 u52 52) u108 108) u116 116),Z2632,Z2632⟩,⟨Z3546,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4074,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u116 116),Z5793,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1811,(R (R Z6928 u52 52) u116 116),Z1811,Z1811⟩,⟨(R u57 Z2948 57),(R Z7453 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4797 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1164,(R Z6158 u71 71),Z1164,Z1164⟩,⟨Z2231,(R (R Z7023 u52 52) u116 116),Z2231,Z2231⟩,⟨Z3210,(R (R Z7562 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u78 Z647 78),Z4984,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1383 91),Z6492,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2441,(R (R (R Z7159 u52 52) u71 71) u116 116),Z2441,Z2441⟩,⟨Z3337,(R (R Z7683 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z818 78),Z5387,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u78 Z1538 78),Z6790,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2780,(R Z7312 u104 104),Z2780,Z2780⟩,⟨Z3642,Z7836,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4354,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z5966,Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z6952 u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7475 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4827 u8 8),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1214,Z6242,Z1214,Z1214⟩,⟨(R u101 Z2313 101),(R Z7053 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3263,(R Z7597 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z710 78),Z5027,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u27 Z1400 27),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2464,(R (R Z7198 u52 52) u116 116),Z2464,Z2464⟩,⟨Z3386,(R Z7770 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z904,Z5447,Z904,Z904⟩,⟨(R u91 Z1584 91),(R (R Z6825 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7363 u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,Z3745⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4730,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1111,Z6038,Z1111,Z1111⟩,⟨(R u121 Z2093 121),Z6973,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3112 57),Z7499,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4885 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1244,Z6326,Z1244,Z1244⟩,⟨(R u78 Z2371 78),(R (R Z7087 u71 71) u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨Z3279,Z7621,Z3279,Z3279⟩⟩,⟨⟨Z728,Z5209,Z728,Z728⟩,⟨Z1450,(R Z6733 u71 71),Z1450,Z1450⟩,⟨(R u121 Z2532 121),Z7235,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3470,Z7794,Z3470,Z3470⟩⟩,⟨⟨Z926,Z5535,Z926,Z926⟩,⟨Z1629,Z6869,Z1629,Z1629⟩,⟨Z2858,(R (R Z7384 u52 52) u116 116),Z2858,Z2858⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3994 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5736,Z989,Z989⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6903,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u121 Z2931 121),Z7420,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z247,(R Z4777 u8 8),Z247,Z247⟩,⟨Z1140,(R Z6110 u71 71),Z1140,Z1140⟩,⟨Z2214,(R Z7010 u104 104),Z2214,Z2214⟩,⟨Z3195,(R Z7543 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z612,Z4945,Z612,Z612⟩,⟨Z1353,Z6438,Z1353,Z1353⟩,⟨Z2429,(R Z7139 u71 71),Z2429,Z2429⟩,⟨Z3311,(R Z7667 u108 108),Z3311,Z3311⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5323,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1513,Z6770,Z1513,Z1513⟩,⟨(R Z2645 u116 116),Z7280,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3572,(R Z7818 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4210,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1043,Z5848,Z1043,Z1043⟩,⟨(R Z1815 u97 97),Z6933,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u121 Z2973 121),(R (R Z7461 u104 104) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z406,(R Z4802 u8 8),Z406,Z406⟩,⟨Z1189,Z6182,Z1189,Z1189⟩,⟨Z2235,(R (R Z7027 u52 52) u116 116),Z2235,Z2235⟩,⟨Z3233,Z7569,Z3233,Z3233⟩⟩,⟨⟨Z670,Z4994,Z670,Z670⟩,⟨(R u91 Z1388 91),Z6522,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2445,(R (R (R Z7167 u52 52) u71 71) u116 116),Z2445,Z2445⟩,⟨Z3353,Z7699,Z3353,Z3353⟩⟩,⟨⟨Z830,Z5400,Z830,Z830⟩,⟨(R u78 Z1542 78),(R (R Z6802 u52 52) u116 116),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2794,(R Z7324 u104 104),Z2794,Z2794⟩,⟨Z3651,Z7840,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4538,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1099,Z5986,Z1099,Z1099⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6956,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7479 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z489,(R Z4838 u8 8),Z489,Z489⟩,⟨(R Z1225 u8 8),(R Z6268 u108 108),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2322 101),(R Z7062 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3267,Z7603,Z3267,Z3267⟩⟩,⟨⟨(R u78 Z714 78),Z5034,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u91 Z1421 91),(R Z6630 u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7209,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3413,(R Z7774 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z908,Z5462,Z908,Z908⟩,⟨(R u91 Z1591 91),Z6837,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2839,(R (R Z7370 u104 104) u108 108),Z2839,Z2839⟩,Z3756⟩⟩,⟨⟨⟨Z177,(R Z4738 u8 8),Z177,Z177⟩,⟨Z1123,Z6052,Z1123,Z1123⟩,⟨(R u121 Z2106 121),(R (R Z6978 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3137 121),Z7506,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4898 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1248,Z6350,Z1248,Z1248⟩,⟨Z2388,(R Z7095 u71 71),Z2388,Z2388⟩,⟨Z3283,Z7638,Z3283,Z3283⟩⟩,⟨⟨Z739,Z5218,Z739,Z739⟩,⟨Z1481,(R Z6742 u71 71),Z1481,Z1481⟩,⟨(R (R Z2564 u34 34) u52 52),(R Z7258 u108 108),(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3488,(R (R Z7801 u104 104) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z931,Z5596,Z931,Z931⟩,⟨Z1646,(R (R Z6878 u52 52) u116 116),Z1646,Z1646⟩,⟨Z2867,(R (R Z7393 u52 52) u116 116),Z2867,Z2867⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4014 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5749,Z1018,Z1018⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6909 u104 104),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u121 Z2935 121),(R (R Z7430 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z4784 u8 8),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1145,(R Z6122 u71 71),Z1145,Z1145⟩,⟨(R Z2221 u108 108),(R Z7014 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3200,(R (R (R Z7548 u52 52) u108 108) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R Z616 u108 108),Z4955,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1357,(R Z6466 u108 108),Z1357,Z1357⟩,⟨Z2433,(R (R (R Z7145 u71 71) u104 104) u108 108),Z2433,Z2433⟩,⟨Z3315,(R Z7672 u108 108),Z3315,Z3315⟩⟩,⟨⟨(R u78 Z805 78),Z5333,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1524 u14 14),(R (R Z6775 u52 52) u116 116),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u101 Z2736 101),(R (R Z7288 u52 52) u116 116),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3599,(R (R (R Z7823 u52 52) u108 108) u116 116),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4242,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5852,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1825,Z6941,Z1825,Z1825⟩,⟨(R u121 Z2977 121),(R Z7466 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4815 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1199 u71 71),(R Z6206 u108 108),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2241,(R (R Z7031 u52 52) u116 116),Z2241,Z2241⟩,⟨Z3245,(R (R Z7574 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z702 78),Z5009,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1392 91),Z6580,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2449,Z7179,Z2449,Z2449⟩,⟨Z3372,(R (R (R Z7714 u52 52) u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z866 65),Z5424,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1553,(R Z6810 u104 104),Z1553,Z1553⟩,⟨(R Z2803 u102 102),Z7334,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3692,(R (R Z7851 u52 52) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4658,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1103,(R Z6004 u108 108),Z1103,Z1103⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z6963 u104 104),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z3075,(R (R Z7484 u52 52) u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u78 Z497 78),(R Z4852 u8 8),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1234,Z6282,Z1234,Z1234⟩,⟨(R (R Z2352 u14 14) u45 45),(R Z7070 u71 71),(R (R Z2352 u14 14) u45 45),(R (R Z2352 u14 14) u45 45)⟩,⟨Z3271,(R Z7607 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u78 Z718 78),Z5041,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u91 Z1425 91),(R Z6642 u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7215,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3437,(R Z7781 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z913,Z5490,Z913,Z913⟩,⟨(R u91 Z1598 91),(R Z6857 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2847,(R Z7374 u104 104),Z2847,Z2847⟩,Z3775⟩⟩,⟨⟨⟨Z185,(R Z4744 u8 8),Z185,Z185⟩,⟨Z1127,(R Z6076 u108 108),Z1127,Z1127⟩,⟨Z2130,Z6986,Z2130,Z2130⟩,⟨(R u121 Z3144 121),Z7516,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z560,(R Z4902 u8 8),Z560,Z560⟩,⟨Z1253,Z6378,Z1253,Z1253⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R (R Z7103 u52 52) u71 71) u116 116),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3294,(R Z7652 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R Z771 u71 71),Z5239,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1495,Z6748,Z1495,Z1495⟩,⟨(R u98 Z2577 98),(R (R Z7265 u104 104) u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3508,(R Z7805 u104 104),Z3508,Z3508⟩⟩,⟨⟨Z935,Z5606,Z935,Z935⟩,⟨Z1651,(R Z6886 u71 71),Z1651,Z1651⟩,⟨Z2875,(R Z7403 u104 104),Z2875,Z2875⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z5659,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1656,(R Z6895 u71 71),Z1656,Z1656⟩,⟨Z2900,Z7409,Z2900,Z2900⟩⟩,⟨⟨Z190,(R Z4769 u8 8),Z190,Z190⟩,⟨Z1132,(R (R Z6088 u52 52) u116 116),Z1132,Z1132⟩,⟨(R u98 Z2163 98),Z7003,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z3173,Z7533,Z3173,Z3173⟩⟩,⟨⟨Z583,Z4928,Z583,Z583⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6388 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2414,(R Z7113 u71 71),Z2414,Z2414⟩,⟨Z3302,Z7657,Z3302,Z3302⟩⟩,⟨⟨(R Z776 u71 71),Z5294,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1501,(R Z6756 u104 104),Z1501,Z1501⟩,⟨(R Z2589 u116 116),(R Z7270 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3524,(R Z7810 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4042 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5765,Z1032,Z1032⟩,⟨Z1799,Z6920,Z1799,Z1799⟩,⟨(R u121 Z2942 121),Z7439,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z393,(R Z4792 u8 8),Z393,Z393⟩,⟨Z1158,(R (R Z6144 u71 71) u108 108),Z1158,Z1158⟩,⟨Z2228,(R Z7019 u108 108),Z2228,Z2228⟩,⟨Z3207,(R (R Z7557 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z4980,(R (R (R Z642 u5 5) u14 14) u45 45),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1380 91),Z6489,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2438,(R (R Z7151 u71 71) u104 104),Z2438,Z2438⟩,⟨Z3323,Z7679,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z815 78),Z5378,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1535,(R Z6785 u104 104),Z1535,Z1535⟩,⟨(R u101 Z2746 101),(R (R Z7303 u52 52) u116 116),(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3616,(R (R (R Z7829 u52 52) u108 108) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z4298,Z88,Z88⟩,⟨Z1092,Z5954,Z1092,Z1092⟩,⟨(R u101 Z1895 101),Z6948,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2982 121),(R Z7471 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z462,(R Z4823 u8 8),Z462,Z462⟩,⟨Z1206,Z6224,Z1206,Z1206⟩,⟨(R u101 Z2307 101),(R (R Z7045 u71 71) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3259,(R (R Z7584 u52 52) u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z707 78),Z5021,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u27 Z1397 27),(R Z6608 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2454,(R Z7195 u108 108),Z2454,Z2454⟩,⟨Z3382,(R (R Z7728 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z883,Z5440,Z883,Z883⟩,⟨(R u27 Z1570 27),Z6816,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2815,Z7342,Z2815,Z2815⟩,Z3729⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4714,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1108,(R Z6030 u71 71),Z1108,Z1108⟩,⟨(R (R Z2009 u71 71) u104 104),Z6968,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7493 u104 104),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4876 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1239,Z6304,Z1239,Z1239⟩,⟨(R u78 Z2365 78),(R (R (R Z7078 u52 52) u71 71) u116 116),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨Z3276,(R Z7612 u108 108),Z3276,Z3276⟩⟩,⟨⟨(R u78 Z723 78),Z5196,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u91 Z1430 91),(R Z6723 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2523 121),(R Z7230 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3447,(R (R Z7791 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z922,Z5504,Z922,Z922⟩,⟨Z1622,(R (R (R Z6865 u52 52) u108 108) u116 116),Z1622,Z1622⟩,⟨Z2855,(R (R (R Z7379 u52 52) u108 108) u116 116),Z2855,Z2855⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z5732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1753 98),(R Z6900 u71 71),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u57 Z2916 57),Z7417,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4773 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1137,Z6098,Z1137,Z1137⟩,⟨Z2193,Z7007,Z2193,Z2193⟩,⟨Z3187,(R Z7540 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z602,Z4935,Z602,Z602⟩,⟨Z1330,(R Z6420 u104 104),Z1330,Z1330⟩,⟨Z2420,(R (R (R Z7124 u52 52) u71 71) u116 116),Z2420,Z2420⟩,⟨Z3308,(R Z7662 u104 104),Z3308,Z3308⟩⟩,⟨⟨Z787,Z5314,Z787,Z787⟩,⟨Z1507,Z6762,Z1507,Z1507⟩,⟨Z2639,(R Z7275 u108 108),Z2639,Z2639⟩,⟨Z3548,(R (R (R Z7814 u52 52) u104 104) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4194,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1039 u116 116),Z5799,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1812 u97 97),Z6929,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u57 Z2949 57),(R (R Z7457 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4799 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1178,Z6170,Z1178,Z1178⟩,⟨Z2232,Z7024,Z2232,Z2232⟩,⟨Z3211,(R (R Z7563 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z648 78),Z4989,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1384 91),(R Z6508 u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2442,(R Z7160 u71 71),Z2442,Z2442⟩,⟨Z3341,(R (R Z7684 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z819 78),Z5390,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1539,Z6791,Z1539,Z1539⟩,⟨Z2784,Z7314,Z2784,Z2784⟩,⟨Z3644,(R (R Z7837 u52 52) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4406,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,Z5972,Z1096,Z1096⟩,⟨(R u101 Z1902 101),Z6953,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7476,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4831 u8 8),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1219,Z6246,Z1219,Z1219⟩,⟨(R u101 Z2316 101),(R Z7056 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3264,(R Z7598 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u78 Z711 78),Z5028,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u27 Z1401 27),(R Z6622 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2465,Z7199,Z2465,Z2465⟩,⟨Z3388,(R Z7771 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z905,Z5452,Z905,Z905⟩,⟨(R u91 Z1585 91),Z6830,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2833,(R (R Z7366 u52 52) u116 116),Z2833,Z2833⟩,Z3752⟩⟩,⟨⟨⟨Z173,(R Z4734 u8 8),Z173,Z173⟩,⟨Z1112,Z6040,Z1112,Z1112⟩,⟨(R u121 Z2096 121),(R Z6974 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3118 57),Z7503,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4886 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1245,(R (R Z6334 u52 52) u116 116),Z1245,Z1245⟩,⟨(R u78 Z2374 78),(R Z7089 u71 71),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3280,(R (R Z7627 u52 52) u116 116),Z3280,Z3280⟩⟩,⟨⟨Z733,Z5210,Z733,Z733⟩,⟨Z1455,(R Z6739 u71 71),Z1455,Z1455⟩,⟨(R Z2537 u97 97),Z7237,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3471,(R (R Z7797 u104 104) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z927,Z5568,Z927,Z927⟩,⟨Z1631,(R (R Z6870 u52 52) u116 116),Z1631,Z1631⟩,⟨Z2859,Z7385,Z2859,Z2859⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3998 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z5737,Z990,Z990⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6905,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u121 Z2932 121),Z7423,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),(R Z4781 u8 8),(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨Z1141,(R Z6112 u71 71),Z1141,Z1141⟩,⟨(R Z2217 u108 108),(R Z7011 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3196,(R Z7544 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z613 u108 108),Z4952,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1354,Z6450,Z1354,Z1354⟩,⟨Z2430,(R (R (R Z7141 u52 52) u71 71) u116 116),Z2430,Z2430⟩,⟨Z3312,(R (R (R Z7669 u52 52) u108 108) u116 116),Z3312,Z3312⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z5325,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1515,(R Z6771 u104 104),Z1515,Z1515⟩,⟨(R u101 Z2729 101),Z7281,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3574,(R (R (R Z7819 u52 52) u108 108) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4214,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,Z5849,Z1044,Z1044⟩,⟨(R Z1817 u97 97),Z6934,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u121 Z2974 121),(R Z7462 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4806 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1195 u71 71),Z6186,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2236,Z7028,Z2236,Z2236⟩,⟨Z3234,(R Z7570 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u78 Z698 78),Z4995,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1389 91),(R Z6570 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2446,(R (R (R Z7168 u52 52) u71 71) u116 116),Z2446,Z2446⟩,⟨Z3355,(R (R Z7701 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z836 1),Z5401,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u78 Z1543 78),Z6803,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2797,Z7326,Z2797,Z2797⟩,⟨Z3689,(R (R Z7843 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4542,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1100,(R Z5998 u104 104),Z1100,Z1100⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6957,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7480,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4842 u8 8),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1227 u8 8),Z6270,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2325,(R (R (R Z7064 u52 52) u71 71) u116 116),Z2325,Z2325⟩,⟨Z3268,Z7604,Z3268,Z3268⟩⟩,⟨⟨(R u78 Z715 78),Z5035,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u91 Z1422 91),(R Z6632 u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7211 u52 52) u116 116),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3415,(R Z7775 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z909,Z5469,Z909,Z909⟩,⟨(R u91 Z1592 91),Z6851,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2840,(R Z7371 u104 104),Z2840,Z2840⟩,Z3757⟩⟩,⟨⟨⟨Z180,(R Z4740 u8 8),Z180,Z180⟩,⟨Z1124,Z6054,Z1124,Z1124⟩,⟨(R u121 Z2109 121),Z6979,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3138 121),(R (R Z7508 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4899 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1249,Z6354,Z1249,Z1249⟩,⟨Z2389,(R Z7098 u71 71),Z2389,Z2389⟩,⟨Z3284,(R (R Z7639 u52 52) u116 116),Z3284,Z3284⟩⟩,⟨⟨Z749,Z5221,Z749,Z749⟩,⟨Z1487,(R (R (R Z6744 u52 52) u71 71) u116 116),Z1487,Z1487⟩,⟨(R (R Z2567 u34 34) u52 52),(R (R Z7261 u52 52) u116 116),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3489,(R (R Z7802 u104 104) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z932,Z5600,Z932,Z932⟩,⟨Z1647,(R (R Z6879 u52 52) u116 116),Z1647,Z1647⟩,⟨Z2868,(R (R Z7394 u52 52) u116 116),Z2868,Z2868⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4018 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1021,Z5750,Z1021,Z1021⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6910 u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u121 Z2936 121),Z7431,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z4785 u8 8),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1147,(R Z6126 u71 71),Z1147,Z1147⟩,⟨Z2222,(R Z7015 u104 104),Z2222,Z2222⟩,⟨Z3201,(R Z7549 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z617 u108 108),Z4962,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1358,(R Z6468 u108 108),Z1358,Z1358⟩,⟨Z2434,(R (R Z7147 u71 71) u104 104),Z2434,Z2434⟩,⟨Z3316,(R (R Z7674 u52 52) u116 116),Z3316,Z3316⟩⟩,⟨⟨(R u78 Z806 78),Z5345,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1527,Z6776,Z1527,Z1527⟩,⟨(R u101 Z2738 101),Z7295,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3603,(R Z7824 u108 108),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4246,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5869,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1827,(R (R Z6942 u52 52) u116 116),Z1827,Z1827⟩,⟨(R u121 Z2978 121),(R Z7467 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4819 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1200 u71 71),(R Z6208 u108 108),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2242,(R (R Z7032 u52 52) u116 116),Z2242,Z2242⟩,⟨Z3246,Z7575,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z703 78),Z5010,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1393 91),(R (R Z6588 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2450,(R Z7180 u104 104),Z2450,Z2450⟩,⟨Z3373,(R (R Z7719 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z868 65),Z5427,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1554 27),(R Z6811 u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2804 u102 102),(R Z7335 u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4662,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1104,Z6006,Z1104,Z1104⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6964 u108 108),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R Z3076 u52 52),(R (R Z7485 u52 52) u116 116),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4855 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1235,Z6286,Z1235,Z1235⟩,⟨Z2358,(R Z7071 u71 71),Z2358,Z2358⟩,⟨Z3272,(R (R (R Z7608 u52 52) u104 104) u116 116),Z3272,Z3272⟩⟩,⟨⟨(R u78 Z719 78),Z5052,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1426 91),Z6654,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2488,(R Z7219 u104 104),Z2488,Z2488⟩,⟨Z3441,(R (R Z7783 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z914,Z5491,Z914,Z914⟩,⟨Z1606,(R Z6858 u104 104),Z1606,Z1606⟩,⟨Z2849,(R Z7375 u104 104),Z2849,Z2849⟩,Z3776⟩⟩,⟨⟨⟨Z186,(R Z4747 u8 8),Z186,Z186⟩,⟨Z1128,Z6078,Z1128,Z1128⟩,⟨(R u98 Z2148 98),(R (R Z6988 u52 52) u116 116),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z3149 121),(R (R Z7518 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z565,(R Z4903 u8 8),Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6380,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z7107 u71 71),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3297,(R Z7653 u108 108),Z3297,Z3297⟩⟩,⟨⟨(R Z772 u71 71),Z5240,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1496,Z6749,Z1496,Z1496⟩,⟨(R u98 Z2584 98),(R Z7266 u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3517,(R Z7806 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z936,Z5607,Z936,Z936⟩,⟨Z1652,(R Z6889 u71 71),Z1652,Z1652⟩,⟨Z2879,(R Z7404 u108 108),Z2879,Z2879⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26383 ok26383)
