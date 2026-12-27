import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s40423 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224719085) (lf 1044943975133790228) (lf 155653)) (node (lf 6912548903) (lf 878307490654584856) (lf 6912548903) (lf 6912548903)) (node (lf 140750441922736) (lf 7895918118056491204636) (lf 140750441922736) (lf 140750441922736)) (node (lf 140202833862871) (lf 16577691740) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 106507) (lf 1157564758855778496) (lf 120958090969136) (lf 106507)) (node (lf 130304007577741) (lf 1026913083346157608) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695949) (lf 7895981169550786134046) (lf 1695949) (lf 1695949)) (node (lf 8707908163813707907236) (lf 666609714691473420) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 6641530511650192507012) (lf 3375413) (lf 1062939679261163556) (lf 6641530511650192507012)) (node (lf 33538930286613) (lf 1135014320561684532) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901350691461298487368) (lf 9298167915131978907694) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104127639725) (lf 1044942875085275148) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321998758028) (lf 3490145) (lf 990899676335603772) (lf 86321998758028)) (node (lf 138001528610971) (lf 116561319690324) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711950489) (lf 806225706555179020) (lf 16711950489) (lf 16711950489)) (node (lf 8121131061) (lf 8781442890692871716878) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1204359) (lf 141304358985951) (lf 122056126218266) (lf 1204359)) (node (lf 10920724719606218145828) (lf 878297595318222876) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7822338331541218279556) (lf 8412490002516081475612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585337444088922204) (lf 98417297031204) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 7527046286980775231620) (lf 3293453) (lf 114362363281476) (lf 7527046286980775231620)) (node (lf 61026049810447) (lf 1008900883859898412) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448837) (lf 1134993975838375966) (lf 5436448837) (lf 5436448837)) (node (lf 9076870068535266394310) (lf 90169349013516) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14429642899) (lf 3309885) (lf 1071984265669754916) (lf 14429642899)) (node (lf 466983) (lf 1116994971498381370) (lf 466983) (lf 466983)) (node (lf 8043744303020015894674) (lf 9150548929844295155764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110620845065368920025317422) (lf 1062977064804384780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 122608365592731) (lf 3260781) (lf 8117504248913009967172) (lf 122608365592731)) (node (lf 35738221977645) (lf 1144031962425442390) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825608357357961242) (lf 1112510063635562508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443416757) (lf 8781587005880947834894) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630814725) (lf 70927023841345) (lf 8191291202118238208026) (lf 4630814725)) (node (lf 128105521225897) (lf 1116978478823964700) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646665) (lf 7822257242551085383708) (lf 1646665) (lf 1646665)) (node (lf 15772459235) (lf 936847140595564592) (lf 15772459235) (lf 15772459235))) (node (node (lf 149536802717708) (lf 3424537) (lf 15570960464) (lf 149536802717708)) (node (lf 1450033) (lf 954858787842981934) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 6862999537914772619308) (lf 13758931085) (lf 13758931085)) (node (lf 1049465172316979368) (lf 7674584201973245181964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 32437673631771) (lf 3211591) (lf 999913472794427434) (lf 32437673631771)) (node (lf 2023615) (lf 1035935129564659776) (lf 2023615) (lf 2023615)) (node (lf 14295802005) (lf 9150611983537613340730) (lf 14295802005) (lf 14295802005)) (node (lf 70926084202545) (lf 8117261024846317568014) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1017911383462019235) (lf 3473779) (lf 1044956073117319238) (lf 1017911383462019235)) (node (lf 4362592303) (lf 1144037463741677664) (lf 4362592303) (lf 4362592303)) (node (lf 68725987057693) (lf 891811142442729492) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114409) (lf 90169885884436) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1630343) (lf 70926084087873) (lf 140748495257636) (lf 1630343)) (node (lf 59926403964965) (lf 86870747643934) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646789) (lf 1008892085954936860) (lf 1646789) (lf 1646789)) (node (lf 128108474425541) (lf 1062963873282097232) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 46732801155093) (lf 3227943) (lf 130857722298476) (lf 46732801155093)) (node (lf 97318524526761) (lf 900818890849321012) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448519) (lf 8265105209906579554348) (lf 14027448519) (lf 14027448519)) (node (lf 1126030764565946594) (lf 7231916387398939181068) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 8043618172539877081226) (lf 3539285) (lf 8781532981377116962864) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 109964249923656) (lf 12416622761) (lf 12416622761)) (node (lf 16711868629) (lf 8412724213885960978504) (lf 16711868629) (lf 16711868629)) (node (lf 2007267) (lf 738668408241160206) (lf 2007267) (lf 2007267))) (node (node (lf 125906229436579) (lf 3441021) (lf 9445795929609149972560) (lf 125906229436579)) (node (lf 17114325167) (lf 136348770959472) (lf 17114325167) (lf 17114325167)) (node (lf 9298167940976811278492) (lf 11812134960) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816731) (lf 1044925283435839508) (lf 17114816731) (lf 17114816731))))) (node (node (node (node (lf 548871) (lf 9445872513900345131228) (lf 1044949472692011028) (lf 548871)) (node (lf 11745435815) (lf 83572212760600) (lf 11745435815) (lf 11745435815)) (node (lf 565315) (lf 9371657643955939688476) (lf 565315) (lf 565315)) (node (lf 140202699579551) (lf 1900595) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1155211) (lf 3260675) (lf 130853695766576) (lf 1155211)) (node (lf 1062946280693858444) (lf 107213658914856) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679499) (lf 783713204097630238) (lf 1679499) (lf 1679499)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957683957892) (lf 3506485) (lf 1044942876695887908) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 878307492936286266) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329751244) (lf 1144009971320356910) (lf 123159329751244) (lf 123159329751244)) (node (lf 1067481769849749676) (lf 8707754992490189996044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 990878240020267148) (lf 3375461) (lf 1153029265336860732) (lf 990878240020267148)) (node (lf 137451504287898) (lf 1135023667417153620) (lf 137451504287898) (lf 137451504287898)) (node (lf 1117015867253129368) (lf 16577036300) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 7852564565) (lf 1152999578522845198) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1335435) (lf 141304358756543) (lf 140747824168986) (lf 1335435)) (node (lf 1333096279248805924) (lf 864776899690758172) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1630279) (lf 9371720694350722990108) (lf 1630279) (lf 1630279)) (node (lf 141302345490653) (lf 1112503468176310308) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 5301985295) (lf 3293455) (lf 129755526299716) (lf 5301985295)) (node (lf 131403519221927) (lf 94567329038380) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241755205) (lf 8412499016312405999656) (lf 6241755205) (lf 6241755205)) (node (lf 9076870067985174806694) (lf 107761535320076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1253401) (lf 3408193) (lf 936845484885409834) (lf 1253401)) (node (lf 319511) (lf 1144021520219095098) (lf 319511) (lf 319511)) (node (lf 64327135043605) (lf 1026919678603984948) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 81373390077966) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 999886538786652302) (lf 3211631) (lf 8781587035567761784900) (lf 999886538786652302)) (node (lf 68723839311917) (lf 1035951072684589152) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832853147) (lf 1112518859728715788) (lf 14832853147) (lf 14832853147)) (node (lf 974951) (lf 1062977064938602510) (lf 974951) (lf 974951)))) (node (node (node (lf 1613957) (lf 70927023743073) (lf 1153049058291482650) (lf 1613957)) (node (lf 32438747504683) (lf 1144021518205829148) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512069) (lf 9371783744745506291740) (lf 13490512069) (lf 13490512069)) (node (lf 15772442787) (lf 936856486645727300) (lf 15772442787) (lf 15772442787))) (node (node (lf 1204243) (lf 3162395) (lf 122060555403356) (lf 1204243)) (node (lf 62125695688745) (lf 1026916381881040942) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898083468) (lf 9371756731943835041836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 8707601870102859120652) (lf 1925227) (lf 1925227))) (node (node (lf 85232590831888008332066826) (lf 3195211) (lf 129757942218794) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 1116999922857476160) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1008911877164236864) (lf 1761367) (lf 1761367)) (node (lf 62129722499121) (lf 9529950222) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 55528894308389) (lf 3375481) (lf 1062977068696698950) (lf 55528894308389)) (node (lf 4228341791) (lf 1117018061242564708) (lf 4228341791) (lf 4228341791)) (node (lf 105181121531399715726983196) (lf 10335182874) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16712016057) (lf 107762072190996) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 13355901063) (lf 141304359002305) (lf 13288128554) (lf 13355901063)) (node (lf 33538393350181) (lf 1135014319085289502) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 9150611967044938924060) (lf 15638077641) (lf 15638077641)) (node (lf 134706081112293) (lf 1153057308252569680) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 83418980840616371656237074) (lf 3457321) (lf 90163980353572) (lf 83418980840616371656237074)) (node (lf 97318457409704) (lf 963869285632622644) (lf 97318457409704) (lf 97318457409704)) (node (lf 14966972615) (lf 1116987273641852972) (lf 14966972615) (lf 14966972615)) (node (lf 68727060930661) (lf 8707655913298387664908) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51129237069845) (lf 3490135) (lf 8117504237917893689392) (lf 51129237069845)) (node (lf 12953526425) (lf 1135017070347386952) (lf 12953526425) (lf 12953526425)) (node (lf 15101255833) (lf 9298185957018279116896) (lf 15101255833) (lf 15101255833)) (node (lf 2023651) (lf 792711602964348942) (lf 2023651) (lf 2023651))) (node (node (lf 125906229469349) (lf 3408255) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 139647305891952) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332690034775) (lf 974908) (lf 53332690034775) (lf 53332690034775)) (node (lf 9372081034554964132026) (lf 7231916391796985692180) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 548899) (lf 1139548161054703836) (lf 90170288537626) (lf 548899)) (node (lf 15503515811) (lf 1134990678310223896) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 756690506821730332) (lf 1630403) (lf 1630403)) (node (lf 9371954918371161129118) (lf 15838576691) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 3020136461) (lf 3416479) (lf 13959299132) (lf 3020136461)) (node (lf 1433647) (lf 1135014319756378152) (lf 1433647) (lf 1433647)) (node (lf 1695883) (lf 8412526032412612132894) (lf 1695883) (lf 1695883)) (node (lf 13208400242012120989734) (lf 693631311247785996) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5838675991) (lf 3424567) (lf 8707755005684329529380) (lf 5838675991)) (node (lf 101716973625493) (lf 963877535123947578) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 9297996781644673400884) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8781587004781436207116) (lf 1957999) (lf 1957999))) (node (node (lf 52228882915351) (lf 3359079) (lf 129757942218812) (lf 52228882915351)) (node (lf 35738222026781) (lf 1026938372113596502) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869907) (lf 806241099718197260) (lf 6241869907) (lf 6241869907)) (node (lf 16712114405) (lf 1044942875219492878) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597603) (lf 9445881521099734106302) (lf 7674638252865355120666) (lf 1597603)) (node (lf 128104984289447) (lf 954870333855924252) (lf 128104984289447) (lf 128104984289447)) (node (lf 98531217785703672605851654) (lf 7895990175650529263644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305041) (lf 108863664209962) (lf 15101305041) (lf 15101305041))) (node (node (lf 927828394254614662) (lf 3178773) (lf 120959567364166) (lf 927828394254614662)) (node (lf 131403384938639) (lf 1116999921515298860) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241755149) (lf 9150422822457658785832) (lf 6241755149) (lf 6241755149)) (node (lf 136904835915945) (lf 122055186694156) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 153935386189846) (lf 3547567) (lf 129749620326442) (lf 153935386189846)) (node (lf 1515687) (lf 954870336271843392) (lf 1515687) (lf 1515687)) (node (lf 14832804051) (lf 864793390553235514) (lf 14832804051) (lf 14832804051)) (node (lf 1144045712696983726) (lf 8117234003248553295886) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1335331) (lf 3342703) (lf 1062977068562481220) (lf 1335331)) (node (lf 68723570810909) (lf 1117015862219309152) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846119067) (lf 9530433550) (lf 16846119067) (lf 16846119067)) (node (lf 2023655) (lf 9445795893325266255886) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11074183301) (lf 70926889590881) (lf 107763145932836) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 878304192522305566) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14027399367) (lf 9371846795140289593372) (lf 14027399367) (lf 14027399367)) (node (lf 55531981545509) (lf 1112503470458011718) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10134659219) (lf 3293467) (lf 140752253354076) (lf 10134659219)) (node (lf 35737416605737) (lf 107214061568046) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449747535) (lf 864785693971841068) (lf 7449747535) (lf 7449747535)) (node (lf 7449960491) (lf 76969840820236) (lf 7449960491) (lf 7449960491))) (node (node (lf 102815008792731) (lf 3342667) (lf 882802288551755824) (lf 102815008792731)) (node (lf 8120639541) (lf 1144021520621748288) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 9150620994035402981440) (lf 14967038163) (lf 14967038163)) (node (lf 111225898279995991998988336) (lf 120955809267726) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 88255274378863047984037892) (lf 3473785) (lf 8707854109065387671632) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 1144039659006836836) (lf 12953575611) (lf 12953575611)) (node (lf 139103322218715) (lf 11006271524) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 122055723565076) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13490266245) (lf 141304224751841) (lf 1900586) (lf 13490266245)) (node (lf 59927477755949) (lf 878297596123529256) (lf 59927477755949) (lf 59927477755949)) (node (lf 876621) (lf 1116978477548830748) (lf 876621) (lf 876621)) (node (lf 134705812644005) (lf 78074720927756) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 99516071190675) (lf 3195179) (lf 1071946878649974820) (lf 99516071190675)) (node (lf 434227) (lf 1026919680415924276) (lf 434227) (lf 434227)) (node (lf 14966972559) (lf 9150422825756193669166) (lf 14966972559) (lf 14966972559)) (node (lf 110016824881924623630630988) (lf 990868890009960460) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 33537050976269) (lf 3244381) (lf 8781587024572645507120) (lf 33537050976269)) (node (lf 16711622809) (lf 963886881576763476) (lf 16711622809) (lf 16711622809)) (node (lf 15101239497) (lf 9298276029010826690656) (lf 15101239497) (lf 15101239497)) (node (lf 2056371) (lf 127552878624782) (lf 2056371) (lf 2056371))) (node (node (lf 6641602578041397330052) (lf 3539327) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664705601584) (lf 1144050654123114616) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 69825498701855) (lf 13289021510) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492541) (lf 882786895388966932) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 1204357) (lf 115457138711704186634747998) (lf 107762474844186) (lf 1204357)) (node (lf 8486285992611741450374) (lf 878288799225069596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 6641602571436743295004) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690051153) (lf 15973376110) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 774704907278172292) (lf 3178765) (lf 15838576700) (lf 774704907278172292)) (node (lf 25841409253391) (lf 878304193461829676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794187) (lf 9150449838557864919070) (lf 1794187) (lf 1794187)) (node (lf 131407277777063) (lf 7674539165976971395084) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10671562903) (lf 3522875) (lf 8707800041680603316260) (lf 10671562903)) (node (lf 1098979476296319124) (lf 1026927929907249210) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430150867) (lf 864790092018352180) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 8707854071681992327180) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 87421577519247) (lf 3539303) (lf 8191246189211708604484) (lf 87421577519247)) (node (lf 68723570860085) (lf 1117010364661170262) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255168603) (lf 891811141905858572) (lf 8255168603) (lf 8255168603)) (node (lf 16980549845) (lf 1044943974731137038) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483134469) (lf 2105473) (lf 990876586591354906) (lf 2483134469)) (node (lf 128104984289445) (lf 1026906486276390940) (lf 128104984289445) (lf 128104984289445)) (node (lf 7896134315035445444742) (lf 9371729701549977747484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564942032) (lf 16577789994) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3288457229) (lf 3293461) (lf 130855172161606) (lf 3288457229)) (node (lf 1071953480082833550) (lf 878300895061114926) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906513101) (lf 1026913081534218280) (lf 15906513101) (lf 15906513101)) (node (lf 128108474212521) (lf 140746884644876) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12416393365) (lf 3260741) (lf 127556502716458) (lf 12416393365)) (node (lf 1466535) (lf 1008913531800387648) (lf 1466535) (lf 1466535)) (node (lf 14832804037) (lf 9150548933142830039098) (lf 14832804037) (lf 14832804037)) (node (lf 70926084202605) (lf 9445399576558056931342) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2886000675) (lf 3539313) (lf 1044949476047454278) (lf 2886000675)) (node (lf 95509714816837451367415836) (lf 1135030264486920288) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68725987057755) (lf 12013699092) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259515448) (lf 7231817312605183361044) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4764852231) (lf 70926889394241) (lf 122056797306916) (lf 4764852231)) (node (lf 26941055131661) (lf 954870333990141982) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399365) (lf 9298113862040845713436) (lf 14027399365) (lf 14027399365)) (node (lf 13134604257418382426180) (lf 127557308121139) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7748434236364146507923) (lf 3227941) (lf 140752387571806) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 1144021519413788718) (lf 4362477609) (lf 4362477609)) (node (lf 5302181903) (lf 8265042159511796252716) (lf 5302181903) (lf 5302181903)) (node (lf 15906726115) (lf 127552744407052) (lf 15906726115) (lf 15906726115))) (node (node (lf 6862900449933387776138) (lf 3293521) (lf 7674728336952530599984) (lf 6862900449933387776138)) (node (lf 3825541145) (lf 1026930675532202056) (lf 3825541145) (lf 3825541145)) (node (lf 14430036119) (lf 9298276011418640646208) (lf 14430036119) (lf 14430036119)) (node (lf 958515) (lf 130851414065166) (lf 958515) (lf 958515))) (node (node (lf 99517145063587) (lf 3219847) (lf 8781650092559614853200) (lf 99517145063587)) (node (lf 12819325103) (lf 1117019164512288870) (lf 12819325103) (lf 12819325103)) (node (lf 139103053717661) (lf 1466410) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 140747421515796) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 109962438164612) (lf 1157564759124410592) (lf 11811651632) (lf 109962438164612)) (node (lf 59926403915789) (lf 878307491728326696) (lf 59926403915789) (lf 59926403915789)) (node (lf 745539) (lf 9372062967922403770396) (lf 745539) (lf 745539)) (node (lf 130307497435301) (lf 5682263784414951669772) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 117108525703317) (lf 3326251) (lf 8117360116132747804708) (lf 117108525703317)) (node (lf 1466531) (lf 107214464221236) (lf 1466531) (lf 1466531)) (node (lf 62128917192777) (lf 900815590502498350) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824868412175078228012) (lf 7305793435686459179020) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86322065875085) (lf 3162463) (lf 8781650074967428808752) (lf 86322065875085)) (node (lf 67624059232299) (lf 1026937276360065108) (lf 67624059232299) (lf 67624059232299)) (node (lf 14295834777) (lf 1144050653250650224) (lf 14295834777) (lf 14295834777)) (node (lf 2007157) (lf 7305703364793423233038) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113556504708) (lf 878296495538143256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 7084360455804573614104) (lf 141300197695665) (lf 141300197695665)) (node (lf 105784551419033653416149022) (lf 13959618640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658288700) (lf 7305793440084505690132) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 286725) (lf 141304224719069) (lf 8781541973183208931348) (lf 286725)) (node (lf 6912598055) (lf 1008889888743620632) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231119024) (lf 8264852999531353325596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140202833862815) (lf 14898937907) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 122891) (lf 1157563659344150720) (lf 122057602613296) (lf 122891)) (node (lf 130303739076749) (lf 1026927928699289640) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679555) (lf 8264916051025648255006) (lf 1679555) (lf 1679555)) (node (lf 9003056068993060733092) (lf 7231790286609372577804) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7822122132367603810436) (lf 3391797) (lf 1071946878650122276) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 1144013270727770164) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322191048) (lf 9298185929530488422446) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104127590573) (lf 9445615748240659480588) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 990878240020267148) (lf 3514795) (lf 127556502716476) (lf 990878240020267148)) (node (lf 104466155454618) (lf 1117009265149542484) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711753881) (lf 9395658764) (lf 16711753881) (lf 16711753881)) (node (lf 8389566565) (lf 882783596854083598) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335431) (lf 141304358985919) (lf 15570518042) (lf 1335431)) (node (lf 1333091880732508196) (lf 810733704162213916) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8412634141899923931268) (lf 774704905331245084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585337444088922192) (lf 882803944261713956) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 1171471) (lf 3326221) (lf 120959433146436) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1008913530458210348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6241787981) (lf 7379481348182792060968) (lf 6241787981) (lf 6241787981)) (node (lf 9076870068535266394278) (lf 9395585036) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10671546503) (lf 3326269) (lf 9445795905419894161444) (lf 10671546503)) (node (lf 466967) (lf 1116999922454822970) (lf 466967) (lf 466967)) (node (lf 1744981) (lf 1008905280094470196) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567638062) (lf 1071984264059142156) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 122606218043535) (lf 3309933) (lf 8191291225207982391364) (lf 122606218043535)) (node (lf 35738221977629) (lf 1026943869671735392) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967087323) (lf 127555362455564) (lf 14967087323) (lf 14967087323)) (node (lf 9298276040562678857908) (lf 1044956069359222798) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1155205) (lf 70927023808625) (lf 1044949473094664218) (lf 1155205)) (node (lf 15637815465) (lf 1116999920441557020) (lf 15637815465) (lf 15637815465)) (node (lf 44535120453701) (lf 8412553052910864777244) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 1112503468981616688) (lf 15369789603) (lf 15369789603))) (node (node (lf 1225023082331226124) (lf 3473689) (lf 129756331606096) (lf 1225023082331226124)) (node (lf 3288719405) (lf 954870335063883822) (lf 3288719405) (lf 3288719405)) (node (lf 15906611405) (lf 7084360466799689891884) (lf 15906611405) (lf 15906611405)) (node (lf 9150634525732254580904) (lf 8117306059743079727116) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 50031738740763) (lf 3227975) (lf 127557308121130) (lf 50031738740763)) (node (lf 1368215) (lf 105562445316160) (lf 1368215) (lf 1368215)) (node (lf 134705007206597) (lf 9298185936127558189114) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856716849) (lf 90169483231246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1351717) (lf 3506547) (lf 1044957172628963398) (lf 1351717)) (node (lf 4362592287) (lf 1035953271707844708) (lf 4362592287) (lf 4362592287)) (node (lf 68725718556701) (lf 936847138716516372) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114361) (lf 9932455956) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 10134610055) (lf 116061638510497148122693696) (lf 11811553322) (lf 10134610055)) (node (lf 33538124898317) (lf 107212987826206) (lf 33538124898317) (lf 33538124898317)) (node (lf 15638012101) (lf 9298167905236374257692) (lf 15638012101) (lf 15638012101)) (node (lf 128108474425509) (lf 1112518864292118608) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 46732801187861) (lf 3375401) (lf 140753327095916) (lf 46732801187861)) (node (lf 106114751783085) (lf 900827139937992756) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 9371909854331165917228) (lf 14966989007) (lf 14966989007)) (node (lf 1941613) (lf 7674638245168773726220) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 3359063) (lf 7674737344151785357360) (lf 1286173)) (node (lf 12416622745) (lf 1117002668079775816) (lf 12416622745) (lf 12416622745)) (node (lf 14430150809) (lf 9150593976835685220424) (lf 14430150809) (lf 14430150809)) (node (lf 2007251) (lf 7674584203072756809742) (lf 2007251) (lf 2007251))) (node (node (lf 99517413531813) (lf 3539325) (lf 1071984269562069086) (lf 99517413531813)) (node (lf 17114325151) (lf 136352529055856) (lf 17114325151) (lf 17114325151)) (node (lf 9298154428528259072156) (lf 16577331248) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816699) (lf 81367887331348) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 286731) (lf 1153060609606975724) (lf 8707800032884510294036) (lf 286731)) (node (lf 11342766215) (lf 107212585173016) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 6346436651858344083484) (lf 581699) (lf 581699)) (node (lf 9371954918371161194702) (lf 1900723) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1171595) (lf 3293443) (lf 140749300564016) (lf 1171595)) (node (lf 129754184654988) (lf 1116985075893731368) (lf 129754184654988) (lf 129754184654988)) (node (lf 1695939) (lf 9297942726354516951070) (lf 1695939) (lf 1695939)) (node (lf 61029808365639) (lf 1044916486805815308) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822230220957885309060) (lf 3522869) (lf 8707745998485074772004) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 900827140340645946) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329751240) (lf 7084387492795500675124) (lf 123159329751240) (lf 123159329751240)) (node (lf 1135037413930401964) (lf 8117504218126684389388) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 120956816359564) (lf 3391845) (lf 127556636950588) (lf 120956816359564)) (node (lf 1126004372998078618) (lf 1144030862913814612) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867118911640) (lf 806234502648332300) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 7852564533) (lf 7305793436785970806798) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597579) (lf 140204578824383) (lf 7674584209669826576410) (lf 1597579)) (node (lf 97318121824421) (lf 878307490923020316) (lf 97318121824421) (lf 97318121824421)) (node (lf 56630687899719) (lf 6862972507520915324956) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321425) (lf 1062947929356861476) (lf 15101321425) (lf 15101321425))) (node (node (lf 81605370723245044522893318) (lf 3440913) (lf 130855037943876) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 94565516730412) (lf 105015240155279) (lf 105015240155279)) (node (lf 7315497029) (lf 8486285992607378423848) (lf 7315497029) (lf 7315497029)) (node (lf 136904835916005) (lf 108861046964236) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 153933305790484) (lf 3440961) (lf 1062946276330831914) (lf 153933305790484)) (node (lf 93696104730989123072213014) (lf 900825487919087680) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12544308438262509879364) (lf 1135006070466281524) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773452463) (lf 6051198666989325418510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552459926) (lf 3244399) (lf 1044956072983101508) (lf 999903581552459926)) (node (lf 68723839311901) (lf 123152819290123) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846151899) (lf 1071955127001006092) (lf 16846151899) (lf 16846151899)) (node (lf 974935) (lf 1071984264193359886) (lf 974935) (lf 974935)))) (node (node (node (lf 10000375941) (lf 70927023743041) (lf 11006197796) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 878296495940796446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 7822284264148849655836) (lf 13490512069) (lf 13490512069)) (node (lf 8634112179769926238370) (lf 1062957276212330564) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1543675923) (lf 3195163) (lf 15571058780) (lf 1543675923)) (node (lf 4362477615) (lf 1026927929101942830) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 7084387488397454164012) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 8781388846397831544844) (lf 7449976939) (lf 7449976939))) (node (node (lf 85232590957989897477251082) (lf 3244363) (lf 130857453862954) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 1135012668542779456) (lf 4362543157) (lf 4362543157)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926083956785) (lf 107761669537806) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 55528894341157) (lf 3408249) (lf 1071984267951456326) (lf 55528894341157)) (node (lf 8523341883) (lf 1117018065000661092) (lf 8523341883) (lf 8523341883)) (node (lf 105181121531399715726917660) (lf 12013748250) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9445854497302812360888) (lf 108861583835156) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13356032135) (lf 141304358969569) (lf 13959299114) (lf 13356032135)) (node (lf 26941055082509) (lf 1144001176099864606) (lf 26941055082509) (lf 26941055082509)) (node (lf 1908937) (lf 9298185919634883772444) (lf 1908937) (lf 1908937)) (node (lf 130307766132933) (lf 135805257105502) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 83418980840616371454885892) (lf 3506473) (lf 882795691481841700) (lf 83418980840616371454885892)) (node (lf 105564995961004) (lf 963877534721294388) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 1144008871808729132) (lf 16040714439) (lf 16040714439)) (node (lf 62129722662957) (lf 8781442889593360089100) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 33537051025421) (lf 3490139) (lf 8191291214212866113584) (lf 33537051025421)) (node (lf 16711688377) (lf 1144024265844047944) (lf 16711688377) (lf 16711688377)) (node (lf 16711868617) (lf 1117015860944175200) (lf 16711868617) (lf 16711868617)) (node (lf 2023603) (lf 78069352448014) (lf 2023603) (lf 2023603))) (node (node (lf 125905424130181) (lf 3441023) (lf 125905424130181) (lf 125905424130181)) (node (lf 11806208975238779568176) (lf 139651063988336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 69825498701915) (lf 2023484) (lf 69825498701915) (lf 69825498701915)) (node (lf 2072701) (lf 7674638249566820237332) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153060609204256988) (lf 10335109146) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 1135014318682636312) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 9297915703657241051164) (lf 1728707) (lf 1728707)) (node (lf 9371954918370892693662) (lf 15839158380) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 5167751181) (lf 3514795) (lf 14764703804) (lf 5167751181)) (node (lf 26941189349391) (lf 1144021519011135528) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794243) (lf 9150395795362336374814) (lf 1794243) (lf 1794243)) (node (lf 131407277777123) (lf 6493947545257412608012) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5838659603) (lf 3506487) (lf 8117504231320823922724) (lf 5838659603)) (node (lf 134702322458773) (lf 1008908580441292858) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107603027) (lf 7379562419573154644020) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929895) (lf 9445669791436188024844) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 34636696870927) (lf 3408231) (lf 130857453862972) (lf 34636696870927)) (node (lf 68723839311931) (lf 1026938375871692886) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255152219) (lf 1112485874379390988) (lf 8255152219) (lf 8255152219)) (node (lf 16712114389) (lf 8707745986390446866446) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099733975230) (lf 8117360110635189665818) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 963877533110681628) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768159698950) (lf 8412499009715336232988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248821469) (lf 114361222430762) (lf 17248821469) (lf 17248821469))) (node (node (lf 927837190347636870) (lf 3195157) (lf 122059079008326) (lf 927837190347636870)) (node (lf 131404458745999) (lf 1135014320024813612) (lf 131404458745999) (lf 131404458745999)) (node (lf 7315496973) (lf 8265042157312772997160) (lf 7315496973) (lf 7315496973)) (node (lf 128108608430249) (lf 15570403340) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 153935386189844) (lf 3178821) (lf 130849266171946) (lf 153935386189844)) (node (lf 1515671) (lf 963875882702389312) (lf 1515671) (lf 1515671)) (node (lf 14295916741) (lf 9150449853951027707962) (lf 14295916741) (lf 14295916741)) (node (lf 1076488969238724782) (lf 1044916486940033038) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2617548835) (lf 3441009) (lf 1071984267817238596) (lf 2617548835)) (node (lf 68723570745373) (lf 1117015865977405536) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956933029675162) (lf 16577052686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023639) (lf 9445804900524521013262) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13221666949) (lf 70926889590849) (lf 108862657576996) (lf 13221666949)) (node (lf 1417261) (lf 864777999202385950) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 8412670146501176623132) (lf 15638012103) (lf 15638012103)) (node (lf 64328745918533) (lf 990900781685899334) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10403094675) (lf 3326235) (lf 15571075166) (lf 10403094675)) (node (lf 4362477613) (lf 1116999921649516590) (lf 4362477613) (lf 4362477613)) (node (lf 5436465167) (lf 9150449846254446313516) (lf 5436465167) (lf 5436465167)) (node (lf 7181459499) (lf 882782497342308364) (lf 7181459499) (lf 7181459499))) (node (node (lf 120407194837147) (lf 3178833) (lf 936845484885508144) (lf 120407194837147)) (node (lf 4362543145) (lf 954873085252239432) (lf 4362543145) (lf 4362543145)) (node (lf 14430134471) (lf 1116998268758130752) (lf 14430134471) (lf 14430134471)) (node (lf 13577380161132323012656) (lf 122055320911886) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 88255274414894044026257412) (lf 3506553) (lf 8781641085360360095824) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 1144039662764933220) (lf 12953575599) (lf 12953575599)) (node (lf 139103322218709) (lf 12013830180) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833435) (lf 15570468884) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 13490266265) (lf 141304224751809) (lf 15838576682) (lf 13490266265)) (node (lf 59926672416781) (lf 878300894658461736) (lf 59926672416781) (lf 59926672416781)) (node (lf 745551) (lf 1134992876326748188) (lf 745551) (lf 745551)) (node (lf 128108474179749) (lf 8117206980551277395980) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 117108525670547) (lf 3244331) (lf 1153011673150603300) (lf 117108525670547)) (node (lf 483379) (lf 1026927929504596020) (lf 483379) (lf 483379)) (node (lf 16040714383) (lf 864786793483468846) (lf 16040714383) (lf 16040714383)) (node (lf 110016824881924623630630956) (lf 127552744554508) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 51129237020685) (lf 3277149) (lf 1044956071640924208) (lf 51129237020685)) (node (lf 1531963) (lf 1008922874092453972) (lf 1531963) (lf 1531963)) (node (lf 16711950549) (lf 9372063005305799114848) (lf 16711950549) (lf 16711950549)) (node (lf 1859795) (lf 1062927584633110542) (lf 1859795) (lf 1859795))) (node (node (lf 8412526040113757855906) (lf 3211649) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705568816) (lf 1144050657881211000) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 69825364451359) (lf 16577511494) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889361469) (lf 891794094777925652) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 1335429) (lf 115457138711704186634747966) (lf 108861986488346) (lf 1335429)) (node (lf 1384489) (lf 878294296783290396) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 6862963500321660567580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 70925010329693) (lf 16577839214) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 918820095354028164) (lf 3195149) (lf 15972810812) (lf 918820095354028164)) (node (lf 61026049810471) (lf 878307491996762156) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925259) (lf 1008893185466564638) (lf 1925259) (lf 1925259)) (node (lf 128108608413863) (lf 8117261023746805940236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10268893319) (lf 3178813) (lf 8781587017975575740452) (lf 10268893319)) (node (lf 9002839869819446395028) (lf 1035935129162006586) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 9298023803242437673012) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 8781641047976964751372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122606218076311) (lf 3178861) (lf 1044943978355015748) (lf 122606218076311)) (node (lf 33539064438813) (lf 1117010368419266646) (lf 33539064438813) (lf 33539064438813)) (node (lf 6376087579) (lf 936847138179645452) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 8781541969884674048014) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4630618117) (lf 70927023841401) (lf 127553684078618) (lf 4630618117)) (node (lf 12416524453) (lf 1026927927893983260) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 6862999529118679597084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040483) (lf 129754385449002) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435940877) (lf 3326229) (lf 140750776959046) (lf 5435940877)) (node (lf 1071961176731410574) (lf 878304193596047406) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432077) (lf 7379481350381815316524) (lf 14027432077) (lf 14027432077)) (node (lf 136904835670185) (lf 6493992581253686394892) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1253525) (lf 3293509) (lf 1071964470836232234) (lf 1253525)) (node (lf 1466519) (lf 1026926277485690944) (lf 1466519) (lf 1466519)) (node (lf 16443482325) (lf 1008908578629353530) (lf 16443482325) (lf 16443482325)) (node (lf 62129856946257) (lf 84671925010446) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6644129827) (lf 3359091) (lf 8707800060372300988486) (lf 6644129827)) (node (lf 95509714830349899516968988) (lf 1144037459110920203) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718605853) (lf 16577101844) (lf 68725718605853) (lf 68725718605853)) (node (lf 1693419988264583224) (lf 7674539170375017906196) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1171591) (lf 70926621089889) (lf 15570599972) (lf 1171591)) (node (lf 59926672416811) (lf 1026907585788018718) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 9371900838335818137628) (lf 128107132035269) (lf 128107132035269)) (node (lf 13134604257418382426148) (lf 127557308932176) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1220629) (lf 3260709) (lf 15839592556) (lf 1220629)) (node (lf 62126769446953) (lf 878304193998700596) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449862223) (lf 900814490990870572) (lf 7449862223) (lf 7449862223)) (node (lf 16846266603) (lf 1062926485121482764) (lf 16846266603) (lf 16846266603))) (node (node (lf 8043492070650799079562) (lf 3375445) (lf 8117450194722365145136) (lf 8043492070650799079562)) (node (lf 8120639529) (lf 1026930679290298440) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 9372062987713613070400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 140747018862606) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 125905424130211) (lf 3375485) (lf 1062977069367787600) (lf 125905424130211)) (node (lf 12819325087) (lf 1135033563021803622) (lf 12819325087) (lf 12819325087)) (node (lf 9298167940976811344076) (lf 2023466) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 7231862348601457147924) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 900812294652477572) (lf 1157564759124410560) (lf 107763951239216) (lf 900812294652477572)) (node (lf 59927477723149) (lf 954870334661230632) (lf 59927477723149) (lf 59927477723149)) (node (lf 876611) (lf 9372080982320913285148) (lf 876611) (lf 876611)) (node (lf 134705543946405) (lf 81373255860236) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 99516071190661) (lf 3359023) (lf 8707655926492527198244) (lf 99516071190661)) (node (lf 1466515) (lf 1116991672963498036) (lf 1466515) (lf 1466515)) (node (lf 6510223433) (lf 954858786031042606) (lf 6510223433) (lf 6510223433)) (node (lf 110016824881924623227781164) (lf 7674728317161321299980) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 121506572230805) (lf 3211615) (lf 1071984266475061296) (lf 121506572230805)) (node (lf 94905178124558541550665770) (lf 1035944471856726100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711852185) (lf 1144052852273938544) (lf 16711852185) (lf 16711852185)) (node (lf 8389599349) (lf 7674638246268285353998) (lf 8389599349) (lf 8389599349))) (node (node (lf 8412526040113757855876) (lf 878297595049787416) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115624272048) (lf 9150395792063801491480) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658228184424664121374) (lf 16577593424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 8117450179329202356244) (lf 141304224768237) (lf 141304224768237)))))) (node (node (node (node (node (lf 155655) (lf 141304224653533) (lf 8117504222524730900500) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1008913529116033048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441873584) (lf 8412426952121298173980) (lf 140750441873584) (lf 140750441873584)) (node (lf 122610245099679) (lf 14899634270) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 221195) (lf 3162371) (lf 15570698288) (lf 221195)) (node (lf 96768634421388) (lf 1035935127954047016) (lf 96768634421388) (lf 96768634421388)) (node (lf 1794253) (lf 9371720695450234617886) (lf 1794253) (lf 1794253)) (node (lf 9003074083391570215076) (lf 7674512144379207122956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230220957885309074) (lf 3424565) (lf 1153011673150750756) (lf 7822230220957885309074)) (node (lf 33538661720085) (lf 1144021519816441908) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008921229322191048) (lf 1116988373153480750) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1135037413930598604) (lf 7674737324360576057356) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 120956816408724) (lf 3539297) (lf 1062957271447273532) (lf 120956816408724)) (node (lf 137451705688242) (lf 1117009268907638868) (lf 137451705688242) (lf 137451705688242)) (node (lf 1117015867253227720) (lf 12013633548) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389566549) (lf 990869989521588238) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597575) (lf 141304358887647) (lf 129752707727386) (lf 1597575)) (node (lf 1333096278779019300) (lf 878300893853155356) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8412670170696942895236) (lf 9150359765465805717532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321437) (lf 891811143516471332) (lf 15101321437) (lf 15101321437))) (node (node (lf 3154370575) (lf 3162383) (lf 122058944790596) (lf 3154370575)) (node (lf 91277957943850287122137102) (lf 1026915282369413164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315529805) (lf 7822203205952626606120) (lf 7315529805) (lf 7315529805)) (node (lf 9076843046387410583718) (lf 96766418878476) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429708439) (lf 3350935) (lf 96761050169386) (lf 14429708439)) (node (lf 516135) (lf 1135014320964337722) (lf 516135) (lf 516135)) (node (lf 46734814781461) (lf 9150593965840568942644) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361578709332299202606) (lf 9445795892225754628108) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 122608365592719) (lf 3342701) (lf 1044949475913236548) (lf 122608365592719)) (node (lf 68723839311925) (lf 1026943873429831776) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853203) (lf 135805256433676) (lf 14832853203) (lf 14832853203)) (node (lf 991351) (lf 8781641049076476379150) (lf 991351) (lf 991351)))) (node (node (node (lf 1220741) (lf 70927023808609) (lf 8707800036183045177370) (lf 1220741)) (node (lf 15637881001) (lf 1135014318951071772) (lf 15637881001) (lf 15637881001)) (node (lf 180325276262470) (lf 837755300114546716) (lf 180325276262470) (lf 180325276262470)) (node (lf 15772475619) (lf 1112518862144634928) (lf 15772475619) (lf 15772475619))) (node (node (lf 1225023082331226124) (lf 3490073) (lf 130855843250256) (lf 1225023082331226124)) (node (lf 35737416622121) (lf 963877534318641198) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738445) (lf 810742498443296812) (lf 14832738445) (lf 14832738445)) (node (lf 1117020816129196200) (lf 8191093036038052151308) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 50031738707987) (lf 3457353) (lf 1062963868517138474) (lf 50031738707987)) (node (lf 2023575) (lf 107215269527616) (lf 2023575) (lf 2023575)) (node (lf 134705007206549) (lf 1144016568390123578) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084186193) (lf 9529802766) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 29140078370853) (lf 3539315) (lf 8707863110767084290118) (lf 29140078370853)) (node (lf 8523358271) (lf 125353654616164) (lf 8523358271) (lf 8523358271)) (node (lf 105181121531399715726983244) (lf 999897533499818004) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249018089) (lf 96766955749396) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 11208351879) (lf 141304359002361) (lf 491562) (lf 11208351879)) (node (lf 59927477723179) (lf 1116979578335592478) (lf 59927477723179) (lf 59927477723179)) (node (lf 15638077641) (lf 9371954881531346681884) (lf 15638077641) (lf 15638077641)) (node (lf 130307497681093) (lf 1071971072536854608) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 83417800140907063963435012) (lf 3408169) (lf 140753461313646) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 954862086377865268) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040730831) (lf 1008900882047959084) (lf 16040730831) (lf 16040730831)) (node (lf 59930565189677) (lf 8117360102938608271372) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 15944730714125) (lf 3424599) (lf 8117459201921619902512) (lf 15944730714125)) (node (lf 16711622837) (lf 1117002671837872200) (lf 16711622837) (lf 16711622837)) (node (lf 15101255881) (lf 1117002666804641864) (lf 15101255881) (lf 15101255881)) (node (lf 2007219) (lf 1044925283033186318) (lf 2007219) (lf 2007219))) (node (node (lf 95119098552453) (lf 3359103) (lf 1153049062854885470) (lf 95119098552453)) (node (lf 9371810785588751483038) (lf 138547794247792) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9298167940976408625308) (lf 491571) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846250171) (lf 891794094777778196) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 286739) (lf 1153060609606975708) (lf 8781587009179482718228) (lf 286739)) (node (lf 15503532199) (lf 1116976279800709144) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 6420223628153316507676) (lf 811075) (lf 811075)) (node (lf 8265145767599913156766) (lf 1900663) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1269899) (lf 3318163) (lf 13153894460) (lf 1269899)) (node (lf 129753983254668) (lf 1116999921246863400) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794255) (lf 9371729702649489375262) (lf 1794255) (lf 1794255)) (node (lf 13208400242012121219110) (lf 8781316788803793485836) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1237015) (lf 3359031) (lf 7674737337554715590692) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 954865384912748602) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 8264979113515059462196) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298226494919463764140) (lf 1044949472155140108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302559) (lf 3457381) (lf 1062958370958917692) (lf 1302559)) (node (lf 35738222026805) (lf 1144030866671910996) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794139) (lf 98415686270988) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 8117450176030667472910) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335443) (lf 140203773386943) (lf 84666422214682) (lf 1335443)) (node (lf 11342766245) (lf 900805696709787676) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848834) (lf 7379481341585722294300) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 17248821471) (lf 135801497583658) (lf 17248821471) (lf 17248821471))) (node (node (lf 113811198828687) (lf 3457297) (lf 140750642741316) (lf 113811198828687)) (node (lf 131404458762415) (lf 107213927350316) (lf 131404458762415) (lf 131404458762415)) (node (lf 5167947789) (lf 783718701655769128) (lf 5167947789) (lf 5167947789)) (node (lf 128108608659657) (lf 114358605185036) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1261038683667218452) (lf 3473729) (lf 108856349261866) (lf 1261038683667218452)) (node (lf 1515699) (lf 900827140743299136) (lf 1515699) (lf 1515699)) (node (lf 12544308438262509879316) (lf 1144013269855240244) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773255855) (lf 666610814203101198) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 999903581552459918) (lf 3285391) (lf 8707854102468317904964) (lf 999903581552459918)) (node (lf 33538661785629) (lf 123154631360608) (lf 33538661785629) (lf 33538661785629)) (node (lf 14967070875) (lf 9529876494) (lf 14967070875) (lf 14967070875)) (node (lf 2040055) (lf 1153049057486176270) (lf 2040055) (lf 2040055)))) (node (node (node (lf 11074117765) (lf 70927023611969) (lf 96768029491236) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 878297595452440606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399367) (lf 900805694897848348) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 1071964475467087940) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 3244315) (lf 129757136912476) (lf 1812111379)) (node (lf 62126769446959) (lf 1035935128356700206) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 837764096207568940) (lf 5436465223) (lf 5436465223)) (node (lf 7315742763) (lf 9445471633052583362572) (lf 7315742763) (lf 7315742763))) (node (node (lf 85232590957988797898440714) (lf 3260747) (lf 1071986461069115434) (lf 85232590957988797898440714)) (node (lf 3825639465) (lf 1135014321366990912) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248672278) (lf 9298167925027583557696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13577380161132323242064) (lf 108861181181966) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 88253503491431971867082756) (lf 3424633) (lf 9445795924111591833670) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 1135032459752079460) (lf 8523341871) (lf 8523341871)) (node (lf 105181121517887267174711324) (lf 10335739930) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056315) (lf 114359142055956) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11342651527) (lf 141304358969537) (lf 14764703786) (lf 11342651527)) (node (lf 59926672416805) (lf 1144021518340046878) (lf 59926672416805) (lf 59926672416805)) (node (lf 647245) (lf 9371972895929856196636) (lf 647245) (lf 647245)) (node (lf 130307766132901) (lf 135805659840622) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 83418980840616371656237060) (lf 3522857) (lf 936838887815594020) (lf 83418980840616371656237060)) (node (lf 105564995961000) (lf 1008905281906409524) (lf 105564995961000) (lf 105564995961000)) (node (lf 13893165199) (lf 7379508373079091216430) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930605) (lf 882782497342455820) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 51129237069837) (lf 3178845) (lf 1044949474571059248) (lf 51129237069837)) (node (lf 12416524441) (lf 1144024269602144328) (lf 12416524441) (lf 12416524441)) (node (lf 14430052505) (lf 1135030259722092640) (lf 14430052505) (lf 14430052505)) (node (lf 2056419) (lf 882783596853936142) (lf 2056419) (lf 2056419))) (node (node (lf 125906229502117) (lf 3473791) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 1135043454868357240) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69825498701911) (lf 13154803780) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727732019261) (lf 8117360107336654782484) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 96767358402586) (lf 1106053)) (node (lf 15503581351) (lf 1143997877564981272) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 9371702679952213475356) (lf 1859779) (lf 1859779)) (node (lf 9371950412022486253726) (lf 15838666860) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 81000834017453136196747268) (lf 3547567) (lf 14898937916) (lf 81000834017453136196747268)) (node (lf 61026184060971) (lf 878297596391964716) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925315) (lf 9150422816960100646942) (lf 1925315) (lf 1925315)) (node (lf 128108608643271) (lf 693631312455745548) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5838725143) (lf 3359035) (lf 8191291207615796346916) (lf 5838725143)) (node (lf 828761849185206420) (lf 1008913531397734458) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107619411) (lf 7822284277342989189172) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574827) (lf 8191345237617185357836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 52228882915343) (lf 3424615) (lf 140753058660412) (lf 52228882915343)) (node (lf 33539064504365) (lf 117657073221718) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869851) (lf 98415686418444) (lf 6241869851) (lf 6241869851)) (node (lf 16712114357) (lf 8781532962685419290638) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1089541) (lf 9445881518900173848766) (lf 8707655920994969059354) (lf 1089541)) (node (lf 101716705222821) (lf 1008892087766876188) (lf 101716705222821) (lf 101716705222821)) (node (lf 127007083520135) (lf 9150368772665060474908) (lf 127007083520135) (lf 127007083520135)) (node (lf 141302345474257) (lf 135803645329450) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 927837191354310794) (lf 3227925) (lf 15570878534) (lf 927837191354310794)) (node (lf 855780697969049742) (lf 1144008872681259052) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432133) (lf 900812291967615016) (lf 14027432133) (lf 14027432133)) (node (lf 136904835899593) (lf 129751768203276) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893333) (lf 3195205) (lf 140746078781482) (lf 10268893333)) (node (lf 2023609) (lf 963877535526600768) (lf 2023609) (lf 2023609)) (node (lf 14295916693) (lf 9298023806540972556346) (lf 14295916693) (lf 14295916693)) (node (lf 1144045712696787118) (lf 8707529813608332689422) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 2885984291) (lf 3457393) (lf 8781713136357328388164) (lf 2885984291)) (node (lf 95507501207548606221221916) (lf 1135030260728823904) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1810525) (lf 806241099852414990) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 84672327663636) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221798021) (lf 70926889525345) (lf 114360215797796) (lf 13221798021)) (node (lf 26941055131685) (lf 878307491057238046) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646791) (lf 954848890426392604) (lf 1646791) (lf 1646791)) (node (lf 59930162274341) (lf 1112519963132674118) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10403111059) (lf 3359007) (lf 129757271130206) (lf 10403111059)) (node (lf 62126769446957) (lf 1135014320159031342) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 9298023798844391161900) (lf 6375989319) (lf 6375989319)) (node (lf 8255266859) (lf 936825693676060684) (lf 8255266859) (lf 8255266859))) (node (node (lf 102815008776339) (lf 3211601) (lf 1062946276330930224) (lf 102815008776339)) (node (lf 4362543129) (lf 1008916277022687304) (lf 4362543129) (lf 4362543129)) (node (lf 14967038151) (lf 1135012667536048192) (lf 14967038151) (lf 14967038151)) (node (lf 13577380161132188794928) (lf 15570419726) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 88255274414894044227608580) (lf 3539321) (lf 9445723872015111913552) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 126456924340326) (lf 12953575583) (lf 12953575583)) (node (lf 123709890928797) (lf 11006828580) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 129752305074196) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 92369178378372) (lf 141304224555201) (lf 15972810794) (lf 92369178378372)) (node (lf 33538124849165) (lf 878304193193394216) (lf 33538124849165) (lf 33538124849165)) (node (lf 876623) (lf 1144000075715706908) (lf 876623) (lf 876623)) (node (lf 134706081079493) (lf 8190993956846249820172) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 86321931657349) (lf 3260715) (lf 7231916400593078714404) (lf 86321931657349)) (node (lf 1482931) (lf 1035935128759353396) (lf 1482931) (lf 1482931)) (node (lf 1712209) (lf 9150449847353957941294) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 1071933684510588940) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 51131384569877) (lf 3293533) (lf 8781641067768174051376) (lf 51131384569877)) (node (lf 34638710399003) (lf 1008922877850550356) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101239449) (lf 9372081019704308629600) (lf 15101239449) (lf 15101239449)) (node (lf 1859763) (lf 1071934784022069262) (lf 1859763) (lf 1859763))) (node (node (lf 8412490009117514285188) (lf 878287699444989976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806492703664571351088) (lf 1144052856904466556) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 69825364418591) (lf 13959299123) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 999880487445430292) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634616894) (lf 114359544709146) (lf 1597573)) (node (lf 26940786663461) (lf 774704907143184412) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 7084324429206577840156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 70925010329681) (lf 17181335680) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 918828891447050372) (lf 3244301) (lf 17180917820) (lf 918828891447050372)) (node (lf 34637770743823) (lf 900827139401121836) (lf 34637770743823) (lf 34637770743823)) (node (lf 8634058124478226382986) (lf 9298167906335885885470) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 131407143526599) (lf 1044919785340747788) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14429659287) (lf 3244349) (lf 1044956070835617828) (lf 14429659287)) (node (lf 1098977826827436180) (lf 102263910432826) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430134419) (lf 8265042163909842763828) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 1044957168736649228) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 105014032031887) (lf 3195245) (lf 8707755023276515573828) (lf 105014032031887)) (node (lf 68723570860077) (lf 1135024763170685014) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107586587) (lf 1112503466565697548) (lf 6107586587) (lf 6107586587)) (node (lf 16443547861) (lf 8117504219226196017166) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483200005) (lf 70927023841393) (lf 1044942876024799258) (lf 2483200005)) (node (lf 15637749925) (lf 85771236016156) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 7084360458003596869660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106993846205060452603936802) (lf 135805524607018) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 5436219407) (lf 3375385) (lf 120960238452816) (lf 5436219407)) (node (lf 8781505959783715618958) (lf 878307492130979886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738501) (lf 783720900679024684) (lf 14832738501) (lf 14832738501)) (node (lf 1117020816129425608) (lf 738667308729532428) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1515673) (lf 3342661) (lf 936857579513495594) (lf 1515673)) (node (lf 1564839) (lf 1026927930309902400) (lf 1564839) (lf 1564839)) (node (lf 14832803989) (lf 9150593969139103825978) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946225) (lf 6493947546356924235790) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11208532131) (lf 3391859) (lf 8781587036667273412678) (lf 11208532131)) (node (lf 1564735) (lf 1144037459983581280) (lf 1564735) (lf 1564735)) (node (lf 68725987057749) (lf 98416223289364) (lf 68725987057749) (lf 68725987057749)) (node (lf 1693423836756623416) (lf 8117261028144852451348) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1237127) (lf 70926621089857) (lf 129753378816036) (lf 1237127)) (node (lf 33538124898341) (lf 1026927928028200990) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399365) (lf 8265105201110486532124) (lf 14027399365) (lf 14027399365)) (node (lf 13134604257418382180388) (lf 127557308440656) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 29139004497941) (lf 3309861) (lf 15973810286) (lf 29139004497941)) (node (lf 7583703081) (lf 864790093830291508) (lf 7583703081) (lf 7583703081)) (node (lf 6375989263) (lf 8265096202707324796972) (lf 6375989263) (lf 6375989263)) (node (lf 16040943843) (lf 1071933684510441484) (lf 16040943843) (lf 16040943843))) (node (node (lf 8043618172539944263818) (lf 3391829) (lf 1044942877501194288) (lf 8043618172539944263818)) (node (lf 8120639513) (lf 109958679560203) (lf 8120639513) (lf 8120639513)) (node (lf 15101255893) (lf 9372081002112122585152) (lf 15101255893) (lf 15101255893)) (node (lf 2023669) (lf 738668407033200654) (lf 2023669) (lf 2023669))) (node (node (lf 99517413499043) (lf 3391869) (lf 1071984268622544976) (lf 99517413499043)) (node (lf 17114325179) (lf 1144040758518464614) (lf 17114325179) (lf 17114325179)) (node (lf 8265136760400524181660) (lf 11811577904) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980598971) (lf 7674584206371291693076) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 109962438312070) (lf 9482770506747171569856) (lf 108863462883376) (lf 109962438312070)) (node (lf 97318390243469) (lf 1008898684836642856) (lf 97318390243469) (lf 97318390243469)) (node (lf 876635) (lf 6420223629252828135454) (lf 876635) (lf 876635)) (node (lf 9003074085041039229124) (lf 666609713483513868) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 117110136316053) (lf 3440943) (lf 8781442902787499622436) (lf 117110136316053)) (node (lf 1482805) (lf 1116999922052169780) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 963865985285799982) (lf 7583965257) (lf 7583965257)) (node (lf 139104127639781) (lf 8117450174931155845132) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 121506572230797) (lf 3318163) (lf 8781713125362212110384) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 1035944475614822484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950537) (lf 9372081032898448162936) (lf 16711950537) (lf 16711950537)) (node (lf 8121131109) (lf 8191147080333092323342) (lf 8121131109) (lf 8121131109))) (node (node (lf 1368103) (lf 878300893584719896) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119024) (lf 7822284261949826400280) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 105785658228184424395685918) (lf 14764703795) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224768221) (lf 1044942875622146068) (lf 141304224768221) (lf 141304224768221)))))) (node (node (node (node (node (lf 286727) (lf 139104664527069) (lf 8191291198819703324692) (lf 286727)) (node (lf 11342766243) (lf 1026904287253135384) (lf 11342766243) (lf 11342766243)) (node (lf 1597507) (lf 711654510547943452) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 16577708126) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 352267) (lf 3227907) (lf 129754184122416) (lf 352267)) (node (lf 129754184655012) (lf 92368305782824) (lf 129754184655012) (lf 129754184655012)) (node (lf 1925325) (lf 8486285987109820284958) (lf 1925325) (lf 1925325)) (node (lf 9003074085041038983332) (lf 8117234002149041668108) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7822230218758660702340) (lf 3473717) (lf 8117450188125295378468) (lf 7822230218758660702340)) (node (lf 64325524299813) (lf 864793392365174842) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912791199944) (lf 1135002771931398190) (lf 114912791199944) (lf 114912791199944)) (node (lf 1135037413930598572) (lf 1044943974596919308) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 120956816408716) (lf 3309923) (lf 1071964470836232252) (lf 120956816408716)) (node (lf 1126004372998078618) (lf 1135023663659057236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867253227672) (lf 9396215820) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389566517) (lf 127552878772238) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204363) (lf 141304358887615) (lf 130852219371546) (lf 1204363)) (node (lf 1333096279248805926) (lf 878304192388087836) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 8412670172895966150788) (lf 9297933718055750565916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212113) (lf 936847139790258212) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 5301854223) (lf 3211535) (lf 15570862148) (lf 5301854223)) (node (lf 97318524477583) (lf 1026927928967725100) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448781) (lf 7895990182247599030312) (lf 5436448781) (lf 5436448781)) (node (lf 9076870068535266164902) (lf 9395732492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14429642887) (lf 3375425) (lf 882802288551657514) (lf 14429642887)) (node (lf 516119) (lf 1144016569262653498) (lf 516119) (lf 516119)) (node (lf 51132995510293) (lf 9298167918430513791028) (lf 51132995510293) (lf 51132995510293)) (node (lf 110621361574202983892762670) (lf 5682263785514463297550) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 855771350710796430) (lf 3162479) (lf 8707800059272789360708) (lf 855771350710796430)) (node (lf 35738221912093) (lf 1035951068926492768) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846135515) (lf 1062947927746248716) (lf 16846135515) (lf 16846135515)) (node (lf 1040503) (lf 1044957168870866958) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1351813) (lf 70927023808577) (lf 8781587012478017601562) (lf 1351813)) (node (lf 8560118009301034123428) (lf 1144000076588236828) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614661) (lf 9297996768450533867548) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504007331) (lf 107764152565820) (lf 15504007331) (lf 15504007331))) (node (node (lf 149538950479884) (lf 3522841) (lf 140751448047696) (lf 149538950479884)) (node (lf 3288719401) (lf 1008913530592428078) (lf 3288719401) (lf 3288719401)) (node (lf 15906480269) (lf 9297969755648862617644) (lf 15906480269) (lf 15906480269)) (node (lf 1117020815994978472) (lf 1044925282898968588) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 85231410240267290920763402) (lf 3162443) (lf 1071971067906097194) (lf 85231410240267290920763402)) (node (lf 9076653869361316282518) (lf 1116998270033264704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9003002017000365523092) (lf 9372062984415078187066) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084186161) (lf 96766553096206) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 55528357437477) (lf 3252619) (lf 8781650087062056714310) (lf 55528357437477)) (node (lf 4228341807) (lf 125357412712548) (lf 4228341807) (lf 4228341807)) (node (lf 105180088500219139439820828) (lf 1153019920830693396) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249018041) (lf 9932603412) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 13355835527) (lf 141304359002337) (lf 13153894442) (lf 13355835527)) (node (lf 59926403964941) (lf 1116999920575774750) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712329) (lf 1026906484464451612) (lf 1712329) (lf 1712329)) (node (lf 125909316706469) (lf 1112519963803762768) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 83418980732527781374738436) (lf 3424553) (lf 792723697592254500) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 954870335466537012) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448463) (lf 9371954890327439704108) (lf 14027448463) (lf 14027448463)) (node (lf 68726792478765) (lf 1044931879968833548) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 33537051025429) (lf 3473751) (lf 1044943977012838448) (lf 33537051025429)) (node (lf 12953526441) (lf 1135017066589290568) (lf 12953526441) (lf 12953526441)) (node (lf 16711950551) (lf 1135017065582559304) (lf 16711950551) (lf 16711950551)) (node (lf 2056439) (lf 8707601871202370748430) (lf 2056439) (lf 2056439))) (node (node (lf 125905692598437) (lf 3383707) (lf 1071986469256413292) (lf 125905692598437)) (node (lf 1581121) (lf 138551552344176) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1466428) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 127553281277972) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 548883) (lf 1153060609606910172) (lf 1071984264596013076) (lf 548883)) (node (lf 11745419427) (lf 1116999920173121560) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 7379454319987958022172) (lf 1614019) (lf 1614019)) (node (lf 9371954918371161194654) (lf 2023656) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1155085) (lf 3326211) (lf 13288128572) (lf 1155085)) (node (lf 1062946280693858444) (lf 1134999474403246120) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925327) (lf 7379508364282998194206) (lf 1925327) (lf 1925327)) (node (lf 13208400238163494748198) (lf 84671790792716) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 2080579607) (lf 3408183) (lf 1044943976207532068) (lf 2080579607)) (node (lf 93091568007182266614972436) (lf 954870335869190202) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1728595) (lf 9150422829054728552500) (lf 1728595) (lf 1728595)) (node (lf 1135037413527748780) (lf 8707800028486463782924) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 17044242358287) (lf 3506533) (lf 1071977664975962172) (lf 17044242358287)) (node (lf 35738222026797) (lf 1008923973604081750) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376104027) (lf 135799081615372) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 8191237152325639897102) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597587) (lf 9445881521099734106334) (lf 7231916395095520575514) (lf 1597587)) (node (lf 11879653543) (lf 900827138327379996) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 7822203199355556839452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490641) (lf 107764152565802) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 783713206178758790) (lf 3522833) (lf 114362497499206) (lf 783713206178758790)) (node (lf 131403519221903) (lf 1116987274916986924) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315628109) (lf 837761897184313384) (lf 7315628109) (lf 7315628109)) (node (lf 128108608659625) (lf 120955675049996) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1261038683667218452) (lf 3522881) (lf 15569748010) (lf 1261038683667218452)) (node (lf 1564857) (lf 954868683447631936) (lf 1564857) (lf 1564857)) (node (lf 12544308434414017740820) (lf 8265006138411358617658) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1144045712696983758) (lf 7231790287708884205582) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 999903581552427150) (lf 3309935) (lf 1044957172494745668) (lf 999903581552427150)) (node (lf 68723570810925) (lf 123158389456992) (lf 68723570810925) (lf 68723570810925)) (node (lf 14698569883) (lf 12013649934) (lf 14698569883) (lf 14698569883)) (node (lf 2089207) (lf 8781713106670514438158) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13221601413) (lf 70926889590897) (lf 11006345252) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 878300893987373086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128107132035271) (lf 9150485866255372320796) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930162520133) (lf 936857586157355078) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 5570256915) (lf 3277083) (lf 130856648556636) (lf 5570256915)) (node (lf 7583703087) (lf 95666840666158) (lf 7583703087) (lf 7583703087)) (node (lf 6376005711) (lf 9297996777246626889772) (lf 6376005711) (lf 6376005711)) (node (lf 8255299691) (lf 792710503452721164) (lf 8255299691) (lf 8255299691))) (node (node (lf 87421711769747) (lf 3293515) (lf 1153051255569743914) (lf 87421711769747)) (node (lf 3825639449) (lf 1144019867797536832) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419007622332438) (lf 9371954901322555981888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13577380161132323242032) (lf 114358739402766) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 88255274414894044227608610) (lf 3449251) (lf 1044956073788407888) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 1135032463510175844) (lf 8523341855) (lf 8523341855)) (node (lf 105181121531399715324264476) (lf 16577151002) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8523849851) (lf 120956211920916) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13490135175) (lf 141304358772929) (lf 14898937898) (lf 13490135175)) (node (lf 33538393350157) (lf 878296496611885096) (lf 33538393350157) (lf 33538393350157)) (node (lf 745549) (lf 9371981903129110954012) (lf 745549) (lf 745549)) (node (lf 134705812644037) (lf 5460875833932270125068) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 86321931657363) (lf 3162411) (lf 1062939679261016100) (lf 86321931657363)) (node (lf 105564995944616) (lf 1008913530995081268) (lf 105564995944616) (lf 105564995944616)) (node (lf 16040845519) (lf 9150395804158429397038) (lf 16040845519) (lf 16040845519)) (node (lf 68726792429613) (lf 936825693676208140) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 51131384569883) (lf 3195229) (lf 8707800048277673082928) (lf 51131384569883)) (node (lf 16711622825) (lf 963886877818667092) (lf 16711622825) (lf 16711622825)) (node (lf 16711868569) (lf 1144037459111051360) (lf 16711868569) (lf 16711868569)) (node (lf 2056403) (lf 936826793187688462) (lf 2056403) (lf 2056403))) (node (node (lf 125906229436549) (lf 3506559) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664705601592) (lf 1135043458626453624) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 53332690001951) (lf 16577495108) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492573) (lf 8707655917696434176020) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 1138821) (lf 70927023726687) (lf 10335256602) (lf 1138821)) (node (lf 15503515783) (lf 1144021517937393688) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 6420241642551826022428) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 16577822828) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3383707) (lf 1900604) (lf 112711552966797)) (node (lf 61026184060943) (lf 878300894926897196) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 8486367051903113101342) (lf 1925339) (lf 1925339)) (node (lf 131407277777095) (lf 7231817308207136849932) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10268893331) (lf 3440955) (lf 1044949473765752868) (lf 10268893331)) (node (lf 1098979476296319140) (lf 1026922978950807610) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5839151123) (lf 8265006135112823734324) (lf 5839151123) (lf 5839151123)) (node (lf 69826572574823) (lf 1044956069225005068) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10551960982613777399830) (lf 3457383) (lf 7674737355146901635140) (lf 10551960982613777399830)) (node (lf 33539064504349) (lf 117660831318102) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376087635) (lf 882803942651101196) (lf 6376087635) (lf 6376087635)) (node (lf 16980549861) (lf 7674737325460087685134) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1409392645) (lf 9408965512754617893054) (lf 882790193923850266) (lf 1409392645)) (node (lf 11879653541) (lf 1008913529384468508) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093634) (lf 9297942725255005323292) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248821457) (lf 15570722858) (lf 17248821457) (lf 17248821457))) (node (node (lf 7600842271574514024582) (lf 3277077) (lf 129755660517446) (lf 7600842271574514024582)) (node (lf 1071961176731410598) (lf 1144021519279570988) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832771277) (lf 954855487496159272) (lf 14832771277) (lf 14832771277)) (node (lf 136904835899561) (lf 130851279847436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1253527) (lf 3227973) (lf 936856480001851434) (lf 1253527)) (node (lf 1564851) (lf 1008911878976176192) (lf 1564851) (lf 1564851)) (node (lf 121510330785989) (lf 900822187572265018) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144045712428351662) (lf 8781316789903305113614) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6644080675) (lf 3482023) (lf 8191291226307494019142) (lf 6644080675)) (node (lf 95509714830349899919622172) (lf 1135030259721961539) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332555817045) (lf 936847138313863182) (lf 53332555817045) (lf 53332555817045)) (node (lf 1693423836756623476) (lf 6493947549655459119124) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1105927) (lf 70926889525313) (lf 120957285662756) (lf 1105927)) (node (lf 33538393350187) (lf 900827138461597726) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638012103) (lf 9150539909450900865052) (lf 15638012103) (lf 15638012103)) (node (lf 64328208785445) (lf 990906279244038224) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 14161240211) (lf 3178789) (lf 130856782774366) (lf 14161240211)) (node (lf 7583703085) (lf 1144009972192886830) (lf 7583703085) (lf 7583703085)) (node (lf 7449731143) (lf 9371810775139363586092) (lf 7449731143) (lf 7449731143)) (node (lf 16040960235) (lf 999876089398771724) (lf 16040960235) (lf 16040960235))) (node (node (lf 120409073901723) (lf 3244369) (lf 7305793455477668479024) (lf 120409073901723)) (node (lf 8120705081) (lf 1008916280780783688) (lf 8120705081) (lf 8120705081)) (node (lf 14967038103) (lf 1144019866925006912) (lf 14967038103) (lf 14967038103)) (node (lf 1007733) (lf 129751902421006) (lf 1007733) (lf 1007733))) (node (node (lf 95119098552483) (lf 3187075) (lf 1044957173300052048) (lf 95119098552483)) (node (lf 17114341567) (lf 1117019160754192486) (lf 17114341567) (lf 17114341567)) (node (lf 139103322218653) (lf 16577232932) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 130851816718356) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 109961364422788) (lf 141303956119745) (lf 17180917802) (lf 109961364422788)) (node (lf 59927477723173) (lf 864783496760524840) (lf 59927477723173) (lf 59927477723173)) (node (lf 647179) (lf 9298275991627431346204) (lf 647179) (lf 647179)) (node (lf 134706081079461) (lf 8707502790911056789516) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 99516339658901) (lf 3309867) (lf 7674638258362913259556) (lf 99516339658901)) (node (lf 1532083) (lf 98965375549492) (lf 1532083) (lf 1532083)) (node (lf 7583965263) (lf 9298023799943902789678) (lf 7583965263) (lf 7583965263)) (node (lf 110016824881924623630434348) (lf 1152998479011217420) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 51131384569869) (lf 3342685) (lf 8707863098672456384560) (lf 51131384569869)) (node (lf 33539064422427) (lf 1026937272601968724) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711852233) (lf 1135043453861691504) (lf 16711852233) (lf 16711852233)) (node (lf 9224480056518695862450) (lf 7231916388498450808846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8412526037914533249156) (lf 878294296514854936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744817) (lf 7084252369413516525592) (lf 141300197744817) (lf 141300197744817)) (node (lf 105785658228184424664186958) (lf 13960110160) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419772) (lf 127553281425428) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1138823) (lf 141304358985967) (lf 120956614574106) (lf 1138823)) (node (lf 10920724719606218145828) (lf 878296495806578716) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 97926681115943859833552900) (lf 7822194192156302082076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 70925010313297) (lf 17181892736) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 918828892453707914) (lf 3260685) (lf 108864805060676) (lf 918828892453707914)) (node (lf 61027123585067) (lf 954870334929666092) (lf 61027123585067) (lf 61027123585067)) (node (lf 1679437) (lf 9298185920734395400222) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 8781343810401557757964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10671546515) (lf 3277117) (lf 8707854084876131860516) (lf 10671546515)) (node (lf 516153) (lf 107214866874426) (lf 516153) (lf 516153)) (node (lf 14698569875) (lf 900818889037381684) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332567834702) (lf 8781650055176219508748) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 122606218076303) (lf 3244397) (lf 8781541999571487998020) (lf 122606218076303)) (node (lf 68723570860061) (lf 1135024766928781398) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255135771) (lf 990890333708189708) (lf 8255135771) (lf 8255135771)) (node (lf 16443547829) (lf 8707800029585975410702) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 70927023841377) (lf 8117504225823265783834) (lf 4630683653)) (node (lf 12416589993) (lf 107212853608476) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 7084387479601361141788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023779) (lf 882803945067020336) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219405) (lf 3408153) (lf 122059750096976) (lf 5436219405)) (node (lf 1071961176664227982) (lf 900827139535339566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480325) (lf 9371729710346070769708) (lf 15906480325) (lf 15906480325)) (node (lf 1117020816129425576) (lf 7231862344203410636812) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1269787) (lf 3162439) (lf 1062958370958917674) (lf 1269787)) (node (lf 1564823) (lf 1035933476740448320) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 9298167921729048674362) (lf 16443416773) (lf 16443416773)) (node (lf 70926084202577) (lf 693632411967373326) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 15235063971) (lf 3424627) (lf 9445669823322025230406) (lf 15235063971)) (node (lf 4362592315) (lf 1144037459110920259) (lf 4362592315) (lf 4362592315)) (node (lf 53332555767837) (lf 882803943187972116) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018101) (lf 1044919785877618708) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1368199) (lf 70926620958785) (lf 130852890460196) (lf 1368199)) (node (lf 24741897609229) (lf 1035935127282958366) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 9371909845535072895004) (lf 15638012101) (lf 15638012101)) (node (lf 130307766132963) (lf 135805256990800) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 46731190542357) (lf 3326245) (lf 17181769856) (lf 46731190542357)) (node (lf 7583834161) (lf 878307492533633076) (lf 7583834161) (lf 7583834161)) (node (lf 7449731087) (lf 9298113870836938735660) (lf 7449731087) (lf 7449731087)) (node (lf 16846282987) (lf 1152998479011069964) (lf 16846282987) (lf 16846282987))) (node (node (lf 8043618171440365453450) (lf 3490133) (lf 8707746005082144538672) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 109960491827272) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 963880278936961096) (lf 14430150857) (lf 14430150857)) (node (lf 2056437) (lf 6493992582353198022670) (lf 2056437) (lf 2056437))) (node (node (lf 125905692565667) (lf 3416479) (lf 8781713142954398154832) (lf 125905692565667)) (node (lf 12819226783) (lf 1144040762276560998) (lf 12819226783) (lf 12819226783)) (node (lf 9298167940976811344028) (lf 12013928496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816747) (lf 8117306064141126238228) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 109962438312068) (lf 1157564759124213952) (lf 114361021104176) (lf 109962438312068)) (node (lf 130304007577765) (lf 1008913530189774888) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291233317385855844362) (lf 756691606333358110) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9003074085041039229092) (lf 6493920523659648335884) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117110136348821) (lf 3457327) (lf 882795691481989156) (lf 117110136348821)) (node (lf 33538930286629) (lf 1135006071473012788) (lf 33538930286629) (lf 33538930286629)) (node (lf 7584096337) (lf 1008901981559586862) (lf 7584096337) (lf 7584096337)) (node (lf 130307900350637) (lf 8191237151226128269324) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 121506572181645) (lf 3408225) (lf 891820483057057852) (lf 121506572181645)) (node (lf 94905178124557991190806554) (lf 116557561593940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101141145) (lf 806222408020246540) (lf 15101141145) (lf 15101141145)) (node (lf 8121131093) (lf 8707655914397899292686) (lf 8121131093) (lf 8121131093))) (node (node (lf 3154452519) (lf 864774700667502616) (lf 3154452519) (lf 3154452519)) (node (lf 140750441922744) (lf 6420178592157042720796) (lf 140750441922744) (lf 140750441922744)) (node (lf 123710025195679) (lf 14765416540) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180253) (lf 8191246162823429537812) (lf 139105067180253) (lf 139105067180253)))))))
set_option maxRecDepth 524288 in
private def p40423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d9c41f8b6b07ae045a3e1c1c9069a0bf40138017020e1f0c88e8a108f870bc43d5811101c20c3c7ef89010c36225c3e14903891200ac00b842705fa009c5b98ba303922b045aa8583020e280c0708fe0917f00ac2448017084e0d34178890d150e2dcc5d18bb503920e941858903112222fc5608b550b064a440888b0d81c204ba543c90d0056122400b8427069a21645b78bcd03922a1c948858316ce2b0620c9108950f0bc408880e117c926ee4ef88be921b122424c85db0056005c21382fd004e2cbc59b8b3b169607242de910708322cac2c18107252203847ef48c5912e26ec3ad47c392c615321c5d27b11790dc65748549005612645c785770afa0dc41b58333065e29dc1a687ad05761244046808b003e1f0c21f88c507164a44501884d142a1f5c954883287170cc4197832d069a0bc43d5808d02222a1c5b98ac116de21340988b8b117a1f5c44b838b121a2c341df832a950f044417887ab011a14443c680e1025e22f445f88971122258c481895d0a9a0c34296838d0c3649bc58948c58f562cbc59b89ff0a221e340708111025e22f445f88971122258c4ae854d0c3614b23e1cb8f0aee15f41b887c306d60cc453b834d05fa0bc457487ad057600a400b88c503ee2a1c59789ff16761e34070811103922f96097830f252a22fa543c027002e0bf40838a8702222f945b98ba301c207247f04be5869a0bc4430813116fe2f1445f878d01c207244488903061d23160148017254a18fc22486830cfa07c438192a317ca23145a152a58c7e1a9294ac9df12052dee3f18832958308040ff8b7b15821a9c3958b7f10962e2a5cec897121a0caa574c7ad0576007c00b8ae90f960dc495282bb0f5a2ba43e5836b173a15ac95b4b9d85761eb457487cb171f0dc494a48e79256273c473499193ce26425b7cb8710b22cba574c01f002e1e545b78b8f15d12dbe00b801f16de2e3e2b5856f00f52dbe0148795002e1e440fb87930f1e29dc15d849909122dbc5c88b9d03922a3c5c785db223b16f488e52b796662e3c4308b949517218457b4a87940621845044a7785762a2c53b8a8694fb23044e7892a94ef29dc53e8a8f8b024a0a53bc7ad10c2215453b8a8f06d64ad63c787ca936b26dc4da52b387ae1f5c08bc11710654ac600f8017255f15fc03c52ad90c221245a74ad7811a291c5358ad7156a2c9c816c1410736092481652ab8ee20d1a461c359044e04c447489b711852e9e5c78ba708562d5208bc49909220234045802b0052007c00b860d022e069a942c01f002e4a12954c1a70c194a9e2c092a58afa01ea951d2a310c221545a552a3966e215c5da52a18fae203294fcb4710c22ec294ece7b253705b47e7529988ca141a462c8591759224e44988c4a52f0bdc3d787e30eed4a5600f801700f54a4e17a831686370bd418d52919406284442c89fea51f007c00b928d827601ea945d289225609e4767528984be0984774512584f6449287dc7d106f70bcc1bd50e7a1f63aec13390e6a50f11ac03c42bb88d60aea942c46b00f54a0e00f801700e94a064c889e711c549fe4268b42a4fb160403d527b93ce258a93cc7d710610aee00f82baa4ef007c22082bb802e01e215cc2b9067a0aea45bc9ad116d49d62d4815a90270bdc1c28767068d0c5617a8314901f204c3af880ea4e70bdc3ee8388a4e31e5c408876d0cfd49be17b8382a4db1e64408468787820fcc195921b124d1a063d882110c8e1a8a202c6810ec21a1a200c405065e1002935cd4f1ade21746b94d779aa635dc4208d78a4d31e7433e526790de0f5c4195265809a4812931c0f924c30224025809aa4bf0fe41fb8346a4bb155421c525b81120a0c263804d013949664cf8937938e24da92bc33d07f947de262804b02fe026a488c04f23ed23f6152832b11fa273c488443b882210ea92ac089009e130404e525397e22ec44268b46a4a309f404e48ff936e23fa08bc119022e183424c8032a49f022c059524d811602c4059807900ee04941ef836d23f948160449204a497021c126524993ae23ba923c35f07fd49162e59243913e49064d68972a47f102432a841ca47b102425586550082107247bc7970eed223644688f6a4771b5c24e52398082102420e81d3246f24ec46ec97d11b948d636b870891e327644785209a41223c2919c4e70a0d48c62d6849ca45f1b4414a824ca45b008c00d922b848601e2914c07900ee489e1b68246a44b0da420152238976141a49fc9d7127d4886011801b00f1487e39e86f4a43b1b3437a521b93ce243290cc3d3057d485e11b8078a42b23bc4eb8898a42708f403c52118972483e272850681eb0f8c3eb80f4914b275c452520d93ae2322905c8cb241327644535207934625f4450520589760272901c89d11b3271c46c520189ce02ca286c487091e1412285c50b090214328ffc5bd0f0a1fe24c0c98313011536288854c81eb1ebc3018867106503be07780f5006547f63d8820d068d47ee1ee81eb8fc60e1a0edc1db03d600ca8fcc7ab0a221e2420c854f0cba258c4f38988a3ef130421151f587860fca8f9c7af0e5647c610a86a8a3df0834351411d8ab604742c5465b8c76196a120c34b05e2072c1d0830a846309041188346a3db0d2c1c683eca3d718ec34651e9893612540f2c1d703ca00ca3dbc7a50f6d2fee1a5835517f5) (ReplayFast.packedGroup 6 0x1012545c5310eed280e3d2835115150ff608b83fd05ea0d843cd831703d2078c046927309361224384880b0fae3a6c5018b1316ce2c82501c23d06e10ff60469273022e126c24c84910912022c0158029004e005c1fe8aed0f5a0dbc3c787cb0d761adc2108b87047a2a845d68af7163a2dfc5af8bc51406106455a8aa9072a072c87f4aa195422ad45018b3710962ef25c3c36f0f1e1eb43e586b10fae202c51a85210aa22c9e41992c916070f843994ab581120b9c11e82849543005c244802b08420234939849b00521c240fc880b15421f5c4248ab517a22dac5938b0317160e54375841923092c4e5898bad170e2f82589d29f174e216c59b4aed822e2c4c5768bb1253e21241b392d317e12bb608b8e9b174e216c5768b369627045c5d68be110be3a6c5a18aed86ce4b4a550c48909361c245898aed175a2e8c55081cb072a1bac8804ba790ba217c5d64aff8276041a1fec08d01120ff42ec818694074ab493f8be887fb1e640469273022e126c2488489011600ac0148aff14061f5c406880b0a6228d45908afb14820e5c5d88491091202245f0929f06ce0f5c1fe82e70a122abc27f80911ddd28d63d7836f0f961ac435b864b0e121ddc19b833910621ccc17082b49407045c24c8491004e005c50192530f5a0dbc2bb857b0ac21f2c080860b0d623fd47f18b3710962eb2501c11709321244015801f06ce36545f287ad0aee15ec2b087cb0872182c3588ff51fc62c4c5768a3514062e9c1cb80dd1fe53fd6248801f005610e45938b03148e2e845b58a1517ba0e5c06e842b1fe53f8e4248a09172a2bdc51e8b1d01ba17b41cb8ff49b2b009c00b81010af62f965d88bf110922f8257fc027002e2f946ca81010ac62bfc74d4d958f3236547f1880c9b2b14c46ca8fe38fae3a6a6cac79917ca0234939880b1d36045c1b3849b09221224044802b003e1ebc1eb883310620ff417282e70e661c2410686af0c7e4a943bb925d0af24a447f1885b162628d45508397012236527f1cacf14122c7451e8aa9049203741cb8fe297cb2f949674117822e4a0c5f2928ea5a310ac85a5283822e4a3c422885b25060da49698be8a5631e943bf854d0f764ae44b1528fa5624a0c08b92d1251e4b561b492d387ae0ffa968c11725624b3e59b885d1759486e195921b11c54b363cd831aa59704542a652779606038c5c54e9ba4ee4a3a543c1751d3528465088a8692170da41ff41eb87ba07aa44ac89512150c36178830ca5931ebc3eb882e92b704543d2808d01161dfc288852d12b6225c4b1854f25924b2c80c844320394ac69589282a59704540ca854ca5933d3c2218f4aa58f3aac75484431d59284606d808d01122842962c0e325754b0e2eb92bea5830bd41af879b06314afe0468089030d4af6046808901be06260c48a28a54f02340448027002e061c0814b6f804e005c081808d011606a45148b2f13fe294c06f92ba95cb0234044818316de28a2511cae5254e288a95dc08d01163ca47e881951f694ae64f389c8a56f29f40964fe186b61e947f052b39fbe089a474c9b711d14aa610088c2a54f037c54352a3811a022c30181a883d7023417b81eaa53b24ac4e6c9cf13994a46576885b15ed4a3e5d68843177949de42d884517d123f605288fca23b04c4884c89313a50c7617a831c921b023417b890ca20f1f5c4054fe1844e1eec7efc8e9136e27427dec2f506be0c625f2c85b170f217c5a14ae995d23ed2545c7bb0616240e94a89ca822f023404489031516045c5c38be517db14f40c04be5811a02240138017020e06025c3c117011a02245c34bb587c6069a5c3c13b0301045e5458903022e009c00b82bb8a7a04220d6c3d5034d06a60d4833f0359045e08b82bb170d2e3e05d8fcc970f29047e9808d0112408c0b28eb29517045c046808915162dce0c18a4116df2a1c508ca1102e605a47474a87811a02245434a8b95164a3a57fc7af25652a2e5458903011a022401380170af2061c0804a8b822e240c57d808d0112009c00b8b8315fe29dc0c3810894ef023404481831482038c5458a7695ff0aec08b890317062bec947808d0112060c52080e3253a3efa481caff022e240c520808d011206025b3cbb109321244046835f07fe0f5c1ea8bf10c2229942f88b55a12a2d2e810837720dd2bfe08b8903148203dc9414a8f912a24ba481c903004e005c0b18a8f158304ec0814a8f82c6045c93b8b6312062e0c24c848901122a3c2ee857f141a037c5608e7b15d305ac7e34ac1811a3ed253bc08d011229da545c08d01122a2a547c11724ee2d8c4818b83011a02245088a8b8b7e2ec42bf8a0d01be2a1e94e8fb494ef4a747de4a11811a02247578fcf02ca407a4cbc44100f123064e788c09207007c00b89030aea15c403d490d87a20e0a481c11717c22ec43d082f510aa212494f8bed17e20d7c3eb83190a7a203208bc2bb022e2a3c1b88aed0f5a240c3e5836b15162b72481c78f15fe215457b48bf936e265a3e1c7ad0f224a9419887ca86e31eb43ca83650f95045e00f8017254e00a417e801705761eb41b887cb0f2207dc3c9878f14ee240c08b8b8710aa2dfa08bc2bb14ee2ba43d683710f961de43c8878f0f2600a417e801703ee240c45f84890056109c3af8117179a21545e24117891212642ed85490f5a072456087c30b06)) (q (ReplayFast.packedGroup 6 0xce43ba86a296df0bf40fb4b67833e406a467c9ad119d2d8e030844b08752d7e5978974969f120c2448b4785f60be40194b43a40e1bda59fc7bf0eed2cde10091ea966712cc01b8095240e1bd2597c97d1345184e02a84248c1f184c246860e9657123c24b860c90671ebc1ee8b7a87071ebc419431785ee0c6418b838300a207740698032964f0124230842496431f3c3d3883d0e36206a58ec2f501ee0d8c18c4b13811a2bee17b8afa960f091c03a495192a211fa57dc3db07052bde0458a2295cb0234044808b15ca0ddc79e8e93017640c2572c08901163da476780bb22512b7615a82150e5d2b5e0458f4701123a942448491017641fc28384692109279695c89e4933b27644ce4acf811a022c1ea8125034d06b624c808d0922022c308860b0aae06b2554c36700e90df6179837c94ef0ccc19781a694d7249c532c9e713c929863d6836f0f95294e2cd81950291291e0668148926b276449a4a41829228f69068898946b228c492893c93c71ea48f5492f925e24c44f14a29827601da482c9cf12092846070830c922b279c48a4a0d83c60a12504c5f5256127fe08a92b092b73d2c44bc0bb21410ff60b68fb8831345b48b3844322b9009e10686a4803f0ff408b8189112e2d0c00f85730f32174c4ff401f8312045c1fe8489011a022c0158027002e2dfc50685b50c6218942eb81a9147a298400f80db020616042bf856917c210845af895b1729007e046808b035229845bf849109120224015801f002e4aec06f80e314122bdc1b6857f0ad24b34210843916be07a49638bc502ca106480c4a0da57e062408b83fd112e2d0c0138017147a284408181090b021e6c4ffcbe1108e4a845f44897811a4b0c51e89ff24e62c74506880f06ce126c2448027002e0ffc508833702121e6c44b4a0d86ce0234045862507fe10040d483d305ce2984567902d155127fe2b8802b0aea28242e98799258628f424d8489011a009c00b9273101a203c58e876f0ee2225c0808af70a8e03741cb84230cd63fda0c4c3fd022e126c2448027002e062496189ff0ae61e642ba85d3254220344078771112e04045064a2387a62c4a44bc367112e0c5c0f18708941b4b0c50685d3142127fe08b818906ce4b4c08b818906ce0ff4961849b09221224046802b004e007c00b89ff142a28a417a879b2582225c93983170206078c2bf85690e1210e420083ff10160b94115834107aa1db43528ad71086288a514d2c3141a02340458027002e04245148625035228d44219277257629aa51ac08d011606a45c18afb258a2992514c027002e4b0c0848a11141b29044218a4693ff045c0c482430801225e3cb836705ea07a418b4189941a0ff408b849b09221224015801f002e225c0c48a5301ea2d3c4218b470d761ac42b985670d6e2cac21c8421167e1cbc5978b33167610ac38b8419233d062644b8a0d07fa045c24d849909221224045802b0052009c00f8017031a06245a386bb0d6215cc2b386b7165610e42108b3f165e2ccc51a8b3b08562d3c30a84190bea46620c4c897141a0ff408b8843169e1f5c0c489638ba6143e3cc880c83131f5c597850f166604540c485e70c4a4ac41a88add0f362032448c65f0eed0626597850f166614440158027093214843bf87a5011a02245938b370d5e1acc3cd8b3b16562b7420c83510f76272c448895d0a5614bc2da80db01c60622287c77f0fae1ebc3d285650ad2180459589ff10664b24593835d067e1a5c35787bb0ab62cec4e5850f083222444ae852b0a5e16d406d92bc912f28341fe8117091200ac0138017142a2d1c3d28843169e1ebc3eb80f514a628a43b087790f321e6c3cb8b2f15ba109c59d83510f76272444b896314ee20cc593833d0d4a10a45728b330aca15a459589ff020e10640708ffc95cb0454288854e94ef179c30092cb166528a607a8a5303d62c1c3eb87af09120234015801714ee2cac5b38833164e0cdc19e8b2108464a8459d85d70ba628a45978141083240f2557c903061929de2b8857f14ee18949538ae494ef15c42bf92a10bae2dba50ac7ad14ed28361fe811710ba28543d78a0d14ee2aba590c4910056007c31f92a50eee154c21c4aaf83d62c849518a65011a4b0c5208141204529de1b792b49447007c248843b16c62f5c9688b98941b1f5c3d7849909220234044802b004e007c50687970d6e1abc35c8b6317ae10ec59386250c0220245cc87030cda197c2158aaf14461ddc290853516e5288e0448e251b32097c7184a0d8fae02340448b870afa15c42bf86b317062834593862516ce4a9c0c1879b14ee288a593c7d70f5e126c2488b26970f126c24c84910912022c0158029004e28d43588b6303d62c845e48489002e00ac2118b870f321e6c5c18afb08320e348464b878fae2e1c2e9880c970f2f243eb87af011a022c5c1841916ce20cc1f18a6516d73d2c80c819521492d9e312880c966f1f5c3d7883325920cdc3498776946b1f5c3d7864b0d7a1e3c2b985670a4228d43bb8809066e18944194a15909621741fe811709361244244802b003e005c5f887ad06de1e3c3e586bb0d6216042b9856715da108c5b5843b0e5e2f7450a8b8b17422f443d4863b0f12144421581110832153c8cf89630e72225c4c486589627082417282b495db1eb435b87ca956b119c2824aa1846e) (q (ReplayFast.packedGroup 6 0x2fb6777818d1192189c25b928f225a02a426c82c109963d5c75a81a5033e09bc8128ccd21c60fa45f687eb25b24ae2666d0251c2612dc8db87fd070e0a2c66692d986ee41ca777d28f225a132c5f082c108023ad4871826f1ddd2fb62d185e117da176a96bc53d0bb50e1617b8384a51f09c446480a909b20b0494792d725a32ec40cf92d0a5af11dc23a847308da39c47a887f50dee26844d189ad12fa25cc45085cd012a148c01a803b1e96103c25a845d08414b460c3828b18454b2e3f887f521a144b646480a909ae136426592cb251e44b4967c4bb259b119c283512da1c209c40c6847508da3d6475b90cf033e1fd4813912d0ded4a3e94788c8a59702a426b84d917623d62962c3e9076d26564e78994a57709c495d52bf8a321dda712c6251c4936566ca86f6a40f18b490348c9815213344649090937b26f43ad48c98152135426688c9217d4ae623b84732571232605484cd1192430a95ec40f0982013c8fbc46108412e2e025817901a60422523c52315fd247e01181f4919309c452380a909b2133423b847508e611b485e8f4f0fea1bdc4cd89a113ae26b446488ef123e25cc5c5818d033e40740b792bd02952e2e05484cd09b23d3c52390bd23ee02242658b8b257e0edc1b9906b06ee40742d68161258700840584b8b82c605bc0ba901d17163f3295fc0a9099a135c86283e9218e209452390bd099611cc23685cb0c2e18442d684cd203a11dc23a8473257a0534006825120d54af61bb906aa3ef02a426a84cd217e291c05484d9099a132c23a846d218642f47a782710fea022c37b805b257a02c2523c0a909aa133485f8625148d38c604491f6948f02a426c84cd1c623d3c26a84cd217e133452390c2a577095c8a252b9876e052c906891a948f09c495c808909ae1334265847508da431c86287f10dee266c4eb88c9257606340cf901d23ee291a95dc5a3098a022430880b501621ca495a52b9899a0b0420090c3218e09c4777c3e91ddd38c605484cd218602a426c84cd25724aec7a784d5099a42fc236847504e21bdc4cd89d71192135c26684cb218a2f840c6819f203a38c4523cfcd02ce291a95dc0a909b2133495f92bb1e9d4afe26a84cd217d4aee054827108da11d495c86f7257613342658be1257b06340cf8ead203a05ac89652bb89ae133486252b9a57202a28dbd1b7033e2f8295cc4d9099a3d3c3f584d5099a42fc26b84cd0582132c86292a3904a4a8a95ac02509394a8e43f887906d60fec0d282b30c22125c39a40a98152423a8dbc08b17c206948db5291897a4a8a459c9d91165494e25d9290975b11a428540a981522eb492952ad867e0fea951c40f2546176a953c5430a6e46125d6d0b7175a02a43f892a70c6a42ea953d29f17594a8e2a18537238d22d64e388b4a53f12dc948c4cb15694a3e26592838c4e12dc55a527f919249de4eb893292cb273c4b24bada15e02a45d69253a16e1fd485852078f8a21e2880c05b249d2eb688084c5099e13442698089011e02a43f582c1099642dc7a690b921662eb43f881a5033e46dc85d51eb80b6010c03c51c7a30a12728dbc5a30c5220942ed860b0f6614642b0853b10fa0fec1969185093a10543bb926f0fd1461636f86dd0eed459e04580b4a20342bc05f8eaa9fc726ec8de84db236d26ee26884cf238d25764dd895c9ddf0a2c66840a98152423a5f2c4670a1520b64168610977b1d843b6881096cf1e3c40840a9977a2d9c04480a902c642bc25d804301352f5e3ee8384970f1274126c4150eed02a65eb8eef16ce02241268bbd058242bc7a68b8720d212ec05489a117ca26b480d804312e6026c7f1817d0802203c6aa4eef96ce2ef41f490bb215e2e1c25d89a1135a25cc7f14b67849a3d3405c8eaa849b423c1268bbd16ce058c04582c122012d9e8c28eef16cd4446233807896cf09345de82c1215e2e1c5af8b6722ce44428ccc36907f52f961bb8be5076e23bc4eb891a9ddf132c02d924f052209345de8eef170e266c4eb88ef17ca41a28c2c24d09962e528b3c4bb08e611b4859901b02fa3f8c85890bb227f186c2e5424d849a423a896c47708e611b44cd89a313ae25f446488a10292000404a4be98fc60e125f2c47708ea2f925eed249133509365ee84cb170e266c4eb88ef00b6493c1268be92036058c148808b08ee11d4755817702e242c47e590690b52034c127837302bd0936265805b249e2f745c389a312fa22844cd89d711de3aac148847708ea11b404a8003049a41a2523c47708e6291a888c08b220342bc816c4bb1feb026c04f804d050d3f8e265847308da142430b86350b9642c27dcc0b1002a026a777c25304d209c4888926523753a6e4d083b71d2726b448f4bdd84e209bc78448a3924a228a5dec4d31e9a022c5de8bdd099e132c5c390b3211e2d9c4cd805b13ae02cc4778be89c63168c262817f0c52389629e85dc9b33207c39a496f93b225ba6cac9a117e349042e54be988ee11d4148906917cb0ddc1274be18b462094314861097bb2f5c8c6825b22592f5e1388257227d2ef626984cb017e2eb25d8c4cb17312eb67a68eab172b02245ca4ba7881e1304027867308452e8604680d324e92e660458b9580b602c25c5c0d30b5a056a5c3c47508da42dc84782710ded2e0e3d987af0c292dfe242848116f71ecc3d7860a96e7) (ReplayFast.packedGroup 6 0x4724ebc0371481273e3c08a02938f18dc28449c58dbe3662416c4ef1059270e0428a5293831ea459b49bf84aa4a224dec165253526ee274925c936f0224928424b810e092a128c08704a11a3e3d4868e8d231ea4348468d8f521a3220dc4090835093e043824e903b021c917441f8812107a20ec40908390dfe179837e8a9b1eac2a647bd8f4a1ef23dcc7a50f711eee3d287ba8a9f1eac2a747a78f4e207240cc7a71031206e3d3881a8867102c2194147810a051a0a6c0850299052e042814a885b102c2164431881610c20a4c08502910c2e178830a861f0bc418740ab810602aa217c40b085d269e1df91ec812b020404a49a385ee2f5a4c6c94b1ddd260e27889a2929713344dd493189de2f8248cc931123123b649888ec918f24c446348af926222ba492c9cf1295223e492888e9247249449148f9924a23e246fc92511bd234e49288d29177249445d491393b2244a2d0c9830b4125a64c1896892bf260c4af498b936e2632456c9b7115925164db8944930f277c4de497d93be27724bcc9df131523ee4f388fa91ab279c46a463d92fa18f2490c97d124108164e38204910f271c4434943938e250a470c9d711c122164eb888492d7275c4d3494f93ae25e23adc9c50eb525364e1875a929726fc3ad494993821d6a31ec9870c7916864b585a088ff253423f4947929611fa489c94908fd243e4a7847e91c3251c23f432b92260caa444c90f06550816470820480272224009488f911e004a445c88b0025221e4438012910b22140095279811a022c0d452778092108a593c40f164d2c861e68b20804f1ec401352758f5e49e2576c36f15d9184e20786128f871aac3e152678f624a92900c7af24cd47ee046927482bb02340ae4159811a05620afc08d02bd05860468160887f104421f4437882210da057c08b015d02de04580b6905f1ebc4174bfb86ae2fea1c4c2f7071120de3d7883690631ebc418415b811a056a290c4130a41027e044809e814302240504099811202623e5c7ad0f9510862078420906b1ebc41a40d985f6036218cc2f506311a963d886a4a3e31ec48f846a98f621aa2350c7b10d4109063c58240a3df1ec48f746a38f621a8a353c7b10d4d10f6208843c8873104421c464b882a192a213c40f084d109620784248847103c21141c185f20702058c08b01613d060459200813b022404e409b8112026a2adc7b30ab5150e2078542816713cc0594b738ed62dca5ccc4e71731007e41c801e822f20e408b4911881e2442520c08102ca033452080948a87015425e85430cf6109a2d3c5a71e8147de1538346935f25f44d751cd897a103c29c8426a38b205c39151b7809212f4207853923ed463602881f4a05b0174816512d8d121b02816c05f068d18d6365872280ff496437a407d80fa005403f45cb8f2e202a0fdc4b70c6a142205ac7f50b9502a605a9091015213343a4918c83e707ec00d81f28167022c03282b101653f8e3cb881089ef06641a340b5815202d427b8fe309aa42fa7f1c0a9016a13dc8574f418b4a1dda777cfe309aa135c8ec44f7899a133c3a491c4816b02a405a8f41099a44b205ac4cb205a13dc05a81631346473205ac0a909ee4aec81680b5031a067c8fd8eee976311ac03b40b59762132c93b902d058218b404580b1002a008405a82b3104a4a8c30884850b5a16ac04d8b6724da06141fd836906be041a5d8c0a909ee4aec81682c105162ec40d2819f030e0b7c16e91b718394a0e1228346a05b022c16084cb0b4618a427b9277104a2f84951860b033e200c9418163205a4a7c262809b2573007424e529f9d5a05ac80e52838c52132c93b82c101524a8c5f0819f031a13dc95d9282a51f223446852838fd63bbe16f8eeea4ef49dc26b84f7218949de85784f789ee02a25b3c87f16ce2202929c7c50b153bbe8358eef2039232e4ec88caa3f7430c3fa90bca39b42f40b7901ca36f302c8c4c36707f5460636386c50c7e1aa2896d0c30e8e431a816c7b3090e058c2ee85191bee46127a0cf4123761d2c8e64f418e8e1d248df4f27881e12d421049a3811616b40cf89a291933a9c236d09302da405a054c46d01522324793489b93b2226a793c4d521293b46209849c9193232431588c908da142c23490969b2b103c02a842297db46043f7918897d3096c7684ab5956a05bc0ba8f26956b3cc40b38f40935b0bdc8fd497392e626b449c49a3a586056a477c7e1070511de3fa86f688eb49dc477446d97da2fa446480a909aa0b042368163219205dc6ca8eb088db2fb45f488c901521354236447380b6011403a446d8996432486a827108e6185c55a846d08ea09c43fa86f7134625f445084730c2e11dc75880950076142c22e90a49feb2f5c2f04bed919218c494f88c8870f0bdc1ed838697d3232405484d709b2132c5f6862b17d1365625d80891fe92fa616092831b2a2fa481684bb02c63d440ba92611e5140b67a881771ce12fa60b1808b17d240b47dc4be98b5a067c045815b02ba184441682fb17d13ee67dc817702de3a3a7dcceaf02d6407a6cac1631b2a44b47ac80890976067c7dc512da19e05bc8134d95a19e05dc75b4bed919218ac5f6447388ea11cc23687f51b293bbe1bb92b897db2fb492988c8956b12ec55a4bed815213649478f5717da4a3c1608eb504de4b42666c2f7070d)))) (q (q (ReplayFast.packedGroup 6 0x140a89fc58f227d514e2d184ef0939473602a91cca8a31864280544f87c620daa26c633284d512e12980948b7314042dc86f0a89317742f2858d0fd6511e470944593361bda4dbc04d136d492e2478b2b9656182c1f18830837306e4101924aa8871b5c382544191d2241a9e3d3c724b950fe1ed89a2a87b125c384543b8b521772a1cc4970bb950de3dc929d07d950d6025817f014150ce298853b26cd50c62d6942f82f24972a16c5a902bd4c6e277931a8b8b11fc92085c4a8571eb435f53658e1e1c243ec93648a8708e413f82ee8a6f01542a18536a85323844a952f7819a165497b48df91be2692a13c8050bb5473633c91cca84b06d40e8532b819a4caa8e3c411238d48fe0208475247d508e010807aa84316b40d7541f8c9a2dba91fc4ab247d4e669cc849ca7fb1e7c9fe541da7620b8408c8472a65f4cbc0a64bb182762ec2a0dc7dd1999505e1369416a83304ec23954178d9650349dc53e1810a1b344a888d311f24f82a0ac4c12605504e91b81d0a693135c9a45411a3ee068e0d180b0a7c34f840a4540f8d9a096c37a940d965e243aa05c4f1016150262d5849ca80f010432a841ea80b1b3447054038ab210e2a00c04b02f2026a9ffc46b00f938962d1817f1c494ff60f69292a7f71b34489536f88c64dba9fcc8250e5d4fde0bc92e6a7eb2e541ef9100a7e713c40d28b94a7e301dc09b9282a38f13ac8e353ef8d9a096c92553ed85264fae366924aa7d3061404d53e7847a07da9f2c455275713b403093aaa7c70184208845513754f7602193dca7c3003492553df898a4f760be809aa7b70d443dc53d986860ada9ebc47508394f56322843ea7a715549e586a3087d4f462f085dd0f321f643bb53cf88a62f5a9e6c7e527514f2e208845313754f264c0894ca78f0f6c0af5347807e4d1a9e2c4f1033e2e529e1c28101394f0615086e68ccb16c42d786650cea1dda9dfd24108fd232e4d788a88bf3232c2fc53bd889210829ddc04f098226da9dcc655243d4ec602d91f714a64ec29dbc13925254ed631285daa7670d1c9d8c13908e5487e365921ea50708cc94153af827a04dc1a34b878b46130c31285dd0bc214ec29887ff26ce2e1a9d6c4db11c14eae21c89dd087547de05891f7249d4da69b48094a7530f641c253a7827a0c629d2c05b25114e8e31285dca743068c0d28346a3ef0f7c8fb539f808e016c90b45378a6e4d9a9cec17b2737034c0af539982be1f941c253978b46176a9cac42108461984994539383c200ca9c8c6330bb54e3e368924aa71b13cc05844f7833a13da9c5c0d324ba178c0af819d134514b62ce859f0a5a257c4a647e387ba1f8c1c25389827240b29c3c02303ed4e165ce88e3044d4a36022928ca70701ac1a34ac181a6011429e8ac0a7031b2c38c86f4a6ff1b5c918c08d24614df62639376a6f7082415b4bd789d62f5a9bcc66b12214dde021809aa6eb22344455373898e0a0c02680a0a6e322dc44f49d7832a275a9b7c4bf26db19ac93b5323808e4c8a9b5c1010f42040a928c4f324a14da651a841ca6cf1b6c9b2c6d90eed4d8e08081030f424a4a9b0c79f063919de0f881f50cee0c629afc25f25c31b440da92e0a6bb169c3bb86db093947b636b866d23d94d263688912a31b12fc9a4402d805a07d2085d18d063104160858019020947b68f69356a6b7192c9ab53598b5e1dda9abc4c30e0a3b4640387ff0b4e3b443bb535587b2268a987c165261d4d4e36b827f0e114d1e2549346a6a313cc5ca45f992f617e29a7c4ed249d4bce0c692f2a63b012498e534d88c201da003c00708614d2e26188050e094d2633c9276a68f149c20d5345850249529a1c0550cf2109a9a0c45f08454cfe4418881267b1f5c41b533b87ba1f8c41b48918cd2224299cc86510194cde240848f0e114cd6263933380860272998c25324a94cbe467847ea65b1934384532b8b3625444698148a65314cc29f8776a64f19b438453038092150498145378a6e109a992c04d04fa0262991c23d00e94c8632a81b50df22f7492552eb807e4baa98fc51b01b14c76225806100ed4c6e412860aa63303340b48148a62f195406684ab0812021436681b508fe25444a388cf11be24dc0a481d301c6107a98ac7e7070d4c4e1a39311823e048c019530f819a0522373c0ab2412492a372c527007e12bc37386e50b9a25cc95d530d804201da985c1b5249548c62779230a6131934211530788424c163ce867ea60711842105301807a0754075864d0a46109a97fc06100654bf62b18438a5f7155421b52f991e2020c36682931226004492552f78d9a06d44478950a5eb120404d52f3852202ba978c58f25d34ba492552ef92da171a976d02d00e94bae37a925925754ba647c8950a5cf1304027809aa5cb0a3417751ed837e47b2971c98713254b86150924aa5bf163c4a852dd837a00ca96dc59502954b460b9803701294b0e333867b0eed4aee293841ea54b0124030844b00f14a8e2ca929b819a0532944c047046e01d292ec0d302b54946157924ea49b166c4eb522f89d610e28f6c6630d26192a7fac4ed00ce02da777c6cd1b330a4c1274be18d960a5c3914bd78d2e10ea59bc00701552cce22b843a94a708bc11f8346948313b403380b0940708e417749e7897a49da4efc2f71fe9277602d924c93b30204599411d8f66) (q (ReplayFast.packedGroup 6 0x3a8cac4c2611d69561e5528017005207d40448ea120ba5616133904aab0700a400b9581846e07d2abfc71b10961f54a3c557d811a552aabdc3e1106955e642095778f9e1e9aab9c2cf05be0b74ab9557590ae0fd2ab9cac916762bdc54053dba53a4f6a984d309284955c60469272aadf249cab6ca6510354bde01e92f6aad74924906824f049611f4006814caad30d54ab3c9f12acb2a3c1f94a7d94fa04aa901d20303a551663bd9458aac70f84a2b5561811a022c0d4849909222b3c43a88690c15557e24c8489011a02240c0818701fe176aaaec7d50f4d556e3ea85f10f4d2f5e2278bd6aab30f541ff52b7a56e0fca473c35311ce0882aabc365063155561b287952525554e749889eaaa3126c244808906c2078c14692930f3e1e6c382554fa4de0e24197875f252555363d080ff1f794c8613086d105424c82aa5c3d924dd55261339547896602524a3c937128d52de1ef94b6a97701e4a5d928294530114514520b832a270c90594d8aa3b16541bb951d251e51daaa2c36d068d218e1f487f310c5550e0da881caa83019c019553f8eee461420a9452aa7b277c0af54bf882252fa23cc3e908f151de3689476aa7712eca75553986c60c522fdc06712b217ec4d7847d0e3d4bee27492faaa6f155468a553580c201e2a99c4ed23ed54c624a8032aa5f09d404a5429a8521402a96c13b00f954ae3ca8b1c923f005448f55298e4226c647c89b0aa4f1384228952580c210eaa91c63f0d4111ee02d8f4088f31fcc1db400f88f2003c23d951d06ee5486468951f911a0942a8ec37702de0532a8dc4c527b954661b08314aa2f019c5eb472581a204d408345fb89da25644a989af129e17ec2fb818d0a9202dc21f82910d121c92a1ec485287954560248424aa270d4418755118fea1b2c5a1421f86b2087aa87c4b90a0d365625a8d94aa1b0214366826506ee11fc48788cf111a05340069490aa1712ec4db54eb8c5653aaa7ec46700861384a3394fc816b163c25780b4aa1344049fa94b693cf117c4f3550788c649daa60c549298106e60dc89e2a91b12dca4654a189c218c4a5055058c4e1412a81c93b165e1bc2a80c6370a1553fe3368706a9fb12eca5054bda97a025251eca3d029553ee2d1944d89865132a13c4c3284d2c361a78b0c826704542a6412b82660c8c095538380d24e0aa7cc4c108412fe65fc9098a87705f4a1d54f789c2138c2ad4d19860a3462a7ad1db08864722a79c171213134562d184e90c15312e027842697fb08843ddcfdf0f752fe61f4908697ef312c5fb80df01ba34525fbcbf717f2038c5fe54f180ce13b421c54ef92f2272aa76c015270d53ae2718504a9d3240c18754e7897a109a217c4d9085d312e5fb8c3d01c2312aa72c77f0f714b0e30183e310693d967b28f910caa3ea2660d2c300aa109a1d3c3a7075a0e6c6854c199982330c60c838d1839330e6608391072e330a8c8d191229209ec897519184ce098c8c84ccb8956128478742bb85ea0bec15d4cc1983633041d18ccaa9c7098c1379125225543a61328ece99b343a467284fd19b143a627d84ff19b5333e13c826721d1331ea718cd5198e0e3466754e3a9c6332c1cc8cc2a9c70e4c1d28cc0a81f021ca07512584ce449237dc8ff12591bce37984710df536466bf8d909c831efc4414db7946a02526dac8dd039936467208db5017636426bfcd7f017202fc6db4d7f9b3602f46bf54e1883a48dc0ea4f9f824200ca737ce6f017a3a1273bcf9f1dd239dc05e8f0e9f3f3e7c8b780bb1efd3e7e05f80b91f3d537e08f80329e03537c78684a11e01537e25684a72349537629d85a6a9b717b42a654d980b2136405554d7984630843748c26a9ab09cc75ec26d04e23af2a69c78127b553464e689b2a99f1f142358588a99b125c24694cb8f621ebc397405180a20402a64c6ad24cd531e36584d111c1531641287348bfb06342a485fca987067c5cc54c1831a1832a5fc067137505260b68595029152f692185c6a7f7021c9fd45e580b210c22efc5df090a1792a5dc123023201daa5cc07700f2082491354b780ee01e410493aea96b010c9e154b384a652c60219204a87f057ca1f815aa95f139c28254ad91a222341274b4389662d0c04a442f80b210baa55c04908964eaaa54d2a301d60e642e654a78fea173298cc595263152962339210a94725cc2e654a188a21412491c92312ed527e1bb895111f2093aa4ec8990129526e233807ca933106c4b985c6a92f12ec9bb5495898e4982a49c4a1083552463668250a91f00842d4817d02be47eca1f85e0a91b18c4282548b80ee01e408c8a52a913166c9f052f580864bd488053c3898e4f0aa43c4f32201521602d9250a907115403d856f08711c3e3be87b68e0f1c1c243870ea403085435149858fae180490048c78262188c4638984a90316b40ae547f80662d1c107834691cf239c1f9547d821e04c2a3dc7d90fb61272a3cc3cd103551de14a824ea8eb163c251890ea8e7115c0308bd6a8e31e043dd546f8faa0df2666c3d119994d3e033934ea8db1f3c40d546b8f0a0d541d28a10a8d3428c3f790a8a8cf018421c856900ed442609691090f7151964209463878a0fbaa30c3c307dd517e25a9276a8bb1dfc4239436a8b71e6c58e438782a20e1aa2cc85306ae1ee494e83eea8af1f5c1c154558972) (ReplayFast.packedGroup 6 0xe3457883911472516c50383ab06aa5544540879b07ce087c5e883cb002e20e45e282db11021f1c1f983191256036c460812a8757023400f8bcd035a49cc58b83912b3a28e210fc08d003e2f340d69273162e005c41c886910ca2cec5e48bc5071e0efc1c683ab06ae2a9457889d52aa22a3c54082db07e507ae49589cd0f7906b600f8bcd002e02349398b17043e06b45e8886715c906b610f81ad1676023400f8bcd24e62c5c1df80171072022c3ea8bc509f2454c0f544f9aae62f12248c7111035087e0d68b3b0582087c0f543ab803e2f3400b88390755087e4938a6512562734046801f179a49cc58b83bf002e20e4acd86331746087c5e883ab90ca2f241ab87bc858b14f418c421f802e20e4aae85e70be249e452d41ad803e2f3400b887510d22e8c5e89561035a296c2f8909483d7023400f8bcd24e62c5c00b8839077e0fb4162835706aa2f2410f8a068263007c5e68017107221d4434956117462f4452d80298796556a00fc017107200a40988b3b10da2f243bd81eb0756007c4f041eb8fd600a400b8131167621bc0f58b1707320e7c578955f14710eae014801702622cec4368bc90ef621bc5d181eb162e1f4441c808d01121fe42da85c1030e28e2098c02903d62c5c3e8801710720e4c1df83ab17461244503835507de5164495892902622f22248c3ab005207ac58b83bf07261244a2c8bc889232e8c3f580170932122424887c50af6160c5e28b770bb62d6428185bd09f2473a098c8c112fa47fc5bb85611722044409843ab805207ac58b8393002e20e44358ad7058a2f24495877b054727343dc421f978a2e8c24484910b062d6428184f9212100a610f8b3b05462b241d5839300510eae10f87eb002e21fc1518ac917a2087c59d83c50f9e005c41c808b0c5a2b5c93c8a5b058a249c532881b2af21c442fa82b917220b042ae856716ee51745e442c5802e18b493c8a5b15ae20e4a3042a397a2087c59d82a307560b1456b88ff28c92b5e1ab83551792160450343ab87520eac55242c5802e087c3f5887d17462cec5e887cf10720b141918355140e15ec2b78b77172247fca6d927b13b50b1610f8b3b05960b121d5c3a52aa22bc2162c017043e1fac43e8ba317a22cec1e287cf10720b145bb8ad707da47d41d54ad797a2087c59d83c50f9e005c41c8927125229944be957923fe17c41d5c39314b62c4c58b42c597462f4459d83c5002e20e42b08b910bda0fcc53587a685472a041628a390fd60a8c00b42c5843e2cec162835317a20f1400b883907560fb447fc92714ca2c845e242a3893212240468089030e060431992d6843f0a8c10f8ac885471fac1e98af70936122438282a305c6561a151c49b0922022c56e82b8843f2f443f5849b0912124414883cd178a1cd4382871b164227b447f821f054655cc56b42a385ce2a9448686ed162e09248a6421f95020b240ff82a3121a2c5c124821f15491c364f5801f939a1eda00bc017003e2f343868ecd17a11c3600b81171dbe0d9c1eb84030116005c08b8edf14462b240f58b17003e2f3424d848905ce2a943868bc50dda09248394edf802e007c5e68b3b10ae2f12766c83d178900a6abe8b16802f022c7ad80172116022405c8eb8802f42747668aa500520b04046801703c62a0476f8b172ae22434937838916262f3459d832f077a1d7c52d83ab06a60c6451c80db01ee281c08792b69dbf41dc1bb808d205100a683b8ecd154a02340148edf1676486c57895511dee2c5c1c9837707222f3451c945b250a412277bc08d2a9d3b7e0149077011a243458b875186ee40a2014c2c11d9a2a943a88b3b05c60b9c5648a811d9a2a944868b1709361224044828d2b2a1c14014919517911d463a883bf078a56623a8c2c120ee3b34552808901163b7c5788f891dee44141469551007206d43718a8103a60d4c46b83ed249224b497080bb136a1d445e251238af60402879c11102593b7e160834b07da24b44da90771d9a2a94044808b1dbe0b845648bc51f120a34ac582a10dc61d4276fc2c115022f14a1b8bc92b2a00a624484910a0e15f428440178052005c57881f724360b9c59d4ecd81123b3476f90f3211609bc89a50f384a63b34891958321e5448e76680891dbe094c24d848904f21c248a74f2587da1e049ed4ecd9d9a122424d82530e113b36129808922463b34ad18f2504b25682ad1c25304b65686ac1908aa247097c1308f249d9b022489190f304ce3b3290dc38d243550de1a9878110ba50daacfc787061956762eb959b811a02240c38a3907222322497c3570ef60e4c3e883ef125e1fdaacccb1703d62f428a9c92714ca55fc40d8ac90e220ae2572cbc52ae612242488ba30a1213fc5729152ab2f1e041855595ab164242ac9c35f2b231e6c9495195878e07fc1798bc50f4a0d6c8ca909109fe2e8c43a958b10861cfc5e8898501ea2e4452d811511f946565e28489092214242838875232a210c5e880f52b22296a8cac4692329562e044808b1f1202ec77b521b874a2c5cab88bcc959f03dc0c0421f95020234044808b2b16070c486828b162e0b0417182f3159207fc1e3959314b62b3c1ea81a71722043408c87ab140e0d6490d821eab27243458b9591814a0234045958f9e8a3d241bb8f3aab1702241465587954a561cac582792b1b097c839558b8112))) (q (ReplayFast.packedGroup 6 0x57a600680eaabcf1204af2c2870139578e15982b1275d5586278805b2ac1576e13686cd2bb557863e286c2a82f1024a0b4b6f84661a6436240d581aa0582459c8b311e24fbc00681b116de03aaaedd5db2ba1545e2d485e293bb2774a8b80430882577ea848481013a47ac11e8286aa2f545c20b92c6abbb0c440f855d3852a096cae955db97ba4c2a0e8cb2f0df1002e46c800b03a1576640b8d56abaf034c0bc8102abab05f42d4815ca9bb18cca6e5587810a561aae9d38f17ba18f2a8bd51713b9574632a826d0de9545e276844100ce10ec34d95171b2b29046ca934eab9f4ebcae6d28300f9572e3908291269d572614a872093bb277427695c7ab3a4302ae1c1ab029e00ca4eec9dd2b8557161ea83faab871104ae195091e19570e22084431e0e542602d80432a1127762208067087610e44ee8eb2a9bb1784a6e85dea73b16a49ce55c182e23f32adfc08b00b6011c5a355bd891a12042f185710bc126f64de939302e6407a9c9c9bd1f6907be0f79392ab7707cc96082ee805b00640164fb9846a0c440f9446d811e3ee423655b982ee42f2adbc26304ea43b2adac18b2ab6061a0d1d2430129018e03181a2ab67121424b870aab6301948fb55af8f621ecc033843eab5b56b40bb81731f8d56b684981711f9d4d4e04a8a350835440e256803b02d60ddc9a98094a1e344cc881826321e156ae8fe807ca4ff4d1c93f9318a26709d412f9132ab534d1c51a92d0ab4f134426690b8ab4b180c3048586ab47439430e90d6ab43186430f90d8aa3b432c0b98fd2a76347f49a782ab054e2904276841100b6022c022948f08e62d1c09c93b12a3a537e3d8843ea3fb4d3c1558a4109da521402d8243047e537c038843b08722dcc09291fca9bf08fc121934f05560a9c52084ed0822521402d808b168e4eaca8e843f0f621a04a6f559d888642d2acdce191c364ebaaccd05720da433c9c7c1b5271d4d76261935cab2f130c38284970bb556566ed8dd9275d4f6e24093daab17416c12f9070ab0f166c47053ad8b1e1b449d65583a74a04f4a0850418b2a163c820541189e2016ca08522b80b60114915558185f60bdc0af557d89a23f5aabcc0b1033247daab9c9a302bd23ee47188fb054955c62789561833e02c2aa9c0952aa60ed2aafc02101614d662d89358aabb007401881f0aab7034c0b055518f3e4a4aaa7c81724d554763d98125068d50ae3d8942aa38b136c8e2551392160bbaa6fc05b0116294c03894deaa231e5c34154f988ce543aa63c13b27494ffe12193fea943139c5ac548f826a11caa41c64d0fd61c1a51cc041147151d613d9510a72b117c9ca49dd8086277297cc25b25f14bae25792eaa64312ac990547184ae5472497c853125d330e262948e874f0e9c66149d78b36275aa37c4a5298d519e22a9466a8cb133ca3a5349810e4d229e9c4e927a51b9623e86e497c31cf45f0534384fe4d0a993c469245521b61a8886c801f0044007512584e64492667c27b199d412613f93268c7b12ac824440d881a18f2777c25b1ddd4aee01f92ba939f0bc44e74447896a111aa30c3d512151c9602287248bcb13642f2545f87965572a2ec7812a25332e2568ccaa80f12aca03543b86a251c2a1bc3cb28dd38962628e24a5a312c496852a382d24a8a03fc4ab00fe1072a1ac4c52869504e02794f8989713046254aed8f222bb29edc48f0e154ef636882508217042c0f953b980c2114476f535391421b44a8f53438986090c02393270cda4d4c0fa81bd037e123c2358023265f1b0436394830d514c5625c824308d201f4a8782e905de142c24783d3121621d438552d788d2484295bc6310a154a1605d9090a4f3138c59d521b89c2114428342bd87a60af290bc73d0e41482e11e807ca3ff1384228950ea3eb097c9744bb1808a2ec28f7c79f0cf926ee20889ba96072c0c3975195808e56028a9c63f0d5e47ba8a7c45525192e860bd8ba0a29b112c93b513588ba517a882c4b70c6252ba824c26d27713e262d193b493bf12dc31389de9def12dca504edf808e485a766c04500b62ec26cac3df056d2f460239212979b4ebc03d4bc98092118c9154bc589c210e25d1c4e909392e46221923c96ef23644794b5988ca543a59dc4b90a112c5e0788032918b019c9e747f9918a276c3fc4b1380ce4f2a57bc49d049b104c126444789c2111c2834af188b619cc6ca4ae58816163c26a88e093cf19ac4f34add897e116c335842295af13842834ac9897e4d0a552c7030bb52a0602493bc94b71314a1d415782ae4c5251cd4130839281e027853929f12786271850892fb163c9d6492988ba240e25a920e91ff0a5c90548c980b62e64a5b847a8e6f033490547318e6e123c398486dab2e240ca6947f7898e02823e3c08506ee1b4499740b58c32531c4b680b48e5b034c0ac4729882201ac96e45c18e521cb424e455da02e065484a45038f061f4437487f689f33ee4464421f8bde04ca07ec7a101fa4e9a0d6c2030e32278a098c77d003f0d6c3dc4017811a005c41c801f179a06b49398b17043e2a941c7839507362cec5788a3910e604c4aa6945b179227ac5bb8a07139a0d74a72421f803e2f3400b8839043e2cec4398bc9026227ac4e683ab15025544a698af087570d6c3de4131811a007c5e6927302622c5a10fc01f179a06b40469273162e) (q (ReplayFast.packedGroup 6 0x11ac991807d209a086caef5657817e0792b2ac7c50d8d594e2a48584a1df09ac12c90eeaca3019c276843b1b2b4d3c10a8d949667019c599564f84a60262b26c4db2b0d592e1bb9476ac93016c057472b8e561afa379cb5f0de558a639d962896674d3c6ca82151665591e3d987af0c1d591614a86d1036a4ba2b21c913135150160439404966713b45995451899e5142b20c86924e958fe07e83190f36177ab1ec5952a190416ac88104ac770f4c15b563989561074b1bd2590df158d60688032ac671b2c4be563187d2431ab17d21d20d558b636584d711c1586e13887f5288d583e1eb8834929b05e404c45a18b42253271ace3501cd54fe3fe88032a7d572e3f28388a76b176c2b08878a75b09c4832539b8d9a096c37b4ee7810e4eb2767c55126353a6e042960e9c6b148c71a4e6387d23a6a721c6cb0ded38d62d187eb276938a64e2877693bb05e49cd49c1930e264c4e041e593ba07947678d9d1cc6390c7738e29247a010471a893a9dcf58bc72f4ecf83ca27747678de31c2e1d24ae58e1b0d96588c77355cb8e921284a4382911bb6576c773cdd72c5e383a0f2c1e51dce41fa909d3af00e93b9e0f289dd1dce484cb0d84ab20d6415491e80412b95586eb1790c0ac2f0b745a256118b365432ae1c343067a06f4ae155ff8e7a4772af6d21d1275577e0da954ea47f48fcaf555cb9276195490e54899dd657fa188c1390621484e0f292131d823b9c4ee923d127612ac32a8041243a3b52909c04703ca016c786846b24253b9e0f28f0f0086398477391db08d657b2773d62f23b507964ee8ee71d9e577c0f295cb29124132b07c59528dd572e91e80410caa24ec44695cb21121cec365807f04ee41e2af3d0151f8a063493f55cba90e0a44af59062a91327747738ecf2bbe0794b179084a7b30cfc9ec51c392762cbc37941e58e921284a4481e5238658b4ae5846b23d6082402182b72bce4fd2995c0852655553e32a8a38a38713cca4393f52c350796a448137027a12843a496112c5e470cb0b960f2a9e07949bd554f808604f409b962f2c2e04ec8f5857f0b061d247e990dd21a641c401f86cb04b601fc326963107c20f4c440954eac63434c86e82b7041e07dc1fd83190ebe1e6c41b88832a9f437c30e954eac1f58bc09e805b015e583c86e9071052a32b416c95c519e5585e7059616a91312843a496110086016c03b846b2912572cb16d10109025792b0fc65520b5579602195e4a913470c02d804300ea128411694892c1e0adc0f2d1c30086128402d840901164fd4240848b26ee02740b181e5019243748699071212e021caf990232a36432c2c780b4ac1f08b411d804300b6102404592f5220202bc0b18481091602745a381e509ee032481190dd21a641c484b95f38b361f1aa44c05b008601d4116823b0942102404584f3290e4d449fa8291031a382c77584f7023e583ca4496310202058caf95489808610242629377013a058c129902321a6522483856118086016c20b808b09e24404b1696112b9611aca8487650eea2d1cb0f8dd2ac370a4405993af2b2a576c6e95611827613c48808b95031a4fcc9e28417011658bcb08937b056e47ac19c820f0afe15b42bc961b2c63408c7e9927f21955846b1793f30086016c20b80b32c2257fab17c46b047a47aab16c04300b601d403b846b2c2313c48808e0b2c22572ab0bc4f326a202cc27b9616ac570e9443656298caa57eaa56d4ad028d589e32a8bc6ac4b3f7c3dc562380821954136807eac430bd417c81f6ac3f1a1432a8b5aac3b15fc2bc85daac37010c26285a326ee176c305945b24ea1f5c0fb88030cfa0934320849ca387133426791c2ac33078ca8c5617a7ea06ac5ca55df9d9e436c709804308d6577ab0ac46b23d5584e02184c52bc95836412960cac2313c49f980631dd5583e0ec81e30066120c04e560d8c5a2202affc075275e57f617a82f90eca1dd433e81f69d9f3b3c75a4eeb847608b41a34ecf93ba57f4b038ebb00821954aff8eeb0e761b2c03f89bf1d9d57fe91e893b111a57fca43528d88d64a32971c64f25c557f625089dd2c0e57f2b05c24500f9582611e8047250d581e7599605847a011c02d9286ac0704641a3431186220142b00c46b179957fe14895eb1d9d3b9e02d808b08223b9c0218b4727c957ae36682612615572e148905b2bb641c2773ceb52bd613b402d89dd2bfe3aec91e8ee728e6115c21d86892b9557fe4ee95eb094257f6750923d0082195449d921d1d4557ee365807eabf316540b7950cabef1cec8bd55f5aad6266aaf9d0cb21a6408c83890970b1e133ca8655f187b20adaae4c6d12b9121f6304887cabbb011c11d95dcabd71044adf804727c956be27695ae93bb27743d687690eba1ec422084172bd636748f58e5f047a1a1435e4e358caa12ac90e8e34abd71ecc3d8844100b610f42218df2a43b09b459786cd2bd64872af7c27108ed557e278819f2abe058290ec25b243957b6af39508abd7223446e942505924c2aae5c93b135e57ac775873b09a21b2cae555eb92762cbc75b863d1d4127764ee95eb1b3639843ba876505ea110420b808b00b6010c8f58077168e396c09d823d1b86389c342865515e60c1484855eb888637c402d808b08222d1c0218d8491bf237c37c54478d961cf4a234e9b84e21d1c3f88e9b0ded) (ReplayFast.packedGroup 6 0x5dc0b590cb1582408a4efd097095a00ecb0f841d127a228c04a816302ee05ac0b890cb20463f4c2d48ba1273a034c02283db13be06bc199813526c52d0e6db90c12d86016ca4292e51b6e00ec84b8e0b1c1e4374365873b2cd651d4b0f90cb046e4e7c9d2941920e23f4c0b88b4325e604f43f590232af216a4240961cad8736dcb6190c0a713011403c938900f95b0e6db96f4a5cb09ec13390649b6f090cb6184690a1601f42c0824325ca011cb61846900fa5bdc993805f00ba5bc412993b92dce12b401d86c723021934907841d096e36dab78d6ef05d20bbc1e9925f12155b0e97296f125ca011c121803b095a5b9cb6195c1212209ec04a889d126e1074326846b0d8e1f243e08319245a07da896d0af0bca11ac89656c3ae0a5a14b6196e7095a00ecb84864d083a24f405d88a32d1e3ca2b84d4732d0a5b0cb7392e5048612b401d80bb1e523d340b884cd012a11ac44c86c11dbe24fc344805708615c16b61803b2e0a1934b35970781763d62b82d6852d865b9c121803b01763ca47ac96932de63d6ab61c27b2d094bce01d84ad012a226490688a1111a59d497996c2ae070d1cb7182ed2e030f5c39a56f9848654d2b73c2432a5b11aca96568b87b606bab42c0bb1e914b96b4292e5199e090c256803b2d1611ac03e96e7247a24f445180952b5a4414ae056e79ba6375c82a847b054e0aac9d7568bad0a4b94a428ccf095a00ecb45923d0caa24f4b3588a321365a3c7eb568bad0a4b94a428ccf048600ec827905f1f825a4cb3590610c9a5bcab42cecd25cb5a2cb428ccf095a00ec97296e7247a24f445180952b5a5b34ae052e5ad165a1466782430dc612b401d808f008a5c0491e893d25ca228c04a816308d65bdc03e807902720084b7c9695241e12dc236958102be0f4481656f98042058c04790911bee4a7cadc902d0b520f540ad568bad0a333c256803b2d165b9c91e893d11460254ad696e12b83570484856e7ad0a333c82a84692df2142ab45d685199e090c256803b008a5c0491e8655127624cc49e9535165e229449f88a3012a5b9c0b1808f1e9e424486290af253e56e426f80590bca034c2d4815b27025a2ab80d68504864154b73c4692a595b8e15496e6ad0b333c256803b2dc602ec7a48f431e525a1491e56e3999e12b401d96e3083a24f405d88a31e9202540b1817702d63d445608f3aadc71954b7156b9a18211ecb5c905aadff142cb7ec58100f95bee2718614adf33f04ad4863120ad5bde3d887ad0d895bd605d8f54ade711acb2a56f188d64e7ab77c2f505f207c2b76c4672a595bae23394eaadd35b947a256e7855a0d1ab72c0bb20d55b8e05d8f42adc3119495b56df87fe0bb2b6ed4251e895b663188508ad7348f449d888d05225b64b5c90709b6f56b46db56db803200749cc56d985220abcaf59074adaf56a482b56d588ca5402b69c4b725312b5e2278ad6ada31194b67c62b0a155b3625b96cb88ca483aaefc2f52bbd5b262bf85dead8f057c0d556c594ca1e9ab61c377292200340a356c18c9a247a2abc55726355afe32a95eb16ee5092b5ec5b309395aee773817729395ae691e8475271d5ade233939e9c871fc472156b58b364ba2b59c20117fb0d6c5fe56b18caa58e2b57c61d0a0128d625692d1146a4aeab56c97d12655aae32a86f4a243195489056a989ba23822e2c4db0b895a9e3f78e42ad4b24e445b80ecad471a1436153a78f3e4e9a23fc47f2d4349042e6569f80c210f22e2c7ef0d9612b404084090c36163c4be85c513361064b4d569d825203b2b4dc6cb0e721bc2b4cc7ef0de15a5e0c68146ad2b12342428506ad271ce43659692a38719548e1923cad271fc40b88b429c871ce472156918caa57ee39c95faad1f05c404a510f8886443ab46c7ad0f5e2202b45c18d015516ee040893b126624f459788e111461be42dd8094ad131b2c39d86f6ad0f1b2c39d86f4a6b34d640b0487f93461f8c43f553588ae54d2b42c1711b6d5a0e3269638a8eb05dca3a56818aaa13a4306567facf61e5c363567d855a209c398567b8d8e1b1431f8684acf3195437c56778f8a1b12b3ac37702d655aca4e56738916120c2844a8b8a762a2ab38c06708714d4e01d85db0bc2148c0b19352a4a718dc929566f808a2322b36c829110110360dd840ca71705ec2d4938aa72f12dc3139396acd71cecafd564d82ca5934a4e566986ee55aa296c16b21310ace2ca852c83cb0acc0f2907eaccf04ec99154a78a4e163ca53566587a2268ab2fc1732c5f1fbc5a155e389aa561a664c3051991574e02d8bd083cb016c159965f218211ac0f290c517a24154ae9906a83cb0acc02d8dfb1bee13cc0f295e3249d079627982b303ca016cb2f90c108d637ec6fb8273095a00ecb178095176202cc058807d1f9a09140b284f7203958be15981e52cbe016c860932320aa1954256803b2c5e2282b31c415037e00cab30c62d0aae533ab2fc2b321851b3e367859911c159762ad8584acaf16a40b042b385661104b2e965709da016c21c8559087656bc842869b14824d3c6ef83df2b9d597615984432cae41f2b2dc7970d09596609d853d0b1558363e2960cabbf0d7c1a342b380b6079401d9657210e0acc844873b0d9642142358bd1209a195413c807e856713cc02d84ad0166493c6f18ddf20c60acc13393af210a))))) (q (q (q (ReplayFast.packedGroup 6 0x2540b88de6800b090c03e922b0dfa12b401d805b290a493c9a780af09020014b7b82e905da094ca3096f30f8a193432f87032302107419c893d114602540b194dd2b59001637e81b9273e145437e81b924564e7c7ea80051976023c1464005882e4e7c1218dc10dfa06e402d924f09e2132c057934f00fa04f4094922d24565214256803b0812384c83990b720ba438470a8e1121aa1b4414f829b2c9a409427b82190d122f14256803b0102102404a8899113a24fc36788e1116a24dc21684310b2e107420d854b000a1e2432880e5130e0c0c44446fd882e110437e8e3309ce543c9cf805b220a28a486d8fd32196562cb0f8a349c6711ec15384e72a1e4e7ca42824300fa37042858581230215a4b3846fd8dfa110402d94851cca0a9c1558e332b8d399637e934f2b3a1bf48604e33ab5e13b4ad5843b16e72dcc9d74dc18f5a1ec43ae87692d451bf6220824300fa4e7c20b86fd1b8256bc2768a41269e59c415383df048615bc9d787652cf5389e3b392aa9b8f202c3b086e09b831bf4220939f1b82090c0478dc5851a0ba26e0c441011e4e7c121807d0dfa521415382ab051a5bdc8c082ef1b7b1f1448546fd8882016c1218079003a01f4915939f290a022cb7b8dc109da29049a7967108760f7c08c82a70d2a4f4c2b785630ad24ebc0d586c70c9a36f426185a9093a1bf42ed4dbd888256b46598291095a00ec04a88a1111a36f47328e33271e389a6decdbd267e0b8c66c4dbd9bfe00ec2568095113e490451a8dbd1b8a556c6e34dc18882090c03e84ad0076023c02d8dc109863f9492780af05d20bb424683d512162014a2686332de6148c2f0864d083e058c49e88a328953f9626182432dee01f49159485054e0aac8c093af0f8a16042bd8775121647c417786c10e06177c72bc5db1ca716a40c04dc184861104b7b807d290a370412982ef05d20f4c48582a70f8a46026e1d5b721213706220922b00b6090c03e9485027a04dc6e0924f015e0bb427883d512165bcc3268dc308863f3451a90bc9b8742c4256803b081228d47f98fe51ffe5aec8014dc188825bdc15382ab068e1dd48f886c10c9a37042218e57146a370a6e0ce53146a3702b61d6c31ea15a766f582631bb5051e04a967506ee228444c80a5111a48340a3814b001a56ee23e8250a9e7029496d514f80c2453a296c52d20494e9ea10815ea62b0a441b9824aa4f308dc48f81f325120bf4b4e4bc5a9e63f52290c5310a4128f69d381f0846b168cb40422b846a08ac1a347ed947a1fb45e2927925cb3f4cad490caa4f31fb484b826320e144b63159278978b2f143f6837912412f163f68f54974301842288bc493bf06e486d47ed947a12b401d8ba104861fb425c846915ae543c908850b00fa277c1298f5d0c9a107449e88a3012a18c4ad64f5d8b021b1a4efc2e9266e197c2c091f10d891fb65d08a3d13be3d7405d8b8f1686415485e87ed2b513d764ef8243174228f4256803b268602ec82a87ed2b8202544508899113a223449f8937083a1934896906b28e64d7c8624d61a4924c2a659d5bb04c609d48254b4384fe4c524efcba1147a2d0c7948cb304a64c547a1827513bd32cead48f5096872e8451e84ad00764d0c659864d083a24f44518f2925ca2d0c04a4cb3a686090c23586c70f8a3584b7e8f4f1e863d6c7a9861d196535869a182431e5211ac36395550c4a3d247a78f43060a32cc27f8d1e99671b1c6598d612aaa072468e4b439686098c13a8f5ca8ff51fc1098346ab77419412f904ea62b08e433695bb29fd4b960b88f489ed70cc4b824ba1947a06e45d084690a163dac7ea95a90c6243327b5c469048601f4b7b81b904a60bbc174836907a6384c8168edf0a2936de05d90c2974306e486180bb03723d5a51ec4ad007636dc7b596e92dce28f4326841d127a228c04a89211742432c0bb90969743058c02292e5212e05ac81180d3273a2e841ed81af0666017409a928926c528f649084b9147a119c28594eb0c6e5c2251ec92125ca4c54256803b20e2434c84b9023032a166c0b58377147a0252b84d0972196437cac690d2ae0b0cbc15f56f58fae20363c7880cade3427430e9094829b05340068250add35b9c7aa5103836a440ab61c1771e915ae623296b789c618aca2a558d895a00ec0d1c1770346556e3f9913ea62b130c9ce8ba107b64bce1c289a30db61c12972c62724f14b8e34486c4a50b5b8c3995191892e178a7b5c1b91c1b5b9c86d4db79b6e098c70690709c5709d482d4e0d9c1a36dc1318253262a5ba2706d1911b6e09d412981b91c1a01141218469264e0ba417796f700fa017c02e83d306d25bc4715902c9ec31fcc2e74e0d9b6e098c0dc8f5701764512704d4cb2e0536de4ef8253212e37ac6f3824308d20ba417783d327112d0e7b0825f1ed52b06866816d2049277e9428f48924302ec86047ed84be41aa28ad58d20b906e65a181b925ca36dc27a96b72d710ede11b96ec83734b945a18db71eaa277c0dc8fd32b52432c1bcc467256d06e66db8b43277242d426c82371c12383484b92e5095a00ec204808120e21b3456080951142226444e888d1242229449f88e1126e1794217858d08361454979829105420bb41f38379083a1e2497181b886f31fb41bc83b6a5e712b401d824f2cea53641b99023031a556a560d09702c6) (q (ReplayFast.packedGroup 6 0x3c6a37ec0c308121bf42368e7d1cf2021c0da86d10b2a4ba4abe8e8488db4d1c93f893b111a11b237ecd9f1b42294c9d7807d08d63c5a23ac0c308123adc75684d10dfa11d42048ea3010e06d436892e90b1e3aba457c005296a39eca428005296a01c42788eb701863ac4a5a80051d46102404386d11d5e5ab49a346fd9cfa3a1c7448087036a1b4497844759dae3c54368930b08ea4d1a061c4a109523c2a038d4b5000a016c03893a5008e08dc13f8b432dde04dc09e80c3086336948fb40c3a73e4e942bc827f046e1234a2686a72a2501c6a5a8005082e016c0388431094236746cd80c32af208fc09e807d08d63c02061d4b50862128420b8f01296a00142768ec11d0a1b8c02d82c10146090c848830508d601f47f29539015e0bb468f9461018620e445789b90ea910c621894b5000a3a82218c0050dfa2ba488082ab054e0a44a5a8005290a090c235807d2dee4ebc3ba8d8d053e193421846fd8dfa001457446fd80e252d40028ea304861a9c26194b5000a016ca4286fd05220a9c218864d28564bcc70d801905f6580237ec1b504861a9c27686e3290a0b04176846b00fa5bdc48588390c665bcc3e2864d230228e491c81fd069a089c47689d51372534c6b28d6309fe1d52038d4b5000a1bf475094b5000a01c42508eac80e30014a5a910100b602c40388bc50116168c3128b7b0302368c5c34bc5a20252d423593e31fc901c61558291296a0014a4281ab02324ffc74e8af7131a01c476c4af788aa56aa038c1b50812021478e80711e451bf600286fd15d352d475949dfaa7201f2218c041083a11d421846fd89e213b4a5a805b04861a9c2358fe500fa385405746a780b60aac057854b87aa0bb2236ce91271e3a7a218c1b5271e48e474683051de905960b29038800b001437e81b9082e052486d8005085b139ca7c430388ce44120a4c4691c6504163ff88070e022bda038c6d12d69001603880050dfa2f12068d48f276502b67098e17068d01c60568071020a094c11b80472dde4e9415582a72d3a4eba056c07119b6562a038c10505560a9c00286fd290a052411b823f048601c403982e11c1602b47079410815b0c0c705808f082e016c04580ad085a11b40588431027e061c6ed80d126c511b6245933727b61e5c34187690c8658d41a3442d8986016c056853d27161c946ed4303aaa2564438340ad895a02b414d80b08293041415582a70dfa0c0c9d2804704fe5bbc2169419029110b6181934304fe011cb7793a5020a0aac15389de860710b402d84f10162067c08282910dfa12b401d808f290a5064181818108da130c2d1841b0a464e8a216d485095a1bf4082829119b64304a0c82ab054e001401d805b01160c0c26180ad016211544c686a70a9610b424b85a908da4cb420e442d8606130c2da84ad007610b404a81631cca177457482ee9ccb12b401d85230af2106c03a96db08d92ba62b8857f0c66178c03a95591346006419996c68a970a4418184ad0076152c24b85a903560ccc19d8345026e4bb400d846d083a19349ad454b898616d4256803b085a02540b18ae90a96177400e857900e92ba626185710afe178c03a8701257102b614883030b6a12b4860803b09961234056842d012a058c73289a302ba2ba270dc48d015a05826edc08b035602c42458b47068e375c6ed8e1b1b9e440c6f5454b898612b424e870126a50c0e256803b2b5a400c04a88a1113a223449b9599268e0c0a236c93b127a2234451809519760c0c7e0410588da090c11b958b020911b6082825305d1041602d924f09e212342458481015e001437e81b9095a00ec2049485020a4e9402382372b7e11b4a0c813d0af215fc7ea95a9011641cc70b90e121aa4334368964d0bba4094ae184f688db041411b827f05d105267ff93ae820b1bf40dc8ff30486436c0028ff3048601cc117823f0a96011402d80af031a493c27886fd290a4304218848d099612b401d81490b6a14f4216809502c60414ade4149827e12b401d808f030e11b49b1809501922264216920d02913fcea0c854b80b6493c278848d099602bc37e81b9290a3fcc11f822f048643042a590da9fe7001466d94850dfa016c92784f1178a02bc7f98333065e04f40d580750032123426584ad0076493404a90c125ca16d4216524d891a058cab98e64a0075b5c7e04fff9b7656a47004ff3800a336ca4286fd00b6493c2788bc51fe60cf4860848d099612b401d92e50b6a10b404a8e65100a5b7a7f9c05b249e13c466d80af095a0a6a732c1632b7a56b270ac1190355336e235800495d32ba465dc16502e2405a5e2c1b908d6436a14dc18d1fa6434c9268430800b4e7c002958b05352dce3d88b7286073f5c9c78fc285370c0c15582a7000a4e7c37e805b290a28a4860829b05c2336c66c90dd0e7e3f4c86f95a90c66432a14dc29100fa0a6c4efce0f275d152e2188fd3095a00ecad48165085a0252218ce0f1c1613dc8114303800a4e7cac5805b145200147e9830300b6493c278848d0996001437e84ad00765214ad490c1085a02540b89096885b227444d893712aa106c29190d321ba432ca2690df0e7e5aba181c0050dfa277a002c24300fa48ac9cf9485000a0a4415382ab2dee0a6c9d7429f8d8e1b042b794f123e10a6e256803b1b725654acd8dd30da2097c985888d1142) (ReplayFast.packedGroup 6 0x12402d8d6508c246dc03c8077219e086c11f813725a247dc450848111ba4c226b2c035290a41d26b1c035290a00148554035800a016c04580351bda2e1e2078049168d00d601a805b170e336e2308a28996700e4a974b87806a001476690a695ef4a3c94d42ab810e1b440da91f4806b00d457b829ba4aa4b9c02d8461236e47ac0c2823f045e0b8427b80ae806b0a6c66584e7170e00d400284672a1e46c214dc29b006a3aca14dccb3006a3acc66d8af7006a0aac02d80af249e13c4253804908c2522c19e832f05350aae02d82a705563376024846119b934a63689529271d2e1e01a8af719962e1c69495851d8d34a613c82611db1332e024845d11912e1e01a905b006a2bdc6658cdb1d66129411f9411045e016c5c3829b015d2e1e8fe822f0092016c14882ab170e110466ed3af00ed336e01a90c09997012402d846100f12e1e39d84a509a21b2c0408039216a41c420581b5271e4ba444692490b1a22844ac899b012a1404b4481632a3a185c3f584bd0bc11a9e3538ebf04ce43aa353c2790d4d2bde0028035214d10c654b81c9154d00d621880348d4f0984769429f836a4ef20a4c59b02ce0ddc0da86d104ba548494d403580b62f240a48243000a0a7c77d846b006a01e214fc29f00b62f240a48005094e42822cbc30503a50a7e12186a700b62f24002859708d601f49d782a7015e0ba4176825328c25bcc326829f1d51165e1848e83007a3afa184c039006e3f6a01ac2430d4e016c5e48005006a11ac03e93af054e02bc17482ed04a65184b79864d1d52129c14fcfc920ce414484681b500c705c418292030129001618494c7290a165c002905f0082336c2cb800500c6521414f821b23ce448491e893b11ba452c574c2612849165e184805b0b2d0a7ea0c8308800b001414f8cdb20b60c240228ccb15ee2ba472f847b052248fc71c4af780b6022c5a3848b22020a4491f8e3695d30c24574847b1732139ca5882ab28392ba691e893309560c247188409283208fca0891cf23ae3b9c8a1429f80c6336c86d4005a90a001475b830900b62ba414f8597888228a214fc30900b6011414f932708f60a4400285971d8d2ba6184805b008a0a7c9938ae8853f001466d8f0d19b6001457b8ec706120a7c0028b8699b73b34184440da21e445a184c40d061210c482d804300b626dc9cf93a5090212145a78cdb136e120488082a7274a2e5408c93f500b6010c5a7827d046e4c940318417011606ac0a79663027a52243ae83190cfa07ca66dd5830afe2dea206c40d000a3acc02d86cf84864a1a206c309000a011c7504309881a010c02d948506121b3c220807923fa090c3fc8cdb23b91fe622191ca8d9f1b3c3fc8309290a33748808291247e452a66ec6cf0ff20c242068043290a120404e82532296403c32a84ab036a48e418291928ff30c242068063290a10c48f34309881a010c02d8309088201e43fc8cdba9620b8423d47f980c60c24206804300b6110403c91fd048653d40e18417080a01dca9c90c10caa1cec2218d2920020c148c54309881a0c24a58847b05c2119c8f543098d9e1fe4665830922020a4491f914286131b2c32a84ab081a010c020848109e202741299639201242448eb91431cb239743fa83089997336413b826120c91fe6367806321b51b3e206843184865852206c40d290a001475b440d80c6001420684ab09521fe4665440d882e103423d814905221b3c57484310882001403e821b1db22f1602082612d7d10c65cc811909ce001409e843095d3018c0028f208d9f103423d8291082e052403180050d9d1fe61818f18881b001420682431e1a001420691fd048601c40318cda881b0014756840d088201f409e8137000a1fe403884ed08611fe62068443088201f409e81370386018c00284171b821fe432a8bc505220a9c1558ae904c257ac5ee9686978b103420b8005269e4b1a3fcc063000a016c6d395331e111b3e7908597a47e3b62206c005178a3ab2184d23d1276223459789330d96195426d80410812021c0da923f04c21b3c4709491270248e4afd96390b2e0e6420683090ff1336e5c38f2099b30104b144bc5800a2bdc5c3c0410e761954365807f16e709847514af7800a018c75a4ae99b1e36341a34aa5882a120c24a870b2a221c224dcc0472ddd018e00294b51d66018c129824305d20a9c3538005048652d423596f700fa36149d7443180b6368c21848af80824f5c9c74063800a52d403186fd9d9a3aca14fd3b1000a1104915807080c7018c220829f09ce543a14fc063088252d4002805b290a22bc06186fd22020a9c155829f00e22bdc5b9843a853f0aac1538291273e52d4002805b290a090cb7b807d00f24ebc01a87751b1a362c6c08dab1b3e0a7c9c785270c9a23cc46dc937083d22be0318441296a001402d948509861bf488080b1054e0aac45795af23fa26ec57b9671087604dc9d785690ac62dcc34a81ab1b360a7c2d48aa519b122be22094b5000a3f9403846fd80c652d4002841709da4b1a23ac0ed085b22dc46d40719e1a110c7834063885a52d4002807100c64e7c9d28047046e09fc5a196ef0afe15e423a8da52b0511d67568f1708da33742938e8a88db18647584063800a52d47508071296a001402d9485115e44040588291054e0aac0c6847500c6067c37e8e8d08da))) (q (ReplayFast.packedGroup 6 0x17d46734c8199c632042f68c8499c717bc2f88ce29a230e3c1d483a11a214c2674a8d779ab235dc9848d56a98301842258049263a01e42b191532d3d52ae93281e4a91f0124225806100f54f96b0f9182a263538c8984d59902a356246dc4ad11b50be617c93e4a91712bc6b14aa5881e2a92929c46524a5522620595e2a90b1294b4354518e9257faa25c4a52d1151063a495f6a867128ca28492f877e24ba9a4c40b26914eae17c93aa97c3137c5f0542184aa550a9e3c4bb241d4aae06993c69bcf01546f34c618f1a31821bdc3cb06f53a760238e9c8b5f12dc95540d78b5e035aa0ecb8719950c2601d8308a8332e1ca554e7d894e39f2a08c4692ba54f9e13f94fea57712a495d4df7937237da730c9b91cc102d625180b4a73302349cc5317807e4c5a974c08725d117ee26d85faa7a3125c9e853e18fbe127267fccff2af635ba39bc2a10e6d4f5e27093d389764a629dec5690c294ed622a8a28889f113c2854009852613740ca92f927c2229c00480aaa42f1b2c26d9216a767102cb16515589de5312898d125226209648aa52fda29a545424092fca76308f4a9a53a588d6482a9d1d25b1c75399614392548cbf197c732539f8f8a117c362538b8dbe4e529c3c4af27031b2ca06921e95bb013c56e537588ce4dd27ffd2770092193421086f90a463ffa9bcc48f0e094dd631b94548ccf199c99452ff8b024602029c05325fd4d6e22c8a06a6a75a2c8fd534d80924d32986c019261943be13990eea48b05cc92292d0a67f121424094d9298210ba98fd1f1042a1dd41a3530f8032008403c511f84d609cc88f530ba61235dc6bed3091af935666ac8d7726124c2a6acc843109620f46ac4d7d90ae35f2984c85d108e4c22985c84310763552984c8531af5334e421884b19a5236e01d88db01294c1613580b91ecd4bfe22c85411e4d4bde31f9328a5e756d4a404ba38b5a02342088ba2a5e3018421d915300f14b96ab8819f1d1a0194af89166a5731b2c257873d2bdd4aae2719504a54f18a42d1931b104a1544a9f93b4a4ff067c308524da4e249b4213522ba54e452a901d14d260a2a028fec3772ad6246c1da51f78422191c35251f584aa59128e5c0050fd93e0e485840107a60ba2778c8532c5508961859441044931861a780e1061d27063d4863b138130fe61f826f04d643fa61fd15104ea43d261ec679226930ee8a88eed01723e0a60ccc7518e2211463043a798320e9c61f8c3b071e30f261fc3a1072a30fa74ace951de2352c4258d729de321244308d5a9d2b217442d88431a9d046e08c811b01613a067788e8102d23a5208fc11f029e03cc98f51a18e8a42728a5c40f097a514a899d24f07be02c2890d51d1d652786023938700f50dee3ea837a8a3b12ec4f041218a3a048406c511789ce14220a6c8d311f20532887c9b91c9143ae245924ea073019c276843aa01f4834a79956aa01309fc11c866d03e5400e22986970d890be604582f905f61044aa050018dae130ca294e9d85f20bd433693e69c7700140f24de785f20bd433c81f6974f117c5d34b8781162e1a6d3cda704b238ea5a7c4bf0cd61c124dccb4f137202fc6c24b4f93720b0427a8337065a0bdc17a80891d3a010c05e8ded1b5e016c0f28b4f168e496c9bb8dd91ba60fec6f38ff315be2c2418283771b7205e46e54ff385ee0bd416f8af9071a2c7a7f2c0590dcd3c2638186849d3b3c244dc805b017a36ba4dccddf1fca36bc05d8d85296a26e47098dd3094a3fcc6f692551d3a094c6ec8de70d9a400437c87f5236e37fa800c1b524aa094c4cd899f24922364a4883771b964fdc2cb8db89fe73fcc6f34fff88fa17327f9cfe51b5e377c05d8d851372374ca5a8e131d2237c45c8893b111a110c32a8041094a09dc6ec86cd036a58e491c839929213f960028dde9fb723640e64f15a6ea5242748c0891d213c26044840f009e2d1a783c54128253c0622187ec937309f44dc4ed9836a165e01e85969d23010c7484ed7866e0cec17b82fb02b25084ac04ec784fe26e274fc45f26f13a76326891108c6382a4dcc23713710abe15784f30dae1cca748c2f905f6104497f4e8d8b5a557a5c3c05b170d3a2e24281609d0b098cb5d4e7d896212b48d04e658cd24d72212c4af133625b437a85c70c9a148c212464581ce00349f545538c8a1a8a06bc55301ad397683890972c7a408a72cc26720cd394e029854108be1092726c25d261538de24685e2818712b406146219c8618842804e0f8c9a383a14fc1b5010e0a7a719c53908be504a290d6a50835035e06b85209c370d8cb1f4e15833e02da595c48f0c4a154459548db91b62272707c45f2ca937be1328ea29bb719cc22f86c69b5718cc40284c32b2e50cc3824da3900a1c1a387c9cd0e1d368672985de853f03341bb888711e60a7a6c0c25d1b01367e13a95a89b1716b40cf815a9b030ddc14f4d65895e5a9a6b1c7ef2d3526ae257808725ed1c861ad8220806b139c91140078d96135c39089a9135623c44a1800727d5001601a939f08c2001401a939f053711ac85340358536016c01a8bc91c1d336e2309276853700d40028dee806b001402d9485011600d414d8b871c990a6e02d8d6319b635946b18035290a0a6c75b45f98b3617e49874d65806a521482f8035290a3f5c01a94852266521401a8d630072) (q (ReplayFast.packedGroup 6 0x17be2f885ef18bd30066018c010bda3022666c7dd199939ce3af83849aa33b9405e8e729a8f351c8b0873b22b1351e3a4873d2351350e03280ae9a8312bc2598efc9a7b0d8c18c879f2329204e0de8812962f07bcaa8420b81f62c5a103c20b040d0dee3ea891514ca0dec14a94789a733a6c4cd94849a4f11ac6934d338dbe1272693d28329a134963f7913e9a43149ca4c4d159606515a687c8f127f60a5400893ee9a0f13cc02d80b300ee01e4899811b2a89340e848918323162fc47794cf583c643ea103c207006533c63be87b8923b06d41bb91fd076a0b1c7ed891c99df1f7c4174cb1847a54b2650c6cd2a3d327e32a94f2993310242548ee6992f00ec0bb936897e3110c0dc4bb5811613cc91d490388b6240a4ddc6250b4615544dd96811a2a01a45da46e7890e50e20eac5d7101d073e0ea8003039d029e25d804b278638c490294010136094c0b180a70dce2fc264ac4672a013236a6c92090495322e36893c08a1318ac28446e7aa1612ec645905d204a41cc86681b50fe6438ca9790d5138e132c27284e709c243847ab90b70da2016415081950dcd322ea8584bb0fea4b2c8369057203e54bc36681b506ee4324128859b11ea233c0a581951ea2139c4e34bf1814e012c25d920504a6500471893c32a16426482790652126405c36681b5095e16543f7909d2a5e42545f88c8b0996139427384e121363d24847934900b20a8445380aa9917424c3f789c721392fc60c6855d09ce459c5208291211e102c26a92e8818f119c9e340a7814e031c02990a6925b349c1c68d4c915b5a844d0430fa0320ddc83340c5a1324b6481240a7aa16012c9e180c70a3a105c2028409014e12ec04d816328024814044830f193e22b4255892d1a86031468180a52b1e139c8b3492d979e572c937838907b21f9c681849d19de029426584e31ea63d2479d8905ac223d12456d099204a41cc1bb8d432b9649bc1c483d90fce340c67780a51ead1476b0f90da861f12eca00830f09765004315800503510c3e25d85090a3a0c3a063d6d1018d1dce255923d0c5e24e423e8bf08c5f0104b5840c7818e12ec053804b0136058ca008e312786542c31746e18ebe1db43424649806207043b9876d0c925af2317cad72daa014c94c84cb09ca139c31786e121ae438483a90b9204e433c84d859b081612bca8646e183521b848098f4520de41cc0ca873919411b860d486e11e963d4c7a88f3b1eae1024254859b2a1a3d22370c2a11916341c39c958a8c5f418487290ad1eb641dc99090e2818f012c90280c585c25bb2053c04b097650049028e312786542c407952f018a18bc06396d5014606a45de880f04a6029c37085090996139445646e190ea21c467a80a51931029e41c927304a60b0427a82e3120a342c05386e110e2142426588ac8dc31b846a94905907213d438884e50a1221c44338d531ab624b469940a7814606a49008d51192e21c40538509115b416c2708cb08dc3356c69987171259031e718804b2786031c0028f548c5f38c402593c3101e54bc25d92052802542c04488ad192a2414408924d0ec61d842d986e1191a18bc7aa8cef89ce4ad47a0462f8f6a0b8c685862e991b416c86d907121ba4c848534905992a542c718804b278622b4407952f240a094c25d9401120a21d428484cb09ce138482d8cb11ea9321e1508c8d190e1c5c6444cb1a1b6434c811907121ba42d43668195036a0a847f249058fae38c402593c30f6a241264ace3100964f0c25d880f09ca271a649d33d0f7124b61e587d52a8122b6718804b2786031eb6a880e818b03143da83e71c62012c9e1880f018e20443eb862e818f03141ab8e3100964f0c4078839058213d404787790f72274445680c6818b38c402593c3101e12eca00920501b60314408892d10e22f92496c7d707ce38c402593c3120b203c317c637110115762ae8f48861f139c0d440c5a4e61d8c3bc875f0f2e1e3c3cd8c931a1e35041a583e7101e20e416084f5011e33bc5b38d470c5e0f141f9892b125a2414456830f018a07240518cb103520b8464a80a519e133be25d88670a3a142469e84e509ce20dc685944f067e33c464a94f7014a566469c4c938f361e3c3af8763101e12ecac2838d2b2a219c28e85091a4a139427388371a16513c19f8cef192653dc0528d212b3317bc7a9559587ce18dc5b3558ba04a065486a55858f2e1e64625950b0976426431b850909ca139c7a4904f20ca4234990909aab071ac401355818e2e5502abed5412ae71c448f8555f8e364cf4a69554f8faa550e38d954190361d4ca9fc9b513d954ee1088647038154ce0e4905aaa5f18bc28e5399a4de0e1406985b127314b6e0ca829325b554a639a872f2a430854352551d80ba4a0a2fcc1950bf1544e22c94eaaa0b13cca845409809e4e2c26084ef2811452e8c2914aa9ff098497054f988ce54eaa79c27911b5538e23385aea9bb14ec7c454d180fa01e402f93aea813103ca049394a717121c9c552dba5b64a3c12554c78956553a158c2b109ed53164ca89b2a67b53443a9528b83fe0b1c11350fb86c25642162c36505891d463a89076a1cf0f540d74d0b87c24cf21fac3c921f50fc60f19554863f0fd418f83f099c7212c6ba4ce1875e0e746854c85891a123c3f44aaf955e534a641d28b21cd32066408ce11906) (ReplayFast.packedGroup 6 0x13220dec90d054e055421a80d91832120c24481bd09910a9e03880731d36055424384810e6a042c373843501b203c473c80710ada462c0f085ef090a1834241848906c6306458b858305ea0ba4409925f0992077415395930d7e304a264c20b0066011ca9c42a78c8e1a0422986a881e3055460c8481249e0554241848906c610d406c8c19162e01c42c186e705c60f4c1728e87054e132435f80f0983301bc0384a8784c659d2078c155090a1204038856d23163a6c30586e7086a07840d58a8681b30d8c07880d8982730648f2415582760552543ce9b1b4a3f92409d42b1cd5169e4ca868c82ab1b9c8d080fd06c60bd4a9c83190eba1d8c3af8cc1086a0d8c18c879500e21b9c2d392c12a72078408580fd00e60014235846708aa055461646e7886a03dc0c281812a72198e26289b6886b01c4085843500e6198c58e80f70f3e54e413e89b71a7a00b47454663a3424c9424289dd2a7110d6085843501e203dc39680051cf110d6038844101fa0d8c18c879f164e11ac75991cb214d055e7aa89211d6505560e182c105c609fc0ab8155045630dc62c8c770f76304a0f0c07102c6078421a86630b4e4482331c66302c6042c078939d02be12143734435886a058c2644663886a058c26481e118ad192e0b18e1b02c9170e0b590188b4f15fc70d44c9a64a03ee04c80fb2a7107be0de81f483c3170c038836309921e7caa886b50cda07841a087670f5e462c0f7881110f2242a0f7c3630b861324aa8879f0632462c078918302c601c407e821300de07ba109c483092617720f0c3630b8613243cf83192aa2198c0f084352306058c07e82f50c96169c17483d32bbe084c1058483049a178c3fe8f828a5b14b475a464b86c6170c264879f06325544078843502c6042c1b182f505d20f4c40995de8b8710d40b18071021603f41b182f5047243eca9c92930afe03ec3ae85df013239cc11844c980e213242c186be899310d462d4165950e13249c9817302c913265438e80886b058c038810b01fa192c242843502be03c4a9c92c1264a07b413f8467164e15fc2ef84c8886b192c243848309020b9c8c1816300e20d8c17a8c4309f2313c99295392aa24a4caaa942b0ec21afc2e1953b2e06082c21a86a89887192c241918302c601c407e83632316177c70d959103ba310a325c1630c963b948d0918f09f146869929191a4c254e28c7c64b02c601c407e96c89dcb058c07e95170dcf058c03886e72a724c9423591208dcf058c085836305ea03c49308e7302ee3b94aef464b82c6042c1b1879b2b224b0413f80f10c964e740af85b11021192e0b183632b224c940ee918b04fe07b4960879b05ce460c07e82f518ae13e4a1585dd0dce124c3ed85a71016192c2e1925ea31715fc038518381fa01c424c8489011a02242bf81630bba13e271cc1ff17f91eee0ff872106b61dfc3dd4da59d36577c3d996471c7239ac6d2826319013f7eb428ea69dcb1cb40af91831cf131062439190981f4a7c848407180e22432189ca53271101c6772879f0f2a1d74160810b01fa0bd40e183130c2601c47ef918b264a44840028237008e4c3c910919529a239e417183bd07ae429c6078c411eaa301660280a5186501c607e861303860b0408582f51fbe462c70d9325000a08dc02394d106f24c3c76f86331cf20ef41eb83d323f6018462b90a7181e01c4620892118d2319c63688431f59462e11b804729a24c3c76f83d5123e09f46004fdf84721b1c36281ed18b5319684c91a12121318eb4f843909d61a0262dce8705d1315e759902302d6425a62ac7ad0f5e21e2628c66d0d8d28261ad811514112fb66288bed213131463f987f12359306660c8c5110aa20f46324c5198ee216c6314c4fa12e408c0b790ca985b408c8388eb3212e0ddc8c54c0f989a303c6168c4f18a207fc4218fde9883106462b8c2f18aa316c62084fd1086553a7efcc4f181e0eac7ef8720a317098c60d4813a64a13e40af881323071234ad84e7987aa39e27f2c60f0bde425278bc79f1dcb0d8c6de4e9b8f5e0f5caef4d3d86c60c643ae82f528c2497c0de8d3c9d0f0f4c3d882152bbd39e640981a69ce70f5439684f89b7b04ec18c4c5d81ee062a621c06f0415300e05d8f4a9803062cb2b8180950f30045438e7902de3a1a543c167150d30060b8939281b30c643b180d8921b04eca9c4813a74e0562394cc6b18860e7461045c38422170a085c36307a2042c73992928b87085c105410b87a20d8c17a83850ece40b4085422b8fea340a0abd1cf1e2e470478091aa82ab3c846db8fa88217042c486836307a20e1471383fb1806300493781550ebe0c6407d872903fa0bd43b3822b0fca1db43f189a302ae204c07e820b0432120c2f1836307f6122c17a822b0582242c41c81c301fa1cd43508dbd18ba170c5c48a9117de1dfc3908fdf0f6d170e74d85c314853a6e3bd87b71392274453288e90e4229c45448b211525170e5c28bf315622f8c56985c30e360ecc8c74c5d90f20bd411581ed0afe1b1a085c36307a20e14713875f06320bd41fd876704561f943b687e31346300c600890b102624341718213054e042c10581af081e120c38592070cf9300e7398b1c98030d8c1e8838524de1d7c600831882ef362470081771bd5300692e848d092612149cc45ef980217bc62e85f518c9)))) (q (q (ReplayFast.packedGroup 6 0x8dc0c84647838e416a2c2c1e51ced140e44b8f8c8937447c24d44c981723d4224dcf1904da3b0a1bfc49b2a610dee3f6895a858f3d14b728ea285873a8cac48ea0845b016c1e980b6841743bc64141ef845a07ba0f0c0430fed077675981bda10a02e47aa4191808e247c03c410ba77a18e206cc00502ad028605f80bb1e8d01c625f842680370d8c038801b067a0fea037ca2d145e00ca00dc813003501b638d9478803701c474d801b00da21e4200406d86c61e546de401b86c601b49fe80a100de2b3c00d81e107aa0ef40de8e9b00e2042c07e8401107221dc0ee80d9185e2ffc61c8c3518661e245068c0d003e272453295770bea15a461840d986c603f41de93fd03ba06446368c5318ce31a459080d90e1906461b183bd27fa07743c1820b18e231146038c750322283460841918fa20bcc3d281ff06b6007c4e4891514ca2e74abb946d0322405414a837e84170d8c1de93fd03ba0b0c1058c4885871e0c1de82f3041631e460487a5141a30540ff835b003e27245ce81150ad2317a105c6e90e362c844f689b5059e1d3a0eecc4718f630dc6358c7318ee1f5438d881b0e1e27aa036c0a100de2b3c00d81bd1d3601c408584c90c9a01b40ee820b08021c1c41c82c3188e309c63982490dd644aa161c2c30dde44c477442c39852308c38d8b210dd254fc3a7420b821606f400d80a100de2b3c0388e9b099201b40ee82c30992042c00d80a100de2b3c0388e9b037a01b40ee82cf184501b6326907900da082c6138c291836305c612883b06f6276c2818c2284171c1c0ecd0790c8e4262036d0790c9a01b43238707213101b6aaa83630f2a0c6450e8a1f182e0b1c60581d900da082a264c0a100de2b3c00d81bd1d3601c408584c920f21614aaa872d03d21ca460b8c0b0592308a2c2d07901fa0d8c2c2872d98660b0c6104585aaa207a42c287298c8e42643368ef304b244ba2c2cc27183e30a460d8c17184a302c3c2883b06f6272400f44c9814201bc567801b02163c5c39441dd985630dc1ce8c1681b31dfc3c28c7680df028406c807101fa022439684c50b0a516c58e80f708021d8c3ca9539008e18cc7c49391092601bc26481dd013901be030806f2cb9161639684c51c621612486c35b29c9204e09d92c08e5b01c4200813b0e591d860f286e68e5b02840ac80d9037a01c4a9c858509061cb4026808900de00cc0ee80988e5b54e41b1949725ea0c643cf804d0132078cb2a86e68b0b54e4026809a82b303dc0c240a183c20f5474d8071021603f40508487092e05740b0945b01ee00642009539272231742c2930f0afe0562050c1e107aa06f4038810b01fa0284240848502ba058458e80f7004210043cf9539016e1d840c5944d096e0a2c39647618902008405b84bb012e1cb6016823d0dcf4214325cf550a5b02f486040a183c20f540de8e9b00e2042c29680a08bdf186483f458583c60272296c0f72a72070c58e879f01fa2c9c02387950ec210040ac85690afe18cc31b8c5d013a078c363930f00f247ac0b08061091a1a9439a90850a5a161416382dd1a0a33ec67e8a091a1116162c28ca7195a32a46518ca519560454a28842b23f1161616780a5197232d465b84191f2114b62968c7f059e31f2296c2c705ba32220accb1d0f2a516c43c40fba17e02be84180bd1ea502860de810b03c20f540ae848d02b2008405b83630e5a0c643cf87950ec200649608e9b00e21cd420088790afe15a431b84390d521af404d8156803707841ea81bd1d3601c4085836302c602bc200887700361cb40ac815d063215a400c8021091a121424b85a90ec21e7c2bf873508721aa435e809b2241006e0578071080221d40b181bd1d3603f41b180d90a5a022407d8495090e16140508015003613222c2c0fd015e01c4200887502c603ec620848706c63a6c0de852d0b0a464207dc36301fa01c474d81bd015e100443a852d0c9603ec9fe86810c6617ba340c4c70e09192e1b180fd00e23a6c0de80af080221d4296864b01f7058c07d804d0131192e03880af080218cc325858586c64ff403880af080221dc0f1857f0b09192e37182868a5b058c27c8c410c961cd4296934b27fa130c385464b890238da296c28b0a5a1a04325901302d63a8a325c2650dce409c32590148dcf09940b58ea50c963ada340d0790c8e419484d864b8e7a0a5465e464784e62fa22f7d0cd213205bc81240af827602ba2c2c6c7189d122684090bd017a3d4221ad079212202f47a440af80e2058c0f083d5037a042ca9c8e1b008e02bc04d92f5292e12142f740af86c60c6407e87950ec6058c70d95390c960564a408021015e191c2ad858508ce1224ad684351cde05d47534489891235447854647804211545e891208bdf05742f786470dce2ad434080bd20091b9e7c280bd21211a0655a8167017a40fa323d0791fda059c81945ef8bde191c05e907902ea05bc7db4647956a3cb40b48f3e8bdf42440ba816f1f75122624480b920f205c47f644899e6205c47c24435a0f205d473f42a78902121430841e186c601c41fd41bd80e20d8c0aac3d307f503c615a938d056d01c6085836300e2078421a86e702aa12042448483090a462c06c856d0b06306458b80f11cf218340de83d305ca3a1c35f82a71d36577c2f78e6a854f06f40aa843501b230642418489041e) (q (ReplayFast.packedGroup 6 0x1dc80d902728262444a84840b0d96193427886f5204246dc2ba899b203e2eac4be45e98bd2204c80c4be183a640545ae901d03ca11d25aec469278d204e0e990150caa12ac02088128bd317a48138c5b0bd2409c0f98e8f03a64054231804f1b9e372c68384748bd307cc74784c12a0e19342319413189e406c205804f03a640546e78dcb0e7a135c5f08f3b1192016c80e80772a121294a428b5d0ac613c44cd8b2f28de357c81089590bd214025f0c6cb03e63a3c26095070c9a313c80d840b03a640540418297017a4074719901f095e487c4cd88a5127e25acb16897d29b210bc5f0858d204206342a488152df5313e0f98e8f03a640549eb9419203a11d605e8f3a83e7074c80a8475189e409c39e86cb03e6588c2319018989f074c80a8c4f08ea317c481901898bf12cc01c81d3202a1954409d23d12764874809447583a640546e78dcb088207cc81394732036204c80c865508864074272948d203e28d47da966f08e9204e22081f3204e204c62dc9032039204e0e980bf202907ce0e9901503e640644098c4f817e4072409c1d3202a373c6e58ccb08eb02e479d41f3896600e40e990151b9e372c31e89a5114602fc04a80b9203a3cecb3791051379074e0e9901d000a3cec62781f3296a11d4409901288eb408c0e9901d03e64044a5a902508ea406412180432a6a406c22190130cfe405a23ad023048607cc808846318b6504c260925525ce244403e852304a6058c809864d0252498c80b81b51f6a0c142cb803d08e9317603093b498b73a3c0028f3b03a602ec80e41f3800a3cec0e9901d03e6313a62cc06108aa3b7a0f9cc592045056648f81f302b24a2262cc9b7098a407c9dd9019264a058c13e8237008e11aca968191244201f47da864d03e204a43fbc2fd0fed11de366826508ed315e719901e8b73134439d85b928dd138692d901083a7119c0e94447830a4b9a0e9c1d32032111c6e790231252090c62d8bc883a731648088c57204a074c74782790caa408c12183792dda31720e9c0051e7631648088c57204a029c25d93c72962010c7da90272026094c01e81b525c2405c479830511b2074c326865508464062223c44709c1317680f8a351f69138680c8c57204a3164808865509c21144030921b244612dc747901f04f228d45148fb498b3408c62c902709ca542c7478c57204a373c6e5823915e240640dc84411dbe01f4907805d00be04f4243970298b3542c7478c57204a373c388902304722bc480c81b90882316476f8c5b80fa142c02f92fe98b3408c62c96d5205131668118c57204a542c7478af1203206e422084e1291a407c01d873928ea405a62bc4b918ae123c62c90112092408a62cd4b51d1e00e481194b51d1e315c270901b0816138c81094a5204e4dbc80c84ad2026405c7428379203d315ea8784692045314e2548d20989f02ec7474c49817e3a3a623d4b7016131160f280a08a2b333c28a4c4381065aa20cbc86528ad043e2f8810f032d31061b587ca98730f5c4774c3787fe55641e8815c986b3f7c8484c3387be4c4a618c3df2c0530be3c383a5061530b628880e10a5d231e2d5860a917b13ec463412d878a213409687a714ca22f25dec78f0e062ef440787c50cf930ae3ca955695f7054457d431b8f2a0d9418d4127824e3e7a613c2e708010e2e4c58906825f044428880e10a9e0e2c0974c2599de4b243854c1f8882141a60dc0870da2135c4a84c1988821fb260bc6cb09be2542609c23903e51dae132867f836a195436684ab247a18bc91c893b07323282056c0ad1bed05b64dc8d9a815b382c0b68ddf015a1c4419c876b08d2090c33f850b2a1e01f427092fe82db377c056871106721dac9dc823702da11a4b7f91808cff19fc3b28ddf08d2090cb7f967a815b02b46fb877588ce5b3a056c0ad1c090bee6cd8e911c9d05b633f8ddf1d8e08dc02395fc815b02b419d8ddf000a0cdc0d7867f05ee0bec6fb8daf1be237b47488061277211446c28dd32d2a3764256825f02c228a46e589d71b7102b619d8ddf000a0cdc0d7867f1bee381470c8ded015a031c6c240ad9bb200146d784d91bee102c19c8337065a0cec17b82fb007612b43ba9695241e48440b084b7015a372c6ff86cd04ce05b4ac3949c8eeb119c6fb467f9bbe0afe6fb80050cfe023c3ba8339096a24a422e84470a0e5a5435484e306f2304c19b8339057e3b5c19d81af1b5e1dc419b88371c0a372c70c8dd9032a321a60ac4b508b248ca33fc67f1b09304e19b833b05ee0bec02981af02c2060a33fc33706760bdc17d804f098237dc9a280a72a16026c33f8c130baa1164a7581850a0e5a5427381af02c119fe3ba8765084e108422d867e982711642854c119ab24c2c6ae4c0d8c9a165a604c83b16a108963c38224980f23b44ea801e97ff070c1434be9866e0cb41fd4b179afe2c5c05f8b219c762e1c7244b179c762e1c6cb4145828a5242567c73310612ad602f80788ec71d8c6c44a2fa10617bc8404a2d9cf62e3c7944a1d8fd20932506c40f09061c2c3424a09939a0eaa4f6c8390755276e1008226922b1dfc3db4813a022098481247f7807e4aec29396a48e531ca475447d19d2e3bf40b48e828ec7378c05f8dfa83df011c0f7472d9d7a320a394d0a302e63f22387c3d507a65922386ca5329a1132626490808323) (ReplayFast.packedGroup 6 0xe745f08e71188626ea62dc483003a0272621c03104fa46525f0cb1d137726ec7aa4b1d881e3d2c62487ec93773d1c11e89bb05be2a224ddc2d91e8d0ec611e8f54873b0e747ab8f4907621fec7a3839d1eae120c2458b450e8e1d243558f5a8ff7103c7a58c4913750ec61ce8f57090600745f08a9a873b0e7454d83b11e8e3d2412b8f4487633d241ce8a9b092a120c7aa90491e8609747a2439d881e3d2c1ce8f471892315a1cec3b107391aae4e38f4e8763124c241802b091636cc6d78703020a15145a28b3d1eb61d2c7a78f5507622cc428787d708ca2d44a2a88430ae62d221d8c40f1e9610642328b2c873b0e7473882c104a6103c7a58493090600ac2458db31b5e3d2414283b1020a2d147a885451eb61d2cac68f4f1eaa5ae47a945458ff6200412643b1892a120c3828b4503ce0b7453c439d83da125420a8413091636cc6d78b3305023d5434086690eee0e7440f887b0d561cba1cecf451e8e3d6415c8295157907b67a48f5b163a1fc43f98f571ea2310c7a3840107d20e740f683b114561514141817f1e860c1479445459e923d6c7a3840107320ec412987f31ea21fc47ab840f1e9600ac2458db31b5e39c401d84ad012a228444685451e863d14a3b8f5923da3d52604c57d165915167a48f4707d20e6458483b114561fcc7a883051e5205ec4d68b51076720f45a241ed9eb63d2458e87f11eae1fcc7a8839d18863d1c1f4840107662c241cf8a2b0a8a2b7c24a8483050a07b4382454582fa563a1d9cf491eb6310c7a383e908022b7c1ce8253163a1fcc7a887f11eae103c7a58493090610542098373076639c401d84ad2aa6058c0b885e31e521514162929718110ece14195550fc630221cecf491eb6310c7a383e908022c743f98f51153613841d983af073a39c45158adf161205f4a1a8c2b135a30266048b4898873d6c7a48b1d0fe23d5c2078f4b092a120c6248c570e152c767a4840f1e962c746218c4913763d5c62bc281189f1fb47384c49881e3d2c2088f4d003a00942218f4f264e3d52621c483003a2acc5998f5717c309ec5d5c09d1ce12cce24a84830e152c767ad8f491e8e10041f48b4c937706e4738825304fa3d1433f8f428de324e4920893b165e05d43fa85cd08fa1bc2464c0cd0b2a149c9a389331272483445b9241295122ce3be8fe081ef03dca9c481d8c4a26ec66193ca9027149c20485c712da25c447089370d924cb495d46c38b1e310a34fc4a30c32163ca144667895e1fbc3798d24832308dc0c8922100fa07c43cf8b1c8a2b09b483c42c38a2a0b0a309c67308be184a2f9c4e10582094c75a909904d2417493290c30cce17cc854466789c24cc475a45f3a95617a605e8f5689c309cc270825920e516866d995af1be51386270825904d6412c336907089c30964135825309c202fc83544e1a096168416080b91e8a07bc270805b09ce16de89982b689c302fc05c906b08f63d120e9c1d3202507ce48886672825074e0f981d3202a096412d82551d1e138481241f383e6408a2d0c4b9246911c62388d6111ad10ee035869f087507ce2d0901b03e640440e990150b6e2e9c80c925b204a2f84255902709ae1cf42f49017103a3cec8098083052e1b0c40989a9133618d42f993b2903b50440f245f383a6405405e94d9203a17cc25d96eb2041204e0e990150b6e07cc808925b204a2e9c80c84ab17c2409c90f864d0e7a168480d84d70d8626a4ae48689047a390c81487d388d65782361c5b703e640445d3901924b62f8481381d3202a0a5481286cb0e7a168480d84d7095608f4023840b133a23c49fd921f0dee51dc40e858d0c9a1fac00190171c8611dc1cf9029203e13147188fb51166148c9c845e98b6e07cc808925b204a2e9c80c8be1204e074c80a873d0b42406c26b84ab047a011c45388a9133a23c44d7921f0c9a404c40e95c903621a240fb901708ee407c7188c2b08d61b0a2dbc1f320223a3c0e99015017e02e480e94111e7516860f9901107cb011c9d841f383e640941f290270b424b5c80e45a183a6405462483e5204e074c80a8dcf1b9602f479d804308eb11ac68343e583e640940e9901526de40643888dc91b9a404c1f28f3b294240742898b3320350f960e9901520260a540f9902507ca4dbc80c821b0e2237246e680a309be0ae423a901b0a26407416c82dd08d2142c6798d29080221dc971447583a640541f282dd09be074c80a82951a521a24a9380bd20390f960f9902503a640549b7901907ca40743a184d10b42406c22b9013052a34a4344903908e916860e990151b923734809851388861284268874300821024043829528421b4469491f5115e23cc44688f10d16195c49b89591352524c28087230a2616dc2f587d30b410f960f9902526de4064020871103a640546e78dcb08d2528425c8b59091e138c0d4901720260ae4a1081b511e62364a1281cd0c9a0c143828fb52daa4b2493996ed145210041f2951c83e717a422081f31d1e074c80a8dcf1b96010c409901d097623245ae8f3b204e0a5c39e86cb1756406431e899b2daa5bac4b59029238a40825d5c1f31d1e2eac2578c56975707cc74785e9088224443268813203a2d7481381d3202a487c4cd92492842404a409c04308821b8c0e990151b9e372c27a84a50e9202f427d8f3b03ca016c9d58d072032))) (q (ReplayFast.packedGroup 6 0x942458e1f213a10045a280bd1eb60b6404d80b12266493c5448afb04122c7c15b90df0ea209141584d97881e104485d8443215935fe27e82c10802437c16f8d6188d62cb26afc00d039935461ad8c7e923b0ddc0da891d05b20b2c0e6956b11ad23260b384a9007e23221cfca2b16120e7c5a64d3389e2022c2d58d329a7b09c41329128929b01144a64d2182220d748844d0582e232ca30fc61f1ec133f62ed80ff0bc133ee3368eb299bb133cb5743fd99760ff47fd4ccf8d42139458e92670e5d332e25494a3257533064398c40997b45843fd8f9499730cf43528b02996f090c3624a7d86aa29f41f94cb5aaaa041a656c68304fe19f2655c2e700f91a8e19e88270d451bce25794131222148c32686f30b9908be4a8823f045e40b466e495180921184a68462f881212844a8436d86da18ba654c7d70f1e219440543cd879a0b3caa14ca78bb2143a652c35119e12f860708be087db0d5c678929d07d9328e05e807500b639c2641d5ad190639ec0ba8eae992f1f744084c89a0d6099c8614c8795aa214c56943638ef651643dc8327223908ee11d804700fa48841b181f0990756b47534c7fac4a08a263ec5ad09e249fa4aec6ad2a4508b61ea822c8a5f1444879895d0a5d31ce1e98c7298f702947a74c79a0b609fc8ed438b86160e2c32d4c7782222c32639c2e5080531c63818fe298db17649364c6982a20f6ca0d4c6785960f041f94c5f86ce0b9c1fd43ed87820fb262dc3d305c60fea62bc35707e64a746784c4f8e3206b4a6287529893168c2f045df8a72177a557c781108a2aba621d383087d2f861a7959e978b3f2465d8ea8975729dcae24b1d8e5e085439a49f9897e19e438449c7897e1082398d1f70d4a10540194557904a583431691550e620fdc1fc84970d32155c1a349c58dae1cba4dfc0b9210d23fe05c907c8ff70a4c14b913a8e5b41ec05c8f4a8df7094ca58820b8df6082c76d89bf1d9107660ec913104e243a237dc20b0e591bd60248f268013166c00446ab819a23fa32fc1fb176918be1048c30893335ac6b688531a9111c622a869d2a4910de4d491c4876312dcb6c42c98f661ec421b42a586660cbc0d741fb8b4a1264246865e820b04147ab8483003a3d240fd8b1d0ff62eaa0fdcf4900a2120c00e8f47080207ec73883b1013907ee0828f5704e20b2432682a5081e3d2c255848b192e02fc7a881fb1e9d0ec67a3805108020b2424a8493082a104c245802f082236cc6d783b11e863d1431783fb067a0f441ea83d302c211c4ac78f59052a2aea317cf451e8e0b240828f570822125420a8413091636cc6d78331065e0ad42388f590e7a0a54568447188e21a9439944718ce238a21d8c10517fd0b260828f5700a2007401282c908e23d0c7a483b104ee2a9c3fd83fb23322aa2238c62f003a00c4028847107620fea317c483163a26dc738447186be0d9c0fb43b185920144249802f07a20f5458c81612b1d0b260828f5700a2103c7a584930062007401786551e860ec40fa81f7138e0d7c7a383fb07a20f541e981612b1e29d455d82c9163d0ec60828f57081e3d2c32a83b11e850a962088f4d081e0a947a54105881e3d2c2088f4d020a0a96220844313f23d3a082c10503db120c24592cc820b103c7a581051ce23d3c8e580a0820b01442078f4b092a124c24184150826122c6d98daf18b6094c14082831e8a3d1c2008f430d56151402081b5020a3d3c2508f550e0a1934334841d0eee24ec44694211eb2207c4e293150fd1041624593d31ea901467a28be1178a103c7a580511e860e740f6810508e23d1c627840f1e960e740288f43178a2f8431781ed020a11c47a38281054911c60da804105b60b34a12847114710a9600e82a5240a3d3a0f6c25d1e91041631782a51e9e103c7a58493090600ac2458db31b5e1bd42548f510df607b40828aac8df7122c0fd46f580a23d0c0da862f17c22f141ce840f1e9648e45e38aad0e062f9c1d28f488c5f3d142078f4b178a01447a18f5704c219fc7a442a597c22f142078f4b00a23d0c020839d0942107449d8b2f11ba310c7a28c491eae2ba43668261247e0d4c31786f519b219fc1e081ff054a1becaba4c4998863d1c00e8c49278639c2624c0511e863d140da8be1178a103c7a580410942107449e88a3073a097c04a923907463d22621c40f1e960e745f08bc500a23d0c02084a1083a0b6449d88dd1e9209a4b6e4be180a23d0c2078f4b0caa3d5c3268bc5073a12542418db31b5e1c2438285451e923d6c1f48c571e8d2f166248f47073a10447a6840f1e963d542218f4f00a23d0c2458b591eae3d1416582d9178927e6241848b0a0d26ee00e802500f101461ce89bb00a2079c4e38f4713f239c400e8025017e44447a749f9938e3d1c129864d081e3d2c1418f491e8a3d5c1f486cd1eb60b7c35589f900fd1aae2078f4b08223d34241848b08861aaa4fcc28303ce36cc6d789f9049a19c47aa49f9881e3d2c01f8f29082a00943af928d0cf9271e13e8b1d1ce101464dd839d18b639c44e3805117c22c747a340518c9a103c7a584ad0076107449e88a3005e07a411b8f4709c22a7454b809500e6058c4fc805101ba3ca25f0c4e105b229ba4e3c9bb18b639c42078f4b08223d34241848b088631247a78f551e8e271c33684e11eb63d5c3a38aac9377) (q (ReplayFast.packedGroup 6 0x4cc05b8bed101e29125f6c13310a702dc0f6840f17d90146052805082673c9c51581ed0266290c42e8a3e82673c9c51581ed026628dc4308a3e82673c9c51588530f1e1eb4207801d005e174c2c08103146227d4318910f049a30ac3ee8a250266289a429c1ed0926120c2f08a450bc6214c2b98a429e332f8c5f5883b17cd3c5e4228be29b7b00c400e87971b793c2e00e802500e93afe17389f69d2f12542458e8187a65c02737ce6f0e8a1ce48d44e6fa34e1cfc8da4e3f8dd22a9a0bdc17902f60ffcaac83d12b6938be241801d0135388e558884f15590dee207801d004a01e4220837b1d5132f63018832990f007401781010aea0422353c6a7215130fe241848b2ce615f42834b7d8b0215f403b49f7921601d24c4d1b10e8a46924bcca91179e54cc58047d1978e1bbc5f343fd87fa1f4203dc36900f502de79380b68ff7210c5e5432195f22bf44218b04859b2e145c08843171908a635a807a816f1fec1669617016d05060a09036844708a41908222886310c40e281c715e5231e5a681ed0822386c5a287c310aa2d04406cb390856159c59a47fb9d02103c83d45619c361ad45b042cd881e3a04166907a87e302fc75443db87b62fd44268bb887b721644208bc0859b0b6405b4255acce30aa05bce8103da103c2458e97059a095405b87ad0f1e0fc41ed85730ac215dca2a910f049a20343eb8e6b118e1fec300c60114fd1fee207848b0d6227143fd918722a242543a0881717d50f6e1f88c3f07b629ec35d86b117022d4c5be886108562dd42b38b7087e31e3c3d682f5049a1f5c1f88a9310962a221f8c3f11e2d0f6e3d68c3f0f1e103c24583db0d761ac44bc824d0fae27144c4918722a21d045f58b6117aa21342158baf0ace2e5a4c4c40f1e6125e671f83e91c8d1fee1c68c3f16162c6c2158b1087b7103c00e802f14e6180453f858113ee041c07083db07d23fa2300c86115110f6e2078ff082670e340708ff0816f095416680b71d2e1b8c0f684950906105420883db0ff647cc1f087090d7e1af4a2b8cf50bce04cc1ab885f10ba2ebc07a860114c62e5c08a92b10cb315c45c041338bce2f2c5f18bd915fa218431d878b1766196407a86011312299c5cd927b0ae204cc5c247fb84aa3c9c73781ec87b7095479381ed1cde0b3474b80b7081e104c3d783e10fae515c1ed889084ab0b347938e971d0207b424a8483081e104c53c89791e2e2a6c3fd87af0fae1c2433688911c4638fc12a8e2e92f33c9c53c8e9703da103c2458411168a25e47148b510d761ac44248b2d138a2d0459c87170ace467c2158b3492f33c9c1668a7919ea2b7c3818b3d0f1602dc74b86e3082a103c20887af23e60f843eb8b4128ae18ec32c8979139650ec5a4878f049a0f6eb5c910e859b3c9c74b81ed059a0f6c70d4c3f881e10448ab83e922fd0b3679381ed187e29e205bcf2703da02dc53c82cd187f2a4442b8a88859b07b47408f27016e29e461f87ad14e2103c3c78a8910960b345498e3f1d7d30fe53c8a8d10ba2a22406c7ad092a120c20a802b09161f74768880c8ff738a45a2475187c649d205bcf271d2e3a040f6840f016e3c641ed8c871e160e7a1edc49509061adc382439f997a0e7c3fd82a1224d0e7e7b682951eed02de0f68e811d2e3c9c207802509160e7c17b87e313461f741a083db049a02dc5ac878f1c5210d47988b44873f3cec0f68e811d2e3c9c3a88483003a027487d8e8103da103c61d8f31081e2d1456f8abd16120e7c167912721ea0ddc182902f02f23fa261dc40f21192cce55e82df15a11d46207802509160a1461f8f1716662a6c55890fb10be211c5518ab70fc603d454c80b70ea230ea79dc23d1d2d3cc61f4907a9e4f3a042004f19892a120c24587330d5e1c1278bc49509061adc3844ee99e263ba45484f1395120d9c5a24f0b804a43aa776c3e126f53ba64278a8c9dcb0cc492b4cb9892a1054245841119713b863d78ebf8fae0932617c34b185d30fe61f8eed1dc209a475f4c87990e2af276dc7910d053b5e2c180749d8f2bb40f84ec397b2210c5ef4ebda36644e41508f909d372b44569884f15a93a067408e97881e429a747c49509061c2c1718e1a9d17120c20a840f0826557434193649d0f10ac8cd4e838d5a01e273cc493090615ec73c4e81848639fe00e8025250d39e62c085da9c37386c5f38be310a62d12739c02509160b8c927485190a22ecc5dc884f175d21464288be710b62fba428c85510a22f8a737ce2917d6211c5f14e6b95de21345824e4f956e2ab44218ab09c5338a4425885d17e539264218ad89c6f38dc425885717e938de5f5884117cd38a65a888431691386e70d8b4d109e2d2270dc85d10ae2fba6f9c85d1765374e96180b09b9f422c05c8f5a98e70d9c6394dcd9b723c4a6e5c01d004a01da158c49309164ef430841ed83da0ac24cbc01d004a265a6e4c20d0d510ac61588db9218d36f63cd81f69b7335fc7ad8005211602fc75c4d7f81763ae2158c2b11afe431a6d2c01d278610026cdd0fb06c24ff4340439f961228ac1cf839719ea2b7a6cbcadf07322c226bfd0df09164f4a33fc025003a4442158c01d0562422c9e182b12116120c207801d013a26dc129909d215a365c87190610cfe41da3a8c75115360e5456f4751871e0e3454b42b19afe0b044dc8483003a) (ReplayFast.packedGroup 6 0x65c71b81971e4e07b45a88b4d107e0b4459c4225a24604220cbcf27032e08943c58b4c832f05040998163016e07b42498483081e00743c787d71dc2202417a83371c96065c15d8625015a36fc2ee87470af61e22112c1410266058c05b84930906103c300857b0bc61a9c0998163003a14bc01781410c0215ec08484830926178c2078b011712038c7fd85bf177208a411246018c021e2e099816302821ac442946a78d4e42a23c4caf901ba282a358c493090617842b985e28d4f07b43f7840f2145180609981630a5e00740178101081e284c58085c381ba3f22297c1ed05a214ae353885710b22eba168c1410266058c00e802f0b0215cc0818c2a828307b40a087888453124c017815f197a056a0a0c13302c602dc249840f005e08a40a082d102be14ac5e281631c5d14ae05b82d1026600bc0b1849302be058c2419261081e30ec2e18ea8828304cc0b1801d005e0504084853d0266058c00e802f02121e6479380b703da202464387d70d62203459c41419e4e02dc0a08adf101e07b405b8f27026614bc207852b16a2211459c85d31662038c7e4452f881e392c5a28747015914ae3eb87af02c6124c241840f005e09343cc8b310bba038c07a8ff102b60e5c4d68b08828307b4207841310be211c42e81410f32151c2e98bae828305045f64225881e058c241801d0449050609981630926120c20785dd1f92058c249840f005e0ff407a815b135a14ac0a08adb01c62c3a0a0c391028114ae52780e314b10ff65c680e3160908a609981631e4e07b4207801d005e2d242978bed0ba62e141148afd02120e8c0718ff0845304cc7938b49016e08a4168c79b0fba202a114c40f16460e44846422581360ff2099cf2703da04cc1688229044a386c2eb852b0a5f22545d9452b83da3c9c09982d10452089470d85d710be21745d742d5882a103c8f7422584520b4409980b703da08942eb8ca904ab238c430884b1781089612a852f038608a409981ed00620074208898f196a07dc16a87c310ae2f5457c8a8904020d2c1d2822484ab14bc012852b04aa0dc2295c1ed0452086c3008aed0a5e070c16885b5026632d416a885710b22be45d78bc70f1630bc2ea856712122e045cb895f0a2214aa65ac031003a3b1c0fc498f85a214bc01283711cf24c8a297c52f2aaa14bc11482d102663c9c05b81ed1c3607b42eb879b220e1ac2297cf2703da14bc70d852f04520b4409981ed0bae25e644a89619be62eba44ac86110be2f8a358c6b11782211c5d946b190be21345f9452f912a14bc300c0b7195204cc16885d7045207b424a840f091618044718a150d625b4c3978e6e91c72fac4268bae8a5f22543c7813305a2175c2978229016e07b447187711015238e3c787ad081e093465487dd1cd6072487f838d162a213459448958a5e19341148f2703da263c5808cb5112a25e420784111522072432684151c6e2f9c36082db23e60bb487a48958f1608a41a582d10b6a04cc0f684150826372c2ea8b891c6e159c5cf85110a56258444a88e31cf24a5c5098b25071a28426e5c6a703d932d61688493090615dc2be85da9377086c4dd498f8a5e1e0c11481ed10b2215c16885b502662be45d785670baa2e5c5c085110a56258444a946b0b02282a4c4c57d0cbb16046e5452f84520b440998f27016e07b432e8e1b0a5e2f3c42b8bc68cbb105420785d70cba596c5d2885f179519762978ba510c22f1a114cf27016e07b420a840f04521974342852f0f2e386a32ecf270cba2cf2406c84516a1197611482d102663c9c05b81ed081e10445a2865d169a386c374919d2216203453c81c92aaa2b7a406cf2703da2d1442a8b39016e103c245880d0afa52344c4465d8bae32d459c42299d0e3c9c1148b3d169a1e0c0e182d10b6a04cc0f68b451c3621543748b390ace175459a8b310a2219744c7895f0a553a1e16881331e4e02dc0f685d716722d1465ac84910b62d446548b4884530b440998f27016e07b411485d70f2e202c59c87d714c32d444248b4484533c9c05b81ed082a103c00e80251c362bb43c88e79045219f2168cf27016e0b44429880f1699203635886bb168a2d04596885510190b4642980b7101e0b445304c2d9c3607b2530c1ed0f133c9c70d41c7882a103c0e281c716022f3c3cf868485a304cc5f682d105aa555416a81ed081e0074017841116021e244718a610d621aec5f38bdb16d221845dc85810ae6159c5098cb517122e7c070842b1ff1238e207801d005e1e4c5c488e3142632d407087c11ff9238e20a840f08221f042c1856f004e2da45cf8e8717b51e2658080b70a5e2f3c54881c9081e4142297c415081e3cc216ac0b703da1054207801d004a0b5457687910cfa1ad45f3886124fa2ee216ac1c3179e0b54580878b0a5e2ee42b98b890b02284c630890912be159c6168b9e8a5f14bc0f642d583da078c615952b1522036c07f835317121e2416a86a7977214be4308be685ab284c2b3852f173d0b465f680b7081e00c400e8ab30d4e0b445e781f903ea0dc411c8be705aa1bac8af42d183862acc0f684150826104457687c30f222a445ed8e3717ce0d4c16882010f524a5c4308221164a2ee447182f3077e16042b38b9d142604445cf4f318f221a12353cbed156602dc3534bed816e203a353c483081e007404e86a68267)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39cc0ab46478402036c1608353044223ac449812b0276284a2a7c40f004a122c20882910e32493c8d9854f0fda3c8a0e3c13117de12542418415081e1e440e38cad078f1c2c33e41c7838e04c45f780250d6a2f420e3c13117de1e4420a840f003a009434186b500f104c654882c106b604c41e38839038e2b540ff82ed05d20fe49fe8b012566534a0e3c3c715220d6c3da82c1082a10440e382e310f647cc5ed8201256627b454841c795220f1c41c813106b60b0424a8483082a2acc38581c70c8e28343bc8c7e8c8f0f1c1778a91090612543858ab3038e20e4098835b0f6a0b04aae879f0c8e21e43908b890efe31fa390c0250aea4a22323cbe710720d6c20a8413082221bc8f992972ce62ee45ed8b2509fe08048488721073623b452289d52a9a53945c441c78386071a098ca9105822f3c0988ad503fe22ca098ca91179e1ed416084150822191c41c813113a226d43b781fd04022f6c35491f30e222f9c43d874f05c61bac559476f979e2a443da8647107204c44e888e906b60b041134647979e2a4420a8031003a10440cb812f169a2fd417191f30d7e2acc0fa86468b4b16943b74063807a018a4b3c49724951a460ba869085e70f5c17942d18c2e0b424afc2572c9511de2578476821f0f3c08749098816306a480cb170159238e0308c62918f12bc69248bf8752338242cc84b1af9158601b856088e313ac23848538956350211ac6250469214602595d683ab21d40ea483f896a544a406c78f19811bd622e86f4887713ac21d480b87ae590203dc7eb00f520262578e5c8b7712bc2dd429f84ba0a7a3fcc0372c991fa626d95f2816b163c05a478b84c24c5a3c4c08723e91dbe3b78b2a8a4300fc290406384ea018a3c2c4a929311ac62588e848d4f00dcb2f4691895e529a32ec4ab282d196624393d08c035bdc8c045dd8f624c7a2eac4b12489170e13191028ac309ecb49454f8ff24772297c4ab2ba1144625595da878f01ec0128197169a04bc5fa83d7003a27da1d9c4150822560a126c01d004a484a03dc1ed049a01ec428435f82be059207fc1c917a501ee0f6812f049a0ecc07f83d707fe0f1c03d81ed025e09341d9884f01fe0da41af8a0b15f250ec4e592950a220e643f18b1e8a232f8432c43c78a2207b412680ff025e0ecc1eb84950906007401283c71d7e1c2a1e3c2c103da09342978e9b00f604bc1d9856517361eac07f83d7032e120c00e854f013a0ffc9238c2712160d247748afd141e1f8c0ff82f102222c8c1e393848a9f01ec22080b7004a14bc245924f0fda09345f181ed025e0ecc07f84950a561fbc3f887390dd21d145e5854f0e661ab4779454fac1e3c443138f1a8a5f09345f181ed025e0ecc03d844101fe02dc241801d004a122c28882e31d1e388c04e86ed0a5649446e9452b8fda3ad203dc24d01fe04bc0f6801d004a0ecc1eb852b08060d9c03d452b849a14ac5f18b6501fe02dc0f684950906122c20889bb151a0b9c2838e230e161bb412194f48a5703fc0f6812f049a0ecc1eb81970ef6213c28882c107fe10542088f131fc207fc1008e9b23e62f52288c40101fd0ece5f9884f17d50aee2be82ba849b09342be83b287b710c45418a73039629ba1d9c65d049b03fc1b581ed025e4b4c1264371832a074a07fc3711859038e207841301fe17540714371832e02dc0f68411168a215459c85730ace16042be8b31166a280459684190a22044459e8aed0f86231c53c8b410a9e0d641008967117e23a43488741044d0cae5d88370849b2fac42a8bc0825f07b440a812f049a3c62179c49509260d041e88a1c85b715c400e8025058b15d403b424d908620f45f7412f902a07b416282db0ae60bcc126832b160202dc20885670afa16045cf8b69142610641a78bcf0f8604bc5ed424d85ea0932195c1ed107a0b6c2b982f3016e104457c85670afa16045cb8b61141604cc1a787c3025e2f52179cb89107a2e0216dc2db107a20fc5d742db97ce21245dc412f885604ba126c7ad092a124c3ca824d0fd20f4492342c5832e07b41d98b4c832f07b40cb88151c6d065e1f38c2d032e2fd40f68415082610441628aed0f221f0c548929717b614ac5f3835305b6080459287a90ace160417983bf173e284c0889384858b065c05b81ed179e14ac2be8b69083215cc5c4419783da14ac0cb8573058a07b442b80b7044b04cc11242c583da215c1f384150826104457687910f86160471b8b811512282c5ea8567252e1e141a987a904022e5c58f851102220bcc1df8393173a0cac48089691422153c57c842b0ac20dc215dcb6d17a610645c642258afa2d820cbc1ed07ce386a0a0c0b715da04ce5e384191701038e3d0854681bb2e040718af8816f07b420780b71e4e04cc0b18141032e0aec11282c50d620f6c85480dd17ea1fbc7fd857307f903760f682c501ba103c099822505762104580852f0b86284a297c14103da065c1628f270b020f6a06ec13302c6050416282250d620aec79380b703da103c5a68adf21521fbc7fd80dd01c628042bd8b3087b70f6c5a88b4d107e2ce2168c25514c10b160a0878f044a04cc0b180b70926120c207801d005e202c3ee815f01362f12112c2bb028204cc0b1801d005e089215dc0b70576203c0a087950266058c2498483003a00bc61582c5020616042ee42bb83da) (ReplayFast.packedGroup 6 0x1c6c203c6e922f90bce101871d10fa27ac4ca82f313c62f1a1f6c48b092a1cd45f38ad517b62fd4179c2cf0e2e42220e3c48b092a014439a836302620bcc5f38ad5038e2f6a179c0511072122c24a873506c60094927813123120cdc1de82f307aa1e7c1f6840717d6071c5ef440786c6101c5ea8a5f059e1c6c0528f80880f1f3c43e89eb139a071c5f194d315f10fb65688ad915a62b3455c871728da2794a6941c7859e27b20cac6b7038d014602883d7032e29bc43586171052209c41c83dd005e124c1f18161077a122c012924f0262180c0ca83ed157a2b4456a8ad3148a2aec62b892f15961ae4a2043ed8822252c1b1802f092605842078407073e12841f680a51efa3e047b48f791e7a021c36884430b3650a438c873b17b62d045ec892f16350fb61b18197107229a452a8a6314a2297c53384fd07261c6452b83ed22f61ae452e41958c06122c012924f0e4240c48b88f7b22d606544dd8a4c94df1ebc0288337082a104c1eb8197104639043bb4a6194c22ebc27d8b6094c313f427f8b56948b2b4427e8abe943b02e4756405180a20d9c509c13107f526ee4dd8f7b052a3dba4ddc29713752846862810513f702f484449f7891600949278131059e263c5d489ed8e3242224c7c2cf09fe45c44dd8f7a86c710542088dc886bb11ac373405186c6180c1ae807b09160094927813100a21c844c749bb854244a24c7c40f015a1ebc2458025249e125420a801d0822041483e907b20fe110c83182a121121ccc10686a50d6652ec52b4787841a1a1e35986a486c7180c098841120fa2af4301835d0262103c83d8ad100f61c8483f844309fe2afc563807310d60d8c569460396660b2c1678b4486bb122c012924f15aa1a1c5a683c1032e20e45f382cf026210440288a690e4241fc27e84ff16d22ee42b2886b0c0601cc5cf8bef035e284c0888c5706860d745e794c917b51a1e56a8be7059e04c4343886f2ce62ee43acc4ff20fd1a1e1b3813108050d761ae87a904060b2c633868712561d644e6878692d3038469048ed86a253a4a6948eb88261044092855a91872fcc2f68bb28f0f0d743dc477b8f0e1dec57e48b3988e493a43ec71d28f10d8e03d883906ae1dec3dc89d313aa224c5478c6713f60d8c09583a9074a036c54a961915711f46241801d013628940f1828e8f47009424583d507a644cc5368c7b15b116de2db82b88f2b493c899937a8f23456432a916e8edf1ee433fd56513a919f60cb8413082204942ad862d10f9153e5e78b3d17963bc457943c7a49e055a0cbc19700f62d32097c07b025e2fd20e3c4950906105420781c70f22079c1e341318262090c2a745f589fa324a2a7c495090617d4382813104361054207802509161044013876f04a60b9c170924f0e66153c8d8867f1f52479c4db905b2292426402082a1036a4e3c56a8abd11e60e947ed454f82621dbc2fa854f178e0b845688411082a009c24584950e660094927840f1d7a08dcb0f454f8916125420884150262009c3b782e10e66009492782e70bea19f441c8483081e1e545e78bc3167a2b2c38c91b31f56029452e87a30a9e3c8c60c85068f47120c00e809b15f6464c1c98b188f2b104420a8131004e0b04241840f0dd22f6c56a8c4f0e3213d48d9854f136e587a3b7c5f5092a120c382801d013a19fc392c725156638fc55647258fa21bb43758bce8cff3c8400284112392103c8d8848309163c043f68c1f23b519f62088415004e125424187050916065c03d8be7169a2f3c5ed82e705ca2acc56a87330dd61c648f345f5826212542418415081e122c20885f51072065c03d812f169a2fd417382e507ae1c2c33f80270cfa1ccc3af88308cff1254207848b04721abc3708ace8beb07b4098824302621254241840f0bea1c2c55045f58e4204c4207801d004a122c0f382e1080a493c9e181568b7b00740128ed700f1035608c80d48af30074281c025255e3c2a218c2e3158d0f3e38c8bde875f01ec41c8b9717c62fac531877b003e1f3c1e785f52d8a272216ac1c30dc61a12126c3a507262b6a115c111118504c600e8025250e04c20fac6e923bd04c60fa813100f6124c241801d004a2a24002807900ea19fc09b85830afe15e409d961d110629fc53d801b09fe16f45399091200a0ebc1828a6f0456444a0fac13100f607d400e93c3091600149ba815683eb07d40e1813100f60b0420a840f0062007420980250822101416a80ad00f201d409b85830afe15e4441887905c60fdc00d87af0f4609343bb8219103e1a8216ac40f03ea070c20281f50862070c098807b05de0fe418a801d004a01d409ac135003507d624a84830062007482d850303ea07c438582d48a0704c403d85030e4318dcb3946479d5e1fd4753452b8e4a06ba281d05b000a08ae13f8483136e04c403d840f082208ac2498483082a103c018801d0c66191c2f0926903ee33f4aa68c2b110508ae295822b0e42140c77e4721803a009403c8c191d5d14ae2078411215253d429546478926120c9c841c7882a103c76d41318c8e39fc82d8647038e2f3c0988bef15220724aaa8b008c8f071c0988bef006200740fb962106ca1e5432387c5032e2d3417983fe8c8f04c45f78031038e00740fb83650f2a07d418c8483136e070c5488415082230fc3908b4d05da191ca908bda8e43)) (q (ReplayFast.packedGroup 6 0x1c745ea4325816e2ac450a86bb0d6e0c921e3d0f11d96097476e4249848608dc40690f11646092476e438b9dea08dc8784325954e106454e42f3857a15e453f8a8910b616f454642bd85e639fc1b38243057a0d8c74b83fa857b01440f6886909161254397824306ce0c9411e8233057a0e2c62f8341066e0ebe2a282868717014443a96730906007404e87631b22151410583fb155a2a8c54a83d509fe31ec5254325804a122c3ca42f380a207b443a967310d2120c00e802509160bcc1fb832518be0b9404e83c6864b104420a81950d422a245498a7f150a1c5c27f91dc85e707b402888752ce6009424586e722660b3e1fd9199051f0d9c785424d85b242020e3c35b0402301c1134131976638e4563407b8b0a457a028c07b00a239fa097c03b26d101ee0e38131025e01ea098c05115220b745f3412f838e04bc0288155003a009403a836902620fecae283d307ae21e42b481e315120ebc5f341e385ba0b3c53841c7826242120cbc3d10709065624a801d00560094245802f08222c740c4c7310e5d05560aa8a8905b22d120aac2dd05be29e2097c5bd00a301440c481550386078c0e3812f00f620e40cb8725032a09343768b4515f258ac5f1424d80f620e454b8ab107da21b20cbc155038e04bc02882090262125424581e7032e0ecc0fa872f00a204bc03d8209026207d440f812f038e05540cb824d00f6196c37182f3082a104c3df89010eed0936097807b0cb605540f181c70dc60bcc0288209026212542418415081e0074209848b013a079c0cb83b303ea2c0c39782b50fc6207c0f2824d1c8e2cfa0fac025091616da0aac1f503c6071c37182f3025e01440988495082a103c00e802509160c941478725141a101435c875d048a01dc1b680b102aa1b8c1478c3507da535413b904c864b0074241809d038e1b8c098828683eb078c0e386e305e604bc0988415081e0bdc3b280ad0d0a2fa412690911c42391c3a4962683c7071c0f18495082a1c940f4879f1419078e1b08051041204c401281e32c322ec412341c7892a120c0fa87050e16071c1b093fc838f120c24a81f5025e01ec1928705032a21ec3f1824d05e604c483c812f092a120c0fa8705032a1dec19285a700a201ec43d83e10cb620e4104841508260094078937b071619f440f87770f3a071c16f84068b4f0bd417b89b9049a4242203ca0115be2d2459a896916610fb654d83a5152d07d617981f502620a1c2d3424d849a365a192c18900a107d6241849503ea079c385801d013a0bcc098854e83eb04bc2038325092a120c38281c305e601441048131091618ec2d381e303ea0ecc58183ed056907d603d8415082221ec8f981f48cb71eb43d7887a8c770fb415c45a78906007404e854f87da39da203c49509061c1417980510262288c1f6c40f03ca42a2192c05102620c941e991988717082424a8025091603c49bd94cb06d90c96097807b064a1f14245802505e6125424187051cc2014419287ad06da02c41048131056a32e415c432585e6125424187051cc204bc03d8051041204c4012887b0f5e0f841b680f083eb153c3c1807b107207d45a08b4915be196ca778ca483eb1e0c5fd81f517b22bf41d2838a83eb1e0c03d88390f723bc44e88af51316196a0cbc1c30e4a078c0cb86e90a9d071e5f18b9714162be44b48b80832f2d145f18ef115f104be5f38051025e0b7c5a6818986ce0f4c509412f825e2f9c0288209026212542418415081e0094245841105e6062439786a503ea1abc5b48705179e13f43c88bd121ed06261798131081e02b42458495025e532c028801d004a10441f0819716d24fc40c441978822105402891f317b60bcc098840f092a04bc3888be709060fb435c86bb0e0a2f3c5f7877d032e20e41928b4d10de2ee427f916f0f22324c39290f706a2071a192c35719e227244c889e3064a315a1f6c05105e604c42458495025e532c5f38197081e02b43888415082620e440f87770ef21efc5f787b722ba27444da874f0dc61d82179c0510e42065a0fac41508221a1a0cbcc73032d04be0988051082a10448f88bdb17ce04bc38b8eed17e904be5f381310906122c09781f522f61ae42838b6909fa45c20facbe700a20824098802509160b7c5a68367057a5714058412f97ce01441048131025e0b7cb1d8b4c838f078c580412f979e125424187050262103c8b0917d22f6195411e90fc80a304c424a848b00a21cd41b1812f1072071c0ca81f517ce2b545ed8bcf17ea0b3c38d8c4f22f613f435d8b6883eb125424181c7032a1c1424580510e6a0d8c09881f50c060bcc5f58bdf15b2209c5e942f380a2122c24a873506c6071c0ca81f50c06120c382812f107204c43e782f307da2f545e382030e3a21f431d85a713d50fb6098848b092a014439a8363038e0654241870503ea180c179812f0e3645f437483ed0e4245c21f6c4fd28821aec5ad42f395a22b345658717080d07d624a84830e0a04bc2458735004a493c09888772ce60bcc1f68ad1158e2b34565871709fe07d21f6d67309160094927813113ee2f5438e8a1085e7122c24a873517d62f044c78ad8838f0144097848b092a1cd41b18131090621ec0e3870507da0bcc5f58bdf15b22f4c16788278e32101a179c83905e62b445668acb0e2e1ba487042f38f9e0bcc5ea8bc3059e) (q (ReplayFast.packedGroup 6 0x65c3cc82b10c2e59cc20a8025091610441b382e718be0af462d833d22663a5c56886a9079e284215ec051057a21240f68873003a120c04e82491c62065c3cc82b10c2e59cc209926309260094245841106ce0b9c62f95c5067e44cc308855b06ba162215ec051003a120c04e82491c62065c3cc82b10c2e59cc9318f0b09fe1e8c62f42b190d24a8206ecbeb10d203720e2c9cd118207140958a0e838b534c1d58a72832f0074241809d0c2e014400d8197038a20e4439967317022e1427f821307aa082c62f89eb141229ea109c8150c2e124c24582128493185c00d80510926122c96080ff15ce065c40a81c5107221ccb398b81170a13fca6989c914ca082c109ca590c2217c485f420b98d22c3ca2f85e70bda23ac5b841c5803604c609881ec832f014400d8b8d10d207b46d280dd10b632a45c2413190922e0207fc799004d03765c08beb0fae329a013c40f082617642a3401b804e086c00e80250036014406e945b00e90376028801b2582148c00e802f026a040a00dc01d0a4600bc098810901fe084c00d8a3f01ba2ebc0cac5bf1f9d04c600d802700a2120c00e8131038a20e4439819515f22f8c1a680e1121a282c4e8836911d2065c04e8c5b25162b420cbc05100360384505836901fe59cc013821b03161ff40cb95c51cfe03620cbc02f032e30020e2c02704360074012807506d251841ff83d7056207120cac415081e20e44398af917c61e3447681c3003e07240ca8bc6838b0f5c1e9833d0916009405880ff003610542088ad114c63a5c5f58baf2ce61aa41f695a318f504c600e802f148d03fe00e80270436140a00fcaf9038a2ab200dc027043616f401382dd00a2007c43a80ad01fe04c400d8afd069a082c110890b141d0886630890711d2088a105c41508220cf41de83d31d2e0f541eb8ad30d52299c0ff83cf014a23ec110401b804e014400f821b003a00940e3833f003601d20e3c875248d04c60288027003e0b7443a80ad01fe07b41ad88430262071c3cd8ee10f760c941e99246838f21d458283d728ae03d44c285e7038d04c6028801f10ea07b4421802705ba02b409880ff043612542418415082209243cb8dbd0d7e0af4129870903aa082c8f98a49075a273a105c01d0906094c04e82e904150af643a821b057a0f5c4059457130a1cac2f3877f28761eec5fe89c9158a0ca493d854c857b07b455b943b0f76272c15e8324849321d40f688430efe02b407f8ee128761eec12489cb064a2adc15ed29507a60b8c6309225142d09267708843082a104c5fe89cf04020e547618b290f621f743bb40ff90ea07b420a840f0386564c12480ff0f2e1a147708703064207147274249838610542078afd039207145e58ab1032b1e5c7844131804e0b74028801f10ea02b40f6880d0262070cac981950f2e03fc57e81c9179503fe0e1959310ea07b41ad884301fe0f5ca2b80f5130a179c0e381c914ba27fc5c941c7949e27fc57540ff81fe0c820cac1c3082a103c7708683064207243fd8bd282630144013821b05ba007c43a80ad101a07b4098805110ea265c40680ad03da120c82d8dbd1dc22fcc0ca83c71d861c5c8bd89b71e46014477081951cda21d405b8025091606e43f691e7226639cc9238e8a82630b7410d877f20b636f477083c72d663b0a00fc02705ba01440568249057a0d6c3bf8131071631fc028802705ba103c0568249057a04c400f83c707161dfc20a81c32b26544416e81c71786072457a401f804e0af43bf805105ba103c056824902620e2c00f89d1136a105416a84ff0eaa1b8c2bc81c32cb609240288027057a0b74056813107161dfc16a84ff04360d6c6498711082a104435f86a903fa3f822bcc2dd0efe354216ac027057a1dfc02882dd081e02b412481310716007c4e889b511d22724532835b043610545e085790b0a169c2db8ba904021c5c11082d50e9d16de20a841308221ec44ae91f10eee298456387cd0799169e24a848b0e221cbc3a986ad14c1161620a8413082250ac35f87770f9a1f740368b15158e0f2c24891f08af3009c15e877f00a20b74056824902620e2c1ad87970f362e945778407839231fa1c5c84310b62f02098c77f043621a44058ee103da1e5c3cd8dbd10b62e9457781c920b61cac09842bd8492009c16e9673015a086c2918051004a2ecc27f82bd10d20f5c40594571dc21e5c3cd8dbd17962bf40e4905b21ee1cac9288ad31ec6029453394612b490af61248bb309fe009c16e9673015a086c028841508262fcc42481ed057a1ec41e3838b05e623dc36343c7882a10440ca86a08717009c16e9673015a09245d98bf3109207b4028821b09fe0af43d8841508261ab45e582f30eee1e6c6de8afd03924152179c41508221f343ee83cd16462b4c1e5957c857b2fcc20780ad00a21254241841509161cbc5ec871722e2399c8ee91a90a8a1b1435f91df08821e5c0dc8685136e3c42124c027043616f2013c495082a122c20882bd10720bcc124838b05ca1ccc121802687173a5c1b38402849320e4124838b107210021c5c7b506c601444058483003a0b9c172809d1c9e0c941e7838b046e0f1a192ce4915a109260288483003a1004173809d064a59941728363101609245688ad315b22b3450a871704720f1c1c5424986c6202c12483cf87da0f3c5f543ed8e36) (ReplayFast.packedGroup 6 0x1e64039caff0315009e028840f003a00bc01380731072037c3bc87990f2e1e3c3cd936b1002320c4fa8a311476290c51280e11f923f5432a88ec81bf03fc00d80270262014477080731072124c20a801d082600bc06f8a2b13ea29241aa83c5020615143bb8c970f9a057c51381d3022204ac2f3945f13de27c44c08a8f0c46518c1f980bf071e0e3465187d1143d04ae0e9801b14560d542078413004a122c20888eb0ab602c450c810d0aba17c4095812c82230d545248493081e122c3058a33022217b409690950257429445e88c92191040e249848b0f662dec70385ed1465037e039801b02620144b4684150826037a07fc0730262014420a8413146e05dc06fc0ff0eed01ce00d813100a207b40398b3901be3b8412a40df80a21e3c087407383da009c028801d005e01cc06f810302561e3c44a412b909a04c402888951dc230ac0954131ace637da095ca49171a0ff40ca40df80e607b40138051081e00742098025005e1e642a3889506560402039c1ed0036009c028840f003a104c017812b01be151c08082f500e5037e5008a2b003a00bc0818b310b7e037c7e7412b803628ac028801d005e1e643cd936b17ee0654598410f8036258459c41059692216c5a240739dc20b42013c027005e0144249943e80df2cd42f68b50804f009c03984410036103c27c8a2b14360b64126907920f6074c464813b1f89009e00d848300620074012848b005e141427c8a2b146e01bc3b184fb1bee41fc1658a1d1442311c082401b804e00bc249810f07a2057c1eb83d5004a122c899833706820cfc00d8483003a026c02884130822100443a82b10a8a59cc3088c350a9e156c0ec8a9919022d2a087c01b059d03fe249802f0fba1ff4015c15f09f1006e028802b10ea59cc1fb886909060074013809b0036103c01280ff18be39cc171807500f21104087810502561fb444b412b825613fc756412b8926122c5c08beb0ac6182c5cb85ed1d61043e00e80252ce601e4220848b092a1cd45e08baf158e1c6c1bd91cb1d6d03fe1608051005621d40568483003a009c04d801b01fe28dc5ba8aa30f32024420a84131d4e36241cd87770fba2c5207fc2c100a200ac43a9673015a0fdc241801d004e026c0878a3f143e13fc84880ff04f637ec2a290c2821f124c241802f01fe024455684ff2122303ca9e95b881ff3a9c6c48ead0a8a13fc75a8def155900ae01581ed025603fc087884910862eca087cf17175d03fe07f801d004a043a095c02b058202b402880ff0f323b840f6801d004a2f045f5885b17e6043e2bd857700ed03fe01582c1015a07b400d805116ea2e04424885b171a2e1406ec78f1dc100ae241801d004e026c00d8051004a00bc01582db171a28c41eb880b28ae08a40e3925102122b9c6668165161e189c1cb8c34805720540f680dd108603740f6801b00a2103c209802501fe262401582cc81ff120c00e80270136006c02884930ba62e14518836b187e15f45a98c3709fa303a06ec01b00a2103c20980251702174c015c7990a8e15c4514402780a2007401280ff0582009c05680dd03aa3694015890b021d037607f82c1004e02b406e8051003600740128b750bb203e44078da50056043e55483fe804f03fc06e8051003620e4434887510e60fdc5d78bc116ea2eccaa68799004e03e457780db140a0d3ca6987811392272c5329295061a043c4d18b14821f1f541ca806d08622a8a07fc0dd00a2006c200883910ea21cc5ba8bb32a9a1e6401380f915de036c50294d313a6224c09540dd80a2006c30b80ff021e04c420088692ce6037455b82d70eb104c630b9673058202b40988197021e006c028854501ba13fc6fd419780a2065c16080ad026200ac0f1828f07fd00ae24a849309061054015848b06820f441ea8ed12b6904c608780510036071409883f707ae203c2ec8b8c838b078c1474131821e078c0cb80510036009424583ff10d23c2c5c682e50f32009c9278212821f065c0288025091604c43cc85d9004e061c1058721021e1d9c3b881c507f255e4109d6e702ad07160288131032e176424982132b6a0f540f1801d004a2aa41fd410f80a204c42ec81970926084cada83d501fe078caa68799004e036c0c3813f041620e4439810f24da1b8c0e283fb066a0cb42a241c587aa185c24984150826009424582c1015a1ddc1a28b7b035e493c17284ff038a26cc3aa421380a204c40cb85d9030e082c3cc841303c603fc30b8415004a0bdc3ee83d1192e1ddc3d98335299e0fec9448aa4821f2ab45058af917c60d3ca698aaf13920e5446a8b1f021e1f741c38a6284171e64013849303da05ec424884506d62f8a098c01b0262006c07f8a9f032e185c0289673170237dc27f8dfb1d5a151464441e38c2e014400d945b01f22b9c0f18b8d057a20e4439967317022e1427f94d304262724532820a857b2e3430b8493091600bca30890b0c2229641e885f102c22d5458741e390d24b5207fc19700a2006c15e82d506d2516c62d82e7107221a443980f9170213fc0f18321171903e607c80fe86432b9c561955f17090b9e16a861700a259cc0cb801b0926518448583d107ae56d42ec8b8d170213fc10942d580a2065c78582bd984e0b9c62f82b186820cdc124c5450515065e2418249032e498c7858051003a120c04e82491c62)))) (q (q (ReplayFast.packedGroup 6 0x15ac2b78076821f006c59c8b4509fe20e400d862316710426028880f1072006c408878f29a62d22014c7d50796205401487a7021e295207cc01b00a200742418027013600942458c6926aa02c452a8abd014a0e7203dc07b01f22bba082c34b071a269c18582c117fd03e607c81ed03b20d2c0289673175e0b7c0828b15077e0e347928bb30f1e219440881091781041607c81ed03b2014400d87dd02222d9a07cc0dd175e0b7c056407b80a201ec41c884d10be21845f596f517c501ee028801d0906009c04d81ed03b201ec3eb886518da2044b3980f90696044409583bf071a0fbc848892b09fe27340828be28257014400e8483004e027404d81ed03b21f5c408877918e231b443281c516462c7c5878b1909fe539462b89d319260f044c087111576188c2f38d0a8223006c1ee887e81f301440ca83c3077e293c6348ada80f7014407c812b0f9a1f7408181e317f601ec3de89c913aa299454783ef02220e3458287a70052179c2f68a4f11d62baa088cb290f4e179c2f885ed022229420f1c1e300a203e409587dd02061f340f681d9004e006c24a848b2ce6082c0fe82c102aa0ecc104872f03e907f61a5810303da1054208824d07e60e344938b1f165229940fe881a84172be44fe822905be55a20f1c05101f204ac3ee81030f9a07b40ec80270036082cb398603049a078c4fe8ab904520d545358c6683c7040c1a5838d03c629ac124424d80a20074241809d081e4264848907909fe26dc3e28bbd27ca2f1a124cb1f165201b455d422984522be2105c05102561f7408180f917f601ec0f581e387de319c55c838d157504ae0f681d9025504b610481f480f72bf403d8b2281f307b40ec80f9025907660e39673015a26e47f9909081f30144241801d004e026c07c81ed0036105420887cd0fba040cb39888103c60d2c0ec81c5163e2ca41f9892714ca01b440d8abb03fb1c4438b91f11635078e57c8ae7160a0b7c10589eb13e2259454783f30646536c2b78aea83b30e34848858314c104b60f6812b80362d9a03dc34b17e60e34a31892714ca517c01485e7118601ec53341098f9a078a039c3a3063d009e01382c12ce602b406e81ed003601cc084848b004a02c444087c502ad04260288027058202b406e81ed0036071c20a807316ce1f743e68411021204ac5a28b51161213fc1e583cd2a82560455e8711025904ae0138073058202b406e81ed0036071c0288b670f9a1f740848881020604ac58f8b2909fe1f141e39581163504ae01380730582103cb3980ad01ba07b400d81c71102104409590990f8a340a095c02700e60b0405680dd03da006c0e3805116ce1f74081888107220e341c781d9025628fa0ecc02700e60b0405680dd03da006c0e3805116ce1f343ee810303fa28940ec89fd06aa0fcc4938a6504532c14105c415082201b440d8ab90e221c5c8f88af483fb009c03982c1015a03740f6801b038e0144b468b670fba040c44083652aaa070c105945b143e33d450d82ed186207f4473420b804e0b0405680dd03da006c03988812aaa0094944410980a20b04b3980ad01ba07b400d8881038e2ce45d78bc1162a040c0f18aef1856036c0848391146e516c53e8a0482134244084831e83c70e344d3909102134264493873b2ad901ce01382c1015a03740f6805110ca3b843cb879b03c601cc5d98aef174a0d5c65289d5151e269c58a935518ce2b1a039c1e300a2009c16080ad1dc21e5c06e81ed038e1f5c936886500e6082c5c28b7918ae0f041df8ac326aa2c3a039c051004e0b040568ee10f3603740f681c70fae49b400e802f00e6122c01280b103c6014401382c12ce602b4770879b0f2e03740f681c70fae49b44328493003a00bc084815b190630d44d681d3148628ec513837518ad082e0288027058259cc0568ee10f361de406e81ed038e1f5c9368865003a009401783e3041620dc3889251045204246418c35145a28fc5218a25060213fc64942298a56062a105c1e300a2009c16080ad1dc21e6c3cb80dd03da071c3eb926d10ca0074017860900e6179c00e802f0212320c5218a3b14660d5c62b83272561078e0288027058202b4770879b0f2e1de406e81ed0036071c3eb926d10ca2ce45a28b4916622cf456f84ff06a2329464989c913a61c4493d898103aa179c31141d98276062a0eac413082220dca27833f14aa156c10f8b3481bb006c02880e101ba037a0e3c01b00a25a342a241c58036014430182df26aa2c7a0cac0510f2e1e3c3cd8af315fa2be416f8c5682572be4a2d8c2b1416036c53e4105a9a61ee43bf8ae682070f141df8b2881bf25e40828b38804f037c013801b00a259cc6fb8ee101c30b4412a8b3880f723ac5cd4027804e037c07081ed0256006c02896732d1a37dc2a2819500f6040c0cbc2d305be2ab2081cdf700a2040c83f84ff155901ee00d840f168a2a6c27f82d7212234f403d4195803607b4b46824900a105de3888717025b47c45a0412b8036014420a801d0826009459c8bb30f5a2ebc16f80ad20f21ddc3ee8b15071a0e3c5778aa328b633d403a40e181be006c02887b501c207b40988ee1110104464758b10821f179c475806e8207040c6f18ea520f2151413d9086820713846c48ea70a8a03fe13885f281c31ed400d810f10b6217c5a240df804e01443cd801d005e) (q (ReplayFast.packedGroup 6 0x15cc5c0878f0f5a00ac57c801b082a103c2098aed02aa2a2405682210eee070c00f87030dc100ae01480b703da009c00d805108220bd43cd8ee100562d145f5884717c615cc2c085670afa282c5cb8b61026605043e18a8917aa08040aa822a805701443cd82f51dc200a40f68027003600740128b7d1c5100a6015802900f60d5c41c802f078a01b2015c02b0052014400d80de805f00a403d8357004e0144433883917d60b7c017806d8cfe01b403d402f80a200a401388670782040c9aa8ad8805701ec014802700a2219c41c802b17d62c1416f94d313aa2a3c4d38b29005e0f0c5368c6900e62922015c051004e00ac00d81550582122c24a886700de1a24397812d0c0500ae01483c501ba01ec01483c506ae20e401540dd805201ec1ab802700a2219c41c80dd04521d5c3b740dd86ae559a03dc06f0052009c028886710e220e45f18bf305be1c5c1e2807b15fa037459187d52ade269a06ec029004e0144438807b15fa0d2c4338bf3078a01bc5f182df1072105420982f70fba4d5456980dd0eee1e5c5e581ad2aca266203dc02700a2219c4388bf300de2f8c38b802905be20e420a841305ea1e6c03d8b230fba1ddc06ec341070901ee1e287d5103627c454783f306a62a3467a8ab1071e0c7a037c029004e0144433887110721054208806f17c62fcc5ec82df078a0f1c06e87cd0fba0bcc59184fd16ca1acc546835300f60fca06ec02700a221c40378bd90f62105420980dd15fa0bd43cd877681bb009c028887100de2f643d8802917c60b7c4338bf31072105420980dd16460bdc3bb935500de009c02888710f2e2f2c0148be305be2f644338bf300361254245873515a60d8c38d8dbd05da2a340e490fc81bb0f1420a8411134e1f5403dc92714ca55fc40d957315a501be014802700a2219c41c8415082201bc5ea8beb078a01ec57c878129a627244e589d514ca4a5454780dd01c20bdc19c8b1f0d521f5424840e180a2009c57c88670f6200a441c8495082a104c24585450eee1e5c5e38241155a041458f81c526aa1cd41b180f881bb00a4013805110ce2fac1e2883900361f343ee881b163e1c444d3836302a901ee028802710ce00a45f583c50f620d5c41c801b082a104c20882f50f361ddc3e687bd139227545328a8f10360fcc38891f10c0501be014802700a2219c41c806f00f6037407080e302122c141e2810d18ae2bca086c01d004a3a0a084c7b101c60384014835700a220e420a840f08261e04a6989d5151e269c0848797015a15143bb86850fba070c63f8a74821320e4a6989cb252a038c06e80e10052009c02888710036120c2078031003a07dc36384410212027417783db10da517487a8ebb07420e8cad48a1f0bae43e2084c0e1005220e4a6989d5151e269c3c0835700a203e49aa8a75080e2c6207cc031003a07dc3d8805100360bb405683ae81c703740708029004e01444338839092a122c1b186b30d5e1c4439a80e306ae03e43c094d31926272c27e929516b6090454e40e380520d5c41c805126aa0b8483c80e301f32bcc571877d0be9038e1ab8781071a324c27e8b0a81c30b7c01440dd8052014400d80dd01bf055467a819681bb009c028886700521ec43cd841508260bd43bb87dd02060d5c41c867f00db00a41ab806c80f700a41ab802700a2219c41c8bdf05be0f140f583f280df00a41ab802700a2219c41c83c717be0b7c1e2867f00db20e43de402f86ae00ae33f94d28053006c41c8051004e2d144338b51005221c45a4806f082a104c03d87770fba2c2403689eb139a1ff42498483003a00bca698adf122a2cc4071809b005628aa03dc01b004e01444338b5110e22d245a288390f2e1e6c59e8adf194a27244c88a6500da2c2403d8b41035a4d5455e407b9072006c013805110e22d245a2879b15be1e5c59e8ca513964a543cc8b310052219c5a8806f0a8a103c1e3807b1b7a29e4b3f81c918c215fc500407b80a2009c433801b10722d145a8887116921e6c56f8797167a32944e48a6500da2c2424a848b06c64d5439a406f85ea0bdc56f8b0906a21e0403682a313d501b63ea83cb082a1044036881b02ee2af2014c01b004e01444338b51168a125424584110f661ec4a658b3516821c5c72a8e6d08563582013c051004e01bc0f687fd1006006c20a84132d1a00a2037c13101b900a60988776804f01440148483003a009c04d945b013a33d4785402980a20074013801b00f600a45a887af00de038407c93c301be07b42a28825067202b40fa860281f303842f3801b00f601440148b5100de2d2456f8b39101e20e4a698b4513a613fc4c0862281c3006c03d8051003a120c013809b00522d440378b490fae2b7c209841101c2203c6368839166203e4a69811d0ab6274c2b6810d11262c3450040f9803601ec00e8483004e014404d802916a21f5c070880f168a2ce427f88110eca31b459888390f5e2b7c59a8109139227444e9927b136a224c0ea821f0e2229543a981550c060db463b8a0081c3006c03d8adf00a200742418027013a00a45a8806f16920d443eb8c71167a2ce43718b4509fe037c0f68cf1038e274419b89b5106e1c443a6406f8fae1e3c99c4029803601ec07c8b091672205407081ed005227ac4f789cd13020444037810e822320e400d807b15be007401294d31692) (ReplayFast.packedGroup 6 0x4954371814d021e55841438ba7219641c40439097016a434a0a6c74908164b9c0b1925504a6013c2529075219e021c366814d03a6558486b858f0c321a7c5728441084905362608595281e1934a8390dc828313d400a86e303ca569c84f907b1a8e42ac02d80430816129483390a70282131471893df26ee3f240e98163019a423418787e912be07148524141a146096c043805b0d96102c0a081d3032e558482890a517a2110434f4141894a16543c4960920a1043e260810e802b00540a09255038e0a1a0a0c01526de421400a91b7002a4dbc0a090b524b64dbc973816324aa094c205814d010e1b440ca905a829b4dbc8384141a6de4372087d3030309005627a81c90086569c263925b26664ddc1298163002a41f485c9069213e423c82986d1052a10242508041036a4ba40d690b11c624f7c7e580c1835e074a00ac4c726ee058c99982530086028c04784f50816043c6ee8de1211204cc831907b20f203040da84a10886010445580151c624f7c7e281d3019a0c143e392390b3e167432b86511249005684484c72102051400a81d3145e420ca00858f0299043e263937702c64ccc12980430112075408781411c624f7c0e981cb0da21d0ca1088f3111a23e449b895903b242347e4803d035d076600d808704a6128422180410c5e524c280858d0b36148c30b85db0e02201424e84f11fa206bcb7841cba156426c7eb8041035f0c1448e414183aa043c263937702c64ccc1298141052a1d0c694868b032e072c22181ae8397423485184a3028906be2639377027e061406d942111e624dc3a1933304a60a5469487a911f21b4404384a1008222bc31794930cae16546fe82b2832f508444686d1010e102c0e99561035e110c0cb41afa14651948524197a84222344ac8743052a34a43d484a10a2614046fe86191c05050626393772156433c221804121ba07649bb81632ac2500486b81cb1fad043e20584c726ee058c99982530086496c02d8141021e414482784a10886065c82b8e3127be3f040e980cd12be0ddc3f488f5035e41620cbc6d1010e102c0a2869f032d075683a90670e86110c83881d51c6211ac92d904b008641947e18305098e4ddc02d807701ee347a0ead25b20960104263937720da07540eccecd030907569bb81632ac250048378fc30397163c30c8c52839338ec85441c7974e436a0cad421111a432c84b9465094605140ca90d2838b23d40d7d40b119e5a5a0d6c5950b1e074cab090b2832f41640cad56103a505de46f8ed881eb08e41778c1301ea4b0466f41558b1e18643c2410d80361b5c2638bb509e60224800810d03f61a4c340934b1a2a27120a6cc531f890056263908909e2005404e809b20c641e41298163028a4b940e941458da216541bb814d1211005600a804b281655c4af34141a0be496c8704133a10e496c826413184f22dca096cf491e961dac7a2412b8dae13cc15794cb0d260432091c46d1d5d047612e8ed88233096c9d6411584b617ca088c4a3094a4332087d05f0e864132086c01b0dae13cc04584c30cbe4d5a084c18d033e4c640e94105a802074a081c20d0d5e499a080c8b52bd103e6983927681eb1e847de40f1811a16c48e340ed8f3a4afa074cba12a4e44d437a91530ac6523a071c4ab0d9a06d491e893b1266223447081451109038600d80d3009627740ad92ab035e0a9408c812326d60c5c08040df81da000407440dd86c207a4aa840b7816e02fc05c90a103ca3d3a05bd07f188a41ea03dcead1d523a9405e8e3b1ce101ce00d8211042e00ca037c01b07c251fa036c01b11de4f841c1405180be0862018c06109d6115421c402f8c0e23ba015c2770a2900a64108890804f0ccc95640258b1e1e2200fc58f12fa4bba00ed40724b214ba00dc029016e009c00d806d003a2cf400f857316621064604401f803600ac00e8adf05e201b459e801f005202dc0f6802700a212542458e2916921f5c07a87a506a200bc52a8b3108322cb42b28b35022a4ac42f3943b25920e0c4e483bd07c232e45818b9d157a1acc0ff8a78803b01b400f802b005202dc0f6802700a2217416f80ad00de1f5c07a8ee1005e1e3c5c28afd1796299c20c82f106960f0c5b2856517361eac08a807300f62f6406f8ad307c2007406e81cb15624d541708b23071a41e200ec209006200740fc82e1004a03c206ec051005202dc0568ee10f1e2f2c20c848b004a009c07a80b1209a1fb406e40df84061c6447e40dd979601443eb8029090600741f082e11062027455892350dd63b2203dc41508221e1a039c01f005207b442e8051004e00ac036806f01ea0b7c0568ee10f1e299c5e58afd09160094058801b082a10446de8a8d0392416c35f91f315a60bb40528f5e80df00a40f6884b016e009c00d8e290ae60aea036c01f005207b4013801b00a20074012879700da02b47708e290b022bb403a406d80a21e5c00d8415081e055416f82d700de2a6a00fc02903da006c0288415081e2d1400f8be3108e2fac03687971dc202b40aa819700df079c784406d80362d140288027005207b400f8be3108e2fac07a8a6307861f5c0158af9069602dc0178b8102662d842b28b97022a4ac4a1d85e713aa20cc1c18a8f163e0f841c6860307d500be014802712c6014200fc029016e009c2b9822500a2009c2c08a0b0052))) (q (ReplayFast.packedGroup 6 0x223449f88850cae073497085e5085e032428b90e10d12057c4e08b030f9a0e120aad4b520e6016492e89dd031a0dcc3f18c8b191a43841488734819706d412e80410886128402c840b0106058c0bc8fd50a4e4d1c1828521127624cc46e893f110a07342f280cb255104b6a5a90cd0886426409681d2828308dc0ac412d919238347ea40f5818200547a6840b099a52d47ab84a501ea130492a93bb04a63d0c7a28f49032a04b47a88e312a3606ba096c6cd24aa094cafc87f503a61be49fb899f1e52236476c40f5a96a3d5c07a84c5136e04b207ac0f51ea104ce3fa827702a903d6a5a8f571e921fd47a58443094a13342058f45025a099436695f904fa074c4a68f291eaa149c01f968301e9030609980c1028202f492a81c90dc60a1c5d39084839302f40e3d08726de42120a0c133018200540a0925509ea3d1c1438ba70c9505067a384f526de192a099c01520fa02f47a640c1802a102c26680c1017a016483d84430266050400d84f5002a13149bb8435017a38c47e2951b03a6033401f8043013a094c0b185b50dc612846f08ddd1bc6020c04489b920c60a1c366876b06ee543478a859f0b3a166c84281bb210608f40e2908928a6572c03f8745254e422a03fc07f0ca6261c4728223195d07161bb803f094259ac150873b0ca655ac4c3899b12a625fc310414189ea122406080bd20f6110c25084cd081610d43fa81411f8a149c9a38175126624e449f92410bca187c2e78689211613fc378864d0caa4214826823d0fa5050627a843520f612844dc814082ab1dcc27f91c28283006c6f180430112418c3b595f9209a074c0bc940101a60264242831101c22774a1792ab03360e1481692dd1c4d04ce00d8059017a020c205808909ea421c09984c700824ddc21a906302c606d40a084891c62546c7e281d3053e033484480132002233c4e180fa828302f40219063036a131c04e825326ee058c0208443094205047e28527268e0c14290893b126648e446e888d127e19440e692e10bca0d64100868d2502276a0a0c043098e0274129937702c602f4831804124b6110c250817903a60ddc0a290890dae04ec807893308364214291846b2a5a4c346cd81068183010c0448f4b01823d5c0a084c51c62546c9bb809d1e52058c129801b09ea10d47a5803f03a63d1c3a48443094236b46d884cd08163d14ac7812d0d9a5434731807f0b3e16742cd864b1eb6193c32989871ea608f44f481551eb2206441294532b9635120aac749088600fc366807f0c9a13d43258295000e1a243e941419e9603047ab8f4709ea12247a2874908861b34b118f431e92102c04384cd08861b3434f8f53094236cc02189b908ee57e44cf81d3126e16b49a38f2902f2034ca17813b25560c440cd8eeb25d903067a384f5098e496c9bb8f43028210d47a2816300820554718951b01823ca20aacf4709ea110c250925b1e86010c7a2864b036a0104263937702c610d40a0848902aa04fc2ca8377123a05140c282fd1eb21b5ca96813b08d6086c98681071472148c32687850d0213fc9398d3682ab006c92d8f430082131c2218f471b5a36c427a81d30a2650047ac8f2926fe149c0aa80fa835f3ca47a48f452b1e3d0c36681b5032a09445bb8ed8825b3d2c7a18443025906b618292e702c6495412984c10486118ca83807d2826193409485231db210b406f40d581aa4bb20cbc2930a2103de18e955501ee14ec2c541958c9a541c7aa4189a0ce41cc5c8904a82a7149c2e3414fa11a4d1c7e3414b82762142007c595001e003497441419e9209a47a14015800a0052079c0cd036a00f478a401581e646dc00d801509e64fd402d948726a203cc260925525ce013c04481410232054c0a78287093a17041bf91e9174e1b7c0ef8075084e46642bd857518da21ec98490de828303cc9738185282a03ca088cdb512e903ce00a89b909ea4d44a43818d052203cc2628e312a364ccc9bb81d304a6058c08681e52152419c8468fc90d9a0c3c06694ac821b006ca8d84f327ea016c02193510166022492d900103560ccc1a2811b021a2c1a079c015137213d4079907b1c764e8c2638119032a4212079c015137213d4079909f1c764e8c2638119032a42d2079c01509ea102c26680f32ac204640f281112152419c851908d214a1d243668477010e163ca06411980364d442638bb502a64dda079c4cd002a13d40e98141094604640a59097032e006c0e984f5002a050425181190086016c27993f526a202cc044933326ee0a1c0c286d7176a04ec239824706660dbc0d586070c0a17fc2c380f30311046692d93a32152419c08c908c8297074c27a8141094613344dc814b032a065e26381e52152419c08cc1190299065600d948709e64fd40219351016602249999377050e061436b94cb01a209149d086491865052e02189b91bd611d20a0c01b290e0a449a8818d214641b48498e3b2746095c1bb84c720ae2ed49bb81b50b1a058c125928f0295043e3f38388802b050400a95a7021e41f485c9069032a46dc85841958e924b9c0b1925504a612940d68d0f12aa06540e995612166423ca1987f508821bca0cac253094a423c0a6c00f2bf1043e8db840b25ce058c92a810f2112418c8408087029a074cab09083016a41e20a6c253098234e432695072109043e20592e702c6) (q (ReplayFast.packedGroup 6 0x4ffc2359539026e04f457096e320020bb467690e7014a323a07bcea1000a39c47538e7b060a110c07b8eb6829f097497040f7a7fe11aca9c8d1f09fe1cfc68e86331afd03d675080051d4e39ec1828443094213d46418eaf0a4e148409493ff02ad01fe0018015018a000c27a807f01ea03dc71d812f81763d5a07bc14f0612110c25084cd137213d43b18013017e41e47e2827502e20c1404a812f113619344aa9085022611ac8448dab1b721cfc2808c4d1a3e185c07b414f888602fc83c8fc51b3e420207ac0bf209901fe4dc8ea51b123ad407a8013029e044c03f414f9d4a03d47538ea11cf60c1413484431d6e1d0c759814f100a0a143838cc50cd20c720a7cea71d4239ec1828ea51b7210041f4846b1a2604cea8c89de8227006c2618bb503f60a14a1e40f59d4e3a8473d8305008209a422184a109ea320c7578527268e24ec49c88dd116e4904075861f001a373491c81cd1d66193410d96f281e7110c8e540e39d52032e002895a818b000c06580c481ab5b9c75940cb89ea001410940c58006004c76680c1a10a01fe05f8eb2802b3aa405f907a8027028475280bd1ce1000e06080f509a6000ca5a90b7094a004c9dd905320d2423c00a8fcb035a42d200ad25504a64b9c0bf93f7216205340e940138006427c20480c1296a42dc252804301ea134c847801320a626dc992827d032213140b184412162044c7e5817920d257e40e9401380060304a5a90b704ee195400990b11c62546c7e581d320d20ddc0da8ed916ee5242009c003018252d485b8655094a004c7e581750a4e4aec09984fd0de1004e00180c12dce42d2001c0f50182000c00991b72776505400a807f018a416c84b87f5094a13047e981410c9a336a062c07f0d9a505400a844725ce058c92a82532776013c26089b904862f2423195070cde198401094130c9a148c06280cb035a37ac117939507024d641ef854a8197129482787f50df2266c4d0893f2482173c30f84fb20c21794344939e818b1b342528083011226e47e38fc11b761fd409686f91fae266c57294091fa101fea0a8015094a4eec8328fc320961fd4182907125ce058c92a82530982090c231941300fa148c09480df117222d459789711ffd00569dd909320da415c7e781ad2195004e0608003009e4f0c9dd905d20e642640098fd5035a436a009d4150007004c06080f500860164205808300061314718951b136e02740e98253002a41448469067061e03cc7e440158036030407a80430006131404e825326ee058ca8d81d3136e38c42da8013094a52d402c840b09a6020c16080891372110c07180150ed61b341bb950d1bae37446ea8fc10b3e16742cd803f019a416478a905b0376090c0e2905f28a6572c03f8745254e418200ac443094a01642058083209606247e180410caa24cc49c893d019a0c1449f88b7111e538421780e5036608aa001c013018203d4a5a8043019600544db932504fa06442408485090e05e414d81910882058c11b84a5018a03543fa81131f860994366814f0df258e44cd800324924fac14882e8829f08dc326891f2c123f4a089c7f5094a149c01f9347127222dc92092790b9e193427f86f081ab11ac86540c5846e12942058083137213d46f5909320ca3f1c0a786cd0a4e00fc49d8933127224dc597893f116e255c2f292790d1219342dc909b01aa3194b4c909c802b004c25280c1296a00548519051211a419c3fa80c51f92044c0a0c6cd04ba05da096d2e117ba512a089d051214e19348468fc9060a428c3fa824308d65bcc36390ad101e0c6c3a28d2a818b5b9c85340158196004c06080f50086005404489b90886031407181130ed6375c096816302ea026404d8fc10902121492e92ab13ba03840cd87e3070a0c4c3af81410abe15c4305414197164edc428412d818a044c3b587f5094a04b47e08527268e24ec49c8b2f248211dc27f85ce825b52d40bc940101a61214a1f815f25560e143708c6b2dce587a089d04b026605d47e196e720e1038e22184a500b2102c04182c11bd237948279065008206d45c88655247e0984a63893305320a7491c893f110a0d3421781132709032e00984a5018203d402c840b09a6020c0e980e3019626dc992827d028212042438163030a193409681552dce20220aac443094a102c269906d04ca54341bb859b2192055486782a12bea52120aac3770d9a09940aa8003292223cc92489431336179437c868927f24b2a0aac3770d9a099420e963912664b2cab5829122a904b6b73909681c7428c84695f920cd032e252840b08860314065816f2bf204cc82540cba09e4194020826101c50316849906d0ed6415a009c0c101ea52d402180590816020c85480cb098a38c4a8d9377136e02747ea81d3018a058c82e907304a600fc06681b50026221c46788f32b764a6a065c0c1296a42a406094b5219a110c25090991c2e010c20580f5137241cc09680cb046e26dc992827d09021214243816302f23f542939347126624e4452893f24821794217861f0d12152487180d521c20a8477394d921aa436c0c68615267e21bc50140d58e661cbc1778b0305521f8c1fc80d524bd032e06094b520e6110c25090991c22010c07a80590816134c04182c120ba010412e81b50196026c2408485090e05547ea9347060a24ec499923911ba) (ReplayFast.packedGroup 6 0x63e08880cf24b60a7a042c03d036a0ddc12e8085019a0802067c0cf022310a400140cf854652d4151905526de428426393772122016420586d70536033c0bc81231f9a41fc1828041098e010c04e825326ee058c05190bd20d603ec2548527036a163c14e90c70222193476c9237083d044634096f30fd6086c08885cc819f1b5c20580592122131c021829b013a094c9bb816320fe010402c84d90106028c20582a51bf237d485e906b03a60c1c17f84a9036a0a4c2ca83772cd24ba4646824b25b6246c36a86d3031e064c47980fb08f2221c27790c7019e20944c389c511121a2410e82048537010c04e825326ee058c0448e312a3604d47e68041060a0a6c152d06b123a074a14dd16b22520a6c81842a3853e4dbc75680a3058e090c44b96e7145a00fc84880a30fda12b4ae08dc30882415404a807d036a0c1444e812900c622d420c80de853f287483f429d82ea0fa43f9913f1246007a14dc59b01090a6601c80371fb9072e0ac81ca849b1b5c07a824d0fb61f8438286af0e5d0a3e261831d0f42201c2f1410d8086022402d815902190a1e2468c390e6909862928529130d046608c81fc84ab046475642518fd644fa126c5b30c92147c0194249811a034c01942418e662c0c15a4233811a199407a422ba12258c483f422984ae09a487642258db62a2a039c0730d51088e3f892c4844312842518efc83f31b6c0fc41c58b26071210fc4bf19b50866066816701d5085e29189c6838f155c31681c684230fdcb36420daca610ca105cfad0e7e3eaa103c1992b99080e3fa858f0de507d62a881f48403222c23e951e83ff00f40ba8269060a357c1348305260107f602184c727d102160b380cd010a06d41bb8887119a4a6a0fdc26d04d242620f6c4ef03d907e62d580f4828b05bc0a241f789e23852096c12d1bb50136026808902f2034c4ee831125560dcc8169491036200ca0f6c5ab0dbe03d2095c3450682069c5c1411389e61b5c09594cb0225076e31981ec8053130c0ef802903b507d626285a30c4a3e2498d85ca83db201462a8daa83d72e5488093f527b206aa0f4c5a309e203d20f1c9b12389077e40394dc83b716949b340298c4a2014a7d87c518aa21e429880291b55076636e932883ab130400295e483974a0c06841c980b622ca085c10b0c21071e27794cd16f5071636a891283770064a11401f84d20c143f983ba8007000c00f8eab01b2001405d8f4c81b3000c00f8eab017e41f200fc003000e13d406c801e8143059c0e94007803e001c00189b90142090c9b784632dee03140d7c0fd12a104b623186732a2a1e4c1218e530f9215ec18c89e081fb0ab46e240a1803e001c001800526de028405d8f571eb21cec365936f01763d5c231922d048601f40658f4304f213d48db96e71ea228b40b986a713b2383c6dc40cb88c6090c024867301965452050c003000e007c75b80051ce2090c231807d245a4dbc02491b7014219cc30980cb81fa07da050cea11d6a3a8c1618647025901fe0b081d2803f01fc050801f09e6001c4dc80cb1bc6012402d84611165032e05f807e803f01fc050807f000e102c00184f501961d8c05f90890d96016c02484a7010226e427a91b708c228a484088b31f8a120427881730842420c5178523003d006e00d8d32835b006c98841278036049a0cdc01b040d065600d8bb48313006c800417780364d720acc01b168d055600d947a826b006ca294123803648c208bc01b03b503d600d849c81df006c0774033803600ca065c07f000e02fc0e340c588c619cc11e80c52416545407e94ec80ff000c009807f0006001c02d8eb3018b118c5e8407f8006004c0018eb3000601fc7528ea104da1d2437180070092016c2318079046601dc6c489b9236e4ebc899848109e2108409185750512339203fc0031d6a000c0038015a6de3aca003c015000e13d403f8bf1019501fe37184f5016d00868169600800f000c7598003002a13d49638ea900fe3a9c00380211d46099436682370dc638ec73884a5018a3ae4235806f2de61f14344864d0bca25044ce89350df21074323803f0c66596473d40c59d4e020c25286e3099a102c3a287f10dee266c597893f11c225642f2842f0b1a140466e86890a92185c758846b09de1b146b38ca90c1500867538ea91d421dac75140079d4e01fc27a8ea90dc638ec7388eb70e76031475082371d6603cc1298ea30542001c34480211d7201be23596768043006c11b80470d961cec6c484a51372390c4cd960908d64ffc08b896b0042008c02e805f0d8a33e409e8c33238a01bc2c0856f0c1e3ac2079c237008e5824b7393ff004628f448f40c58262336203fc4f50dc601ea016d5a121a1005600184f5005a3aa40658014805b01fc001802d01e6004c05f805b2c124212016c07f00063ad407a813501ea000c062823704fe39ec753844303163abc46481d31d6633ec9f3802d287a50fa07ac0032c0e004a062c0f5018904d69a18eb281eb000c11b827f008e36244dc80f505d20ab409d928925da008caee40f7846e09fc023866d20123ee409a92ec81eb001427a815701c708dc002827f0cda150c17481ef2431031600186fd002501fe00184f500fe038c03f80c50006110c8e584f51d6a001407a81571d4200147388ea71cf60c146c48443137203dc00d8243000a))))) (q (q (q (ReplayFast.packedGroup 6 0x131c1408c2517760a0426393c3013e012c0b182cb1f99049605990c5217a1024756803b21221ac4835406780ce131c04481250e960b0430e88390166000c0cc8817039613b40f081771add0786677882f0fc203d20e5c199102e019c092874b0582187441c80b3039618e40f083e90869078616084011aae4cecabd92c32baa34c467982972b1d072e41c82f319fe0fa414b8f488333019c092819302b905de6ca81ca82d7010c17c415d816602f47ac4067824a02cc3a589b900060574ad7806709da0fc425080bf1d6e05ac66e8441269e44cc81c8eb3042a4ebcb0582a482bb0b04009412582ee057413a819905aa3a9409280b3211220e47a3907908020784141906303c641320f0c8170986187441c8c2519d6355c6b783a905fe078216ac005296a09d40ae817701663adc7388ea705aa09fc75081e31d450b5641c80b31d6e205c75380030986309462c8c5d08aa3a8473d813305e1066683d8177296a3aa20aec177107202cc31c827502ba06640028125894202cc0924199800a41ea0aec61d1072066440b8d6f05e620d499d882f25920f8c69d87e11ada0e4c83c8c9b1e920dc4a5a815c83330664844427582ee02cc39f90890e7e0666a5a8eb682ef02cc253817703320014092d0891372000c6f1806709da05ac66e8441210a53c481c8a412266049434d95ce82d713b40338817099e18744a9816b0bf6253c14886891fea17f421f419982ee02cc39f831a82ef0c7c16a83191806023c0098003102e130c253808f137220e47ef80bb1b6609d413f8f43058e170c0da87ed02ae074c2208243011a54b406b8f29033205da13ac0b3060209d462c8f4285ab023c0098313064105de36086c70d2a1f040bb87770ffe0b52190c73f016642aa18fc61d107202cc31c831f102e1cfc6b782f3106a4cec41792c92af60f8c1908ff500050c8630e873f1a7635b41c988171ade0f8c64d87e1011e05741b88f4882bb56d40ae431f81660c6418dc00521110c660599706862713f43f642f585820a5417a957b1aae3b941894317852a0b82185c08706150c4e16082952c763422185c74109b61b4414a830a862325bc4f9430d8e821b4414a9349086d0c2eb2191c482d713b4033873f0c3a136c40b895912a617ec4d7894f0d12471421f847d02d50c1e2c782f68603309467542ff8bae35ea17bc17325a2490c0a942f59a12583c67942e18da20b84a1041e38da20a840f1814e85e735bcb078d4885e30c1469642e193621c8a0d1c03904ea068a12ec4df036a1b44150825d25d10b6e16d82e122d90b9e56489f90fb2143a172cce9108e334210ece95043a0b9442f884d1af10b9610e8e951aae21146a942e380761ac2170c74123b90b76229824b054908862c78112818739f406182211df50b6e3a5873f22f50806100926f011a03d216bc835105e0cbc3af87ca85ab12049bc42d38c5a3b3a111c2710445054e2548152850f125c14342d1859a3d3a0e2c08703890536257814c8563114c158425590ae0952167c1372cc103b63d980ec859b02f450e41cb89da072a0efc4c303bd001e2148006859712a440942bd84ae247215dc63f199d06460238190856352fc40e400984b600220ebc083182d06b628e90a68237016c05891330116011c1998345023606b40eb92ec824f049c2ad42459d020912157c4dd0bf100b601682af056242fa15ac4eb00c2092c22a843b17990a8e6b582a31ad90ace1ea882c805b00b486342b18c3642f2157d5a10c3a4322154cd6f1ada21046a442a5a706500c1a342a3907635ba14fc12100650a6e24c829b1ae221746a6429b90ae21544278d4a84ab20f442a8d4e849b0f8c036424b8f66537a124c3e91a91091e123892d1a7d091e12383a5073234ba123cd0d0726345a0c4c0130311091658e82b50e6908c61f183df0e6908862538220843b3a549358d6b108e3522102c205198e22fc68d83951a69081e6ac8c111aee21644278d5a840b0f9c6888cc684031f9c1c241cb80ce40e42b2843e83331934031416b8a9217da060d3cf00d24e0c11887c9200502ce0599473218205ac060819380860be4001418f800a4212060c16b000651cc00280c0820351cc0804189853e3d3a089c4a9022505ae059816b296a51cc373416f808a09220b5c0b3028f51cc0ab40b38166046600190ae82274aec4b981528223149c665410188964c74952843b244d02ce08880b3218103661bb80d881ef05ac131814681b3095c0b784792cd2246a068c3051a0a018c080889c819f066c1234085810e0212059c0b3019e10a4b0280f6816704440598005031102ce21480d920fe0344046818f01661b5c27994cb00b644cc058819902324dbc08990a08233016c02281ca822703440c7811309e6016c89980b10dae532c059825509c237dc85e8fcd2b5211049d782068227130c2d48194821b149c1828d5f01d5034636b81130112131c021818f09e604345ca81190166016c9fa94cb02b2034412293a1049906260678f4e82274dbc0678429022603dc279805b249e44cc14880d9050a13e40c39091031243dc818915922523b8c02080c3150d0626848822918460b7c16e8c1d181609141fd4113831e022c279811300b60cec19b80b1031206aa0c7c0cf085203de0018f4e819f033c336823d1d3a50ac0c7827f1686150c17483d301ed) (q (ReplayFast.packedGroup 6 0x92625595032575082e0b987ef25a21a9c44f847d2d4107aea02899b2735039e2ca80cd26324a8c2e680e701d60fd41a78917118251f2088c041022107960218e91250654d2090c49705a64612007c6d1052a003ca3840fb807209ac04a40b584a60b2a005c00b210e048405a81eb0202000a05ac0fb001607ac05a820b20fe129483d9081081207942628f471c623f14a8d937703a6058c2cd80cd1386234c0eb908528e64222105c00320fd02d60f5820b02d603ec005820b20fe41e483d8f470812020c1208c5d21123f140ba80b4848351cc842420b800604820f5c00b1d4a048400580ad016e01240c4800309da112c1204121801641fa08dc7b1087901ee01b968e8017082c00581210492098c03d84c5137202f4a8d80031e9613b408d81ea84c7002cb09807a84ab02f47a5424982424284105c249041607942f442498492082c12a800b01f6079425084cf08123d24262951b26ee074c0b1890484ab082c0f28012849302f4105d0c3001603ec0f28f4f095607940c4951b03a6010c262809b02c6002483541118caa57b4a03401d8d960072005c121001642a40f2800b0bd2430c005c00b0222048403d8043017a000c17c8f4a8223002c10581e50222000a105c20b03ca1222105c00b0e92079400180610ec251cc05e8bb11e863ca47ac826d0caa1b2c97541d58d2225cc9a3400b8242428400590bc82230f94325400b801603ec86390c1212208f42c787f519625bcc7e6864d0221002e07d858f09560794204807b0086082c0ea8f6304da010432a86e728e654d47d0821b09b6002a105c0fb0b1e079410581d58b1e137482a81d520d5082e7cb8f631ede13540ea411182ea04420eac655008212ac20481d483cf220c1eb887880f704840f380bf00f5079e09081e7016e3bea0f3c1e5031104860f380030241079e080812100060484a0c80128347018428d851911c600ca090c1212185066e2408a80824304840d1819b28a2397c72d84612a0a192a0cdc121033604062608a81229a495495281012981066e09081a301f611848db89110c9a047c0cd84dd02321224205858f095e09520cdc2491f39047e2308911257a4954973804f0112016c8f5934d03ce489ca5c819b023e350a090c12128320b42080c1e702010486168846100922c84105805b1642098c2308049034603ec4c6812124ee07862408240824346dc2a090c528a21184024864d217a163c257812103c201e478681e701022aac9c0426384c60b42081d26702062ad2131c461009210842408b2104831d8c0e4412182423c340b98fcc8243048490f89a511463c3414c954683ab021c366921d121d06ae35e8dc90d8d002e90f93810016267a0d1c1ab0982068c0d580fb174e09040ea8f4f02321374257858f08164154835826d0d9a06d414992e883ab2e9c0ea4255a81e41aa124c4af0b1e24443268f9708161354a078f6e848338cc85e40d182e2034210ec4870481082e3b18d0683c309cc12d8ed48357012423182d112021d8c02d81c900ee01e424081372a0e4e542108d270d6e15d438790c710462202090c26d04e63b0208bc0610ac6048408b948e81f703ec0f281ab2149072e0218457275506ae13190be8347541ca3994c11501046e279935126664fd4a8d811b0355049625881a2813f019c9b7829b0166027c16d8125102e082c41c802c824b02cc03891dc813f019c9a291b700e207840598839013e4b240e5881700e21b8c5df91cf1e1a049463c9091228600e43584125816620e403384bf024a42441738e2a813f01c404f81e18c36473a04fc1cb00e2019c05986e3013e31e48e78f0d2122450c01c87f3176e1ac20e5c0710166431204fc7070cea12fc41c8c25013e092462082a2813f1c1c33a84bf1072309404f81cb1882095204fc4bf1072309438381cb1aea19d44278c411ae501c6033883904ea02cc41c81e12592027c033828f009e49543818071122215dc200821c851f027c147806683c3019c9b781e1013e187403388390166100413a8248854b0a14383428f8312098ea0c800283c715cc2be941283c3027c03380b326de0b6a04fc61d00ce20e405981e303c20a3c1318d6f102e027a131c0670166098a147c9e70c71098e39f809e83c7187405981e304c6205c147820a853746dc033428f80ce20e413ad1b70c71098e03380b3013f4d1404f41e3907202cc39f94b503c5095641e88431ae1082e41c8d6f2c1e4b24105424990720aa4105c2d70535078e79180bb000a082a0f0ccef25922d3a0e5c25519c6353204fceb7017600147ac406780ce027c85f41998c9a044a04fc177013e019c41c80b321ae420c39f8199212a10041f481cb0b5205f49b990591c623f441478d18839742548378b4b052a34c4aa58cf28333027c0339083107200b431c9095080209220bbc067217e027c0338eb1017e420a04fd4b500ce3ac485f80bb000a3d4a033c067107202cc8628817013e41fc3a0822b05ea41aa04fc067214252d441c809f016643148608817000a3ab42569091016643147a7817704fe4154835814f111a5b9c45095c1196505de7a78ead2122130c05990c5184a41ac13182a1197e3dacb739343062a3f346649054824b3094673409f881202cc86290bd0952163c04f907f061641aa04fd0bd0b1e20e431c802d0166431426d8817024a) (ReplayFast.packedGroup 6 0x4f8c0c78013039602bc7a9411b831e004c057802b296a089a009c18f08d6066c160800300c2046c00981b389da40e4a78869b0ab2063c23589b92266573a0cdc19b015e39c20cdc0051d49064e27a802b0166000c0b58eb6831f064c05f818f0335064e0cd81931d65066e0578f5482ef095405781b6829313d401580b3211104c611e802b0cda09fc99b9195037e00ac336891f03de011c27a80b308d64cba097c0b9210902be05780a3005613d492d8189064602ba05dc8050c6604bc22a8c551372090c3e2806f1106079c34d93af195502be05d80ae825f00ac4dc80bd89860892013c7c5005652d4030845702362014319888303ce009c0f240af822e04c40bb8149039e02bc097840904c2128405184f5017a1224831858f04ba41e20a4c4f5005602cc057826113f6010c05184f5017a10d40cd93df20c605240e941778262028c0094131822e000c01584f501660404a5a8ea11d523adc7588409094211540988eaf1d66090c8a781771cf63ae4b2a864d257624cc7738ea2826300aca5a84f501663adc00189b902023acc121914f02ee39ec75c81db0c9a3a9c08e8ea2825f13d401580b313f500ae27a802b026238ec2f4813109ea38ec0d9802b025d018e182803b01be039420c800d00c506ce0d981b9008600ac00196f921b506e60158eb4836700ac8434131820242a4015c02b09ea040405b802b03aa000c03084f51c7604c47aa81b32c123d0a0d9c00300c206e47aa93cf1eb21cec3658243229e3ca49f18f530882102425282790caa4bac3fc89d91ea2074c0b181b283ab00ac08084f503aa09ae00280b683ab04040988f4a836f040483d80051e9504c605d802a825b497c351888081e31314096402b80560c6c0ea402b822e04c416a80f103aa00ac0db826b0202000ca3981cb1e963d447a18f590812195413686cb003a34e4975852303a6052c794426b805604c407881d5044f000c0e58f46836f03c40989612805706dc09881d5039e000ca39822713f6134c04180bd0812129482690810caa00ac2c782da844f07540019473026227ec0788131036e073c2698083044e098605e904c844f1024252865500560b6c2cd8320839f028c080825520f504b62d4812c836f045c09880af814602ba098c0f106320752078c4f501e238ec0c481d500060f940ea800328e63adc36584f501e238ec738808300c2045c7588243081212947508655251a39ec0988eaf12fa0ac2098c0f1022e13d471d826b03aa3ac47388083026106ce12193ff261e04dc9a9942c8263000c030824328e63adc39d928d1cf63a8432a86cb1b06361c00382c108121294753813105a60c1416d899b133e16644b588d9126e165c0e79407036e06cc130899311ca1a3c113871f069217ac40b83151d7218cc69141d5822e0c0418981d509ea1d820cdce3103350c86a8d81d283ab13d471d8321212e434c26789b7098a4c940b18409094a064422081d51fa6026419241d583aa432a190d09709ea38ec869832706520c847e94329a0b607448654327899e102425284c52a3638c49bb8163064e3fdc7df96111fcd0c9e267905b064e3e1c81d912f06e2166c3c54327899e1024252832583a65844838432398b2000a190cc5d0005074613b852702ea0742189c30109ea38ec189431f918e42720c8d32504fa064212ac10104a90c6e1f280028633010cb7c80028603040485341a38eba1da4342942a833702f47e2412d82fa178208bd3e3000503c60808ea881db13ac5b1869d00c2112c08d922f28e6012404484c11222504c33d80ed034603c47838116820304b4080414781724202096c12d011e13d4002819b028e000a15ac55914a60ad2096c301063208dc096431986024eec002831389ea055a180d1b709ea37dc0cd80b300920c0426084611e0e4af448884470a7e14cc189831788c201241218bc927fe1984b7b805f00ba04f49d7877727165b8c704882b07020bb464283f7101d0c4e07c847100050c0623084f51bee066c0598eb304865bdc0d741018202000a08ec11d029d047e002811e823b2ddc08e419b8336000a179c29705e5066e2258049263a0c0497894c103350c06030844b25f90406a0c810100250bfe2d680f4801f095c00742f58b1e0c2a179c239052a3d12095c2570da204aa178c14f16ee195408e42e7919618d216dc6cb281a5212169c2772d550ac649992ba846b520c2e640e1898e022427881f9033e3a349d491668133012c04481792802026424280e0844b20146d186330e1656cc62a85db0c820892095c0870b36527a06bc0d7025501ee13d807a834f1b4416940d782fa16a406b84c509d215543128ba319862dec9ea86588257131404484e90aaa168c095823505b60ac407a8a7707c6310c0d383430aa50b6e312953682371ecc08d42d789e24b9216ac4f50e8a002a169c2a1238908ce25f8675046508061c287e5040108ce9b38232856f1124a0989110982022497d81ed25ed08e67ab80b31eb10536132814c83fb08e46288c2b201107463fa84a90caa501c0fe893b08fa07420fec4a92946501a077c4f100b6022c26393c527e644049bb81fd056e4dec239820f01dd0b462d692f28553501444c954885471fd40f540d1806e034214dc5bb280d0a662378af6851f48549684275902e0c5a135c4d3099e39d2131c3e91aa9))) (q (ReplayFast.packedGroup 6 0xc4030803f09560b040568033080a587c00b80fd09de168c3128b7b1d66010c2628135013a07b436486dd06ca094c5458f890fd658e42068141037d03f6030961f0956028c759951b03520d940808305073632440998441071900ce03082c1015a1024121846b034648b49ff930f027a04dcb718051275e03f404480430066015c1c5410182620404008822680a31a6402840618cc6004a018c12d006207041ce8ba10a9213ac030824b08a251cc160920f015a5a5428584870c2e4f8c2ac950128ce15a400c807d047e294cb7182310e6a20cc0b082ae838304b41208031038226fc1208031025a07041cc94732c3e028c77b905b04f228d426441c1895a13ac030824b28e62e842288309058202b4907850b2d2a121c25b81c127c61564a8094670ad2006403e823f14a65b8c74082310e6a0bac419825302c22b0404a889d126e433428e92bb1fa90706228920f096e121cb4a850b058202b42758061049651cc2028ba1011e587c9f185592a02519c2b4801900fa08fc52996e304621cd44198161137a060c602412d806251cc490403187ce0904a39831928e610140188455087601841de8043245100c6a39834d28e6587c0e0842905f6004c018855909d61154a92843b08e24f8c030824b28e6010c15a946700ee15bc0968365005a203c1938d688383115421d8471038251ccb0f80170062018475980432a360a7a1f2c747041509061f28c59017209021f2c3e507cf51cca7e8eb287cb3164a3982258a5a0892111c37707c6246c111410fab96043c07a41358112131409a43e3852659a21efc74700150f7641c800a87b72f749cd43278fe21fd4193416789ba0532008c3770b36099426e80cd02ce270ca8688d100223282157d1af1ffa0abc81e426d89b2053210ec26d036a2ba45bb93ec80d7139434b8bd715ae01ac10e43d59cb23aa21e7c35d0b5e11a486e43cd810a0d921e5c31516ba429a1c6c3430cc60e321e3c0b921110e9e336870326c20e9a1e2c401175624c21aac27304b60d521e1c4bb28010f062348cb6868b1fcc1a24139878208dc272846917a2482cb65805f00ba04e42438e08878311a41218dc101fa4e221dfc08f07790c3e7e59069023a423a17fc50d05fd065e0e9925b0146419c846909f061e41440da80d9191a42b4a978b6a822b4dbc0f3404d83720d446fb84df01060d0c08a873d07820c542048197022e0efc1b292b90752266c2c6924900990f061a181b909be4fdc1dfc1d3029a0d921dec0a303110bfe27182fe870f4ee411b804708d24c9c1c3920a845353f42348228834f1d040d343b388d2482a1d7c655280e09dcb1b424fac9e093a1d6c4af25721fd445640e782d2039a086c175021903bea5a80ee853712ac14d401f87d2007a1cace9101d9027e2f3809e832b0e540ca43aba42202ca086c03f02190ea6257961a803f05d400f43a5895e075a1d0c47702ea09944cd899f249222d4322429b8812137c04186cb074100e620480390d9609e432a829a874700e413c85c52d210aae15082aa8743251ca03428f8b9e11bc2e4425f84be0a3c9af439d817241ea1cdc37106490e6605c8fc480c705c425687ed1a0a4dc4031407b896601ea1cbc0b920990e5625c80b28727139405943918c9a04721c7c0ff1c85007639e801c8453142c0218243264e08a403e438d86ca045c3b581b88717198c08b81b92a3638c41b281d3010a0c021c4c45b04862f2403e83878a1608a602f85810c01009e013860c8007000c114422b800608aa1c0c00320810dfe0018c8885f7000c17d437b800657021bac00323b90d96001909086c7000c788436180063c3a1aec00321890d6e0018df486b3000c6fc435780063a621aac0031da90d4e0018e6886a3000c6fd434f8006188a1a6c00323b50d2e00191188693000c8dd4347800645121a2c00323c10d0e00190c28683000c805433b800645ba19cc00308890cde0019158866b000c8b8432d800645a2195c00323a10ca600191ce864f000c8ea4325800642fa191c003234d0c8600191968637000c8d143198006469218ac00321410c4e0019006860f000c806430180063f32179c0031fd50b8600191d885b7000c8e942d5800645aa169c00320850ac600190c684c3000c85e42558006411211cc003208d089e001902a844b000c8b641ef8006475a0f3c00321810796001912883ab000c89e41cf800644da0e5c003228106fe00191428373000c83541b78006451a0d9c0032379066e001910c8327000c8dc418f80063c120bbc00322c505760018e508293000c8df41318006445208dc00321ed045e00190548203000c87640bf8006446a05dc0031dc502be0018d9c80e3000c7d0402b80063d3a013c7510c15004e0018eac800f41fc001c007017e000c0c984f5000e000c0ae802a800f000c057802b0dc613d40a480050471000e0c7846b0026016c0578007000616840d940138026023c27a818902ee01c40c78243004e004c05780030262453c7a28f431ea23ca412f8619060d01c627a80270bce00ac038818f005602bc00180bb1eb5009e05781171ea5004e0cd811b004e063c0098003039600ac26880af02023d2c7a88f45081212842c78789036d009e0cd811b0e86000c27a802b0026063c01381cb09a202bc3718f5b05e63d1440b82e1036f496c7a1419b8006) (q (ReplayFast.packedGroup 6 0x32e065864d21ba0de4b688bad219e435c30b81730441032e86e808d88ce090c9ff8f5d175901ce0ef9366804302e4008835d0042001a031c739238900860f3807306ca036c0108315014611ac0fe811700c604a49ff40738196023401083150022028c03940cb83a60d940108315095a00dc07b81b880e70d9404783430fda158422082b102ae1f1412193ff0d8a1b1c98781290c7e018c08b8c59008e01ca010c01106ba2484010808f0146062422f808f01460b1c9ff922d04be032c08b40f3863e425206ac25305ed034e499896d046a107a063c64d0fee07c2062d421242a03ea04dc35d25720d0a000c35d03a600040dc406189b61e22000c295096251c40008a86802f1b34a02944480230024008883f002e0044004883f0136004c0048351002237dc15b811900b213642058089098207b4059834308c2018498181f303a60c0408b89ab0371026e0088009107e0084004407f8966102c26c82a880c31184024808d024610840f681d88023004402ec929001100868db82608023004400bc00901660d4404780a3031237dc00b8920802300240088541257a004a008c011016600242389473002613041ca92028023004400980210012130423080490166027404d825302c60d940038325068609841ef82028043002495e853f0a66118448884c10112012405982bf2776111c9bb831d06ca0c5c07c927102061da4321822f024e0cbc156967d0f9600b431c858900420354030402182a251841234017818a090c0d74011a36e002603f8009002202e4056401180120044010812e8023005c0108009011e0044022813b1242139423383b7241e5a54a8096ed14524c34243823f00ba532c9b196e3051a061c0bd82ea8043031c01096d101e6008423296cd0012028c05c84c92a02422c843907b20f2420c892958c804303cc1df80098042002427780d3016612e428440d38012034c07f94f9044a0d0c0088cb1000e045c32a80412a5a086c10e81b881ff002406983bd2da23aca07ec14d0371034e00880fd014e002406983430022029c71293e306ca074c130811904da06e2069c00901fa03cc00885ad02f24aac069815f09de4f8c9bb8487070a1f8c3b6952881fb3acc079d6e70021031e96b80b2814b102425492de801301fc05280c7292e2d740b190db0146004404c80a7210a434c0e984ab001241c2063c0a5002e031c2048eb51d4a3ac475784ab09ba163c07e837101e503f60088ea51d6a3a9c07f808d1d623abc2c784dd095604ec022840905163a8c07e86cd1d660a4c31b92e928e6533c92981b10a6a049a079c0f31d4503f675380ff1d6a191c40784011d720fa466a40c7814a0b04056801102723aca052c017018e0292079c6cd04b60a4c97c92e9114e2cda06ac327068a0caa063c0a3002202641b281b9064a0d0c0e9816704c1029600880a301aa062200bc0170022028c718821303110046008807fa94a02ca02fc6530c9e017a03dc6cd04b60f6c6cc405f851e17341a785930b224f22028c27307c900c60e8836480430f2c7544011802242a40188011062a00840478315002e119c3ba95010a16428c7e490ad214a185ca34858f07aa1752010c0c709ca0ec477c8efd10a61ca420584d908ce1dd4a808eff1e06163c463896d280a3b4a008c011004201441cc80a30fda110490784870a16139402f8fd280a300840088051137e1dd402880a308ce005c05c84c9210605cc293858f193e06f4826823d0766142c2c0861703321b1a028c0a30fda1104028920f090e142c272805f21b501462858617241e12dc24384e50eea017c86990cb20e2163c13382f6804300445c780110062014405b8db701461fb422082c1015a023c256803b0812020c08c835104c213640b9852703ce327c08b81b906fe1b34aa48a3511321934a028ae50042165419282ad03a6068416080ad038e13bc12185ad03160b440ad87e3021606ea028c011016e004449080111b6e090c00880a30fda1104018811909b20164028807f2caa18cc3e2806f06ca0dec326868904f601ec46d88990a4624fc1064051858202b42d1862504865bdc9ff922d027a04dcb7182ed00a20acc9d7407f81461fb422082c1015a12b419282432dee028c9ff922d261e04f409b96e305d20bb40288253050e439c9d789d707a201fa008c0110062031c75a8eb30956119c052801708123a947578eab09b25b44a808eb11d72163c3a387ef03d63a8a010c23d008e1b0436386990f920082052c0c709ca119c907850b090e3acc02fc2c1015a090c9ff8033827a04dc2c08b6f1c11005e27283b08023005c0088343060212ac0188033000e045c1308527022206e2019c2610232136402f84ef04c2149c6fb800706a200fc05181b90526079c11e80a5104a00ca052c26106ca001c1588747074204a49d2405f800e0c942c783df095610240dc81eb07ba1fbc1584033ade658343388121048900461a18301044a0ef41b284ab098a010c051951b013a0284129800703a606e40088223064a0ac41e2960c802f005c01980130686010c0f382c1015a090c23586cf27fe068ca68805f00ba0ab417683d724be203ca308365064e01842778e81092e042a030c639005a34040528c9c8067004c13e80f303cd005e2048031002e0d841a083490cc6546c02c834706960f3412a40178602) (ReplayFast.packedGroup 6 0x17c75483891d65017e0018009192a3ae430d88170b1e1b4415084df095232649a4893312f626a42fb87271d6610acb7393471cf501768ff80028073002475140038012000c00940218d96018a006cb5f1ac9000e2da800d0042000c22383148007017c01c809d0d9612bc02e802103a603340b485950006137c0418409007e149c0eb88e1053622ec499811701d64aec13e82fd0c9a304c0f340318c5a00c202ec00d060100e6006830100420e6c1c081d32632234c010800d0006017c2da94b5088e0d0c18a8409074900860108315001a0c041b2805f0372079c22f8ba712220e4408b402186ca003418081750006017c26f8083095200fc2938021064a163c01c83430502034c64c81b88073163c25484090d9602aa010c00d06020d941ad8359037202743fa85e70a4e05d402f8265004201742209346801b0d94006800300be137c1a187f5007203f40e9404d88125034049403982f20d0c0dc932525ce045c9908314801b012c9e180038072001c00683650686496c08b949502c6317402f81b9022a000c06440398dc6001c006804d00bd003602f84df01060d9401c86e3001a0bcc04e82d50136046c0f286d1029e047447c864d014a087c19b409ba4b600e2006c039001a496c08b400d80720d9402f86e30602027419280b5001a235c924809a801b00f4182817504d2035418a84a90a4e043414e81e701d6086c158800d181a5bca06ace9f03cd02d602f88b9111a026e0a781b880730d9401c80b5013607ec4cf89a1008622d446c8e9306861fd41808175060a07441dd831509820b640ff40b58072070c179836506760744732833680730d94003809b133e22d449b804301460c0408b81750c962e9c11e846b274a0c5491081290071026e008809a81574efc348405f80220d7202bc0430e1900c63e282108043032c26f82a10042229c02b80310601015ea18818d0156015c5144031819600c418a89110c9a079c5d38117023a0d9202ec6cb095e24ec49c8b2f2482359402f86f880630a8404e80cb03ce0174018811680bb00fc2938191274a001c094873d07420d92010c2a1013a1b2c26f813f095e032c4ce88f1126a57ac05a80d506b60d6408b8301062a10249a392bb27f60714329864f0b2201743ad894512320ce40c88059000e1cf477792b9286e0df41e4802081ab16b402589dd02f20dcc12740b58d9612bc488864d016a1be43fa8364816b09941b2409d868606e400880b506ba032c92d84c7296a4f8c0219377022e02741b2816304a6001c064c6d10542393444688a911ea3a4c47988d9116a06d426f8083062a046420484a900820164a6c8145121e221c0c681d30b1a0324a17816106020dcc182810d05b20ed205ac0cb0022496c05a821f06ca045c180864d023a0d72065c009002502e60048eb2812709dcb3c402189be0b9c0554009804204ec00493ff0126079a010c09300422e3a049c379012600440108fd70126002400896e721b9024e049800900423f3cb7390ca81271dd4004802101263f44b7390d28127002464a80110042024cb7383871fb23f040928fc68127024c0108fd318ba42d2049c58f0962137c004802108163f4c1db905b055641c2004c0b9077e024c20b8009211241e483180cb0972119c049803b08120de4a7590830d62051a065c0b9137e04bc1df80cb2da2420a065c0cb01aa32c41cb40d581260efc06a83792daa051c1d1908a81ab024c20b8009078d032e05c80211f89024e0108093077d02d602484610276150403e930d164e0374083409381723f14029907a81235b54845405d8b22164c4a440218022008201cc5272576507c06f402180420174074809300ba008401c80b90196422201cc09300ba008406580910126035401096d5017202d426f805d089a028c264839d0072422a06ac05d004226fc065c44f174215a49ff40b580423bdc02e40938122017486e90db025e024c85380b527c6434a05ac02100ba02d477b90ca816b028c3f6802100ba11342e2950121bd024e01080e900b9024601091ff00b901fe00890b880bb008405c805d0022422403f9087210a5b54845856120f100e639c86cb095a149c01c87ef041641341248253047a5b045e8407f817223fc03f839d09b200842338083097253ac84180910c2e18c484081730b1e02d417b4091814600845d681bc80ff00448448021236e20fc840908300fe421c61e904d04be418a03fc58f02e600dc03f906280bb008402e84672a0203dc30b862b0c62024486890df21b20e24080858f01aa42b2048c02108ce540407b86310c56032c02e80db011e020c07c87390206094c0488093020203fc86d86c90e261c5425c8c250e120aec0c58c6e820718c431584672a02042c08140f98042119c07b86310c56032c07c81030042119ca80805d0217090c9ff813d0b020f04300833d042a5b7a081d0b521a6432c20584b125a22264773907081f30084233950101ee18c431580cb00ba036c04782530122024c07c810121a6436c40b84b9184a062c63a410184864ffc17482ef026e04f42c083d30bba0f0207fd0b521a6432c86d8ae52a1e4f6c4b6825081f3137c010805d0106028c365827901fe42d420580f881ff0e241c3905720a2416407dc5c50fd903e686990cb0b1e4efc46340f78a160082065c02100ba032c855838921b9)))) (q (q (ReplayFast.packedGroup 6 0x1fc00185a30c4a0174262808900520044371819309c654bc2d780f5003e157c0259396803f007c07a407f8006017400880a3015a035a034c00300ba00440518ddf009a035c0bb404da9c6000a025c1551b8d0026001804b0012004401e8f1f29c60d8a025c03d0022012c19a94f922f1012e001804b1dee012c001803d0022028c05680d705c1012e001801100965b840d98011007a0b84712830700b2102c33180bf06ca546c11c8085036d012e01e801123c60044a7c8374800701a40018261007a000ca7c90c8807b0134025803d000601fc19696e7065101fe01e8e3100b9012e02e803d1c62017401e80a700a6012c02685e70052004400180a322ea456c9028c5d01321b2c255825322ca40cc83c9489133645cc7218090809b00f40018009009a50548db8eae809b013403f82cd009b013401e80031c620982026c03d09ba00a40018083013a02bc05a84ab017232c4b6a80ab03a6424c82b86cb0b364b2c02640b5807a02d400190a2815f000c05790a3017338c401e40af815e02ac01e80b582fe525a057c0290956102425d803d09ba020c365873d015e05fca1a86310a7a094ca2440af8006432a04ec3c3007b02741bc803c813b02bc04e85e7005200443718003015642048688297102e1004407909325960fa46ae957b19ed02be01e80032daa432a04ec03d00ba00440018229219500f600182610052024c02e84c5007a00441ae86cb06ca4f7401484ab081213742f3839b03a60284995409b8956296c07885230fd60eba049d1b706290176004807f002500f60018fcf06f20c02014c093013a017401e8029000652c4a5a94f904a6420483690c901564b8447890cb13525b5404d40ab80060044867409d80064334049c03d08ce4adc01e405d80fe00f606580290686000c130937d06ca05f40bf8163296a0c040e9803d060a001c15e81b88053024c02e83430052496c1de4029a4b600240018eaf015e00440b6827f017a373475991cd0986412401480668127017403f925b0125026e0d390d08127024c03f94fd216d024e03f950b012638c4a8d949702c60044a7c809b22fa44ac81a8fef0e6e45da04dd0d521c23f5435581d28127000c866407f86f201a600180091d5d017608b800320ae18c45d6905a803f259c30585ab0fbe03d200ac7ef0fea4272001c011002a000ca5894f900ba007c86b90e1050652d482f909b20ea4224149806921562b7486e4069897612a404d401f80ba000c00a94fd003e42dc03f806921b501fe02e8003003e01fc57890da80ff0174001801f00a63f54049905d21320474839401f802a010c001846729f252c40088089050652d403f801f0a1644d437a8add0c6e078c20087030aea4c3403e80cf065e20d410390de80ff027400a800309be0174a7c94fd082e12a403f409d80060054a58828309be024ca7c94fd010642cc829908f20d20c3c368814f00a623e4052801e812701740018467002a53e4a7e94b10c9a2444037801f0952027404990b721660a0c2c79053211e0974834409d802a000c233864d1222007c254805d29f252c400884bb21ae438414194b520be426c83a90890526026e86e96d521ca0a7406c81051fad024e26c80150006119c3268911003e12a402e94f929fa01fe034806f00060054a5890db21a60a0ca5a858f20b642143c4907080d3136400f84a900060054a7e806f00ba525c0b194f9002208a4b6a8401012601fc92d8069210d024e84e9079212a163c186906480ff01fc841904d0b1e0974831407f81460a5c15c807f21b24184012907680ff1d041f48cf280d343548718741102e186caad831110c5007e02e8003002a52c412994fd002212ec05190a921560a0ca5a9051211a0e7c833907b032e053ca0088f5214e3f2474996d5003e42b202ec00308ce0054a7e805d0c9a2444034806f8812102c84f4069802a000c233805d0c9a2444a7c8011010601a426f806f214a19548699059045232c49d2908320de3f4484a8129052e1cf401f8527074101be23394f92a0252c412986cb095e25f44cd8d6512da163ca4b816321be08a484583a901e501a600a8003095e53e4a7e801100fe435c26c858f21ba08a4b6a908921ca41d43a387ef03d5017600a800308ce53e4a7e80112a020054001949702c652c4129806900ba102c85990bb0e72199a034d49702c652c412990d721ca199c86e87470452422202ec4af00060054a5882530106137c365805d0b1e25f49c3899b2916422c11490de80bb1b8c00a80030b6a028c86990d904521fbc8418401052e425440783e9057233da00ac0690006005400880091d6a3adc7548eb3226a2bc43268ea100ba3ae4a45899b249253fc75140698006002403480b92da23ac2034c58f09ba12a42048003002a004400480831d6a3adc75986cb0d86244c4cd89a900d23a9414b865d242e008475086891d7208f40374069992a023475c864d1ac5018e199833f00d20b7202ed6d5000500560088009002a0174758405f80123ac202ec00308ce5adc00140398e82576200ac05d0072002400a8ea8807300e402f80091d49017e25484090012163c0018ea30616325475c405d80123ada01cc0390012004475b4039800644b402e80091e3a017401c80030e22002404680e32dce19347628e89023a425202ec05d00721c4400180091d56) (q (ReplayFast.packedGroup 6 0xf401584ed0232102c1c9858f000e016cb0481e6808717bc16a4025801e186c01284e70171009600788390b6a00b2007c4f109c600aa004c0870022000418a80250166002471881d303ce0d7412b82610952003c0a284db02322c4c1924001a4b60094059808700120c0418a835d03a6045c0dc803f1b020c1447988b50432148c000402581120092003c35d000e045c0dc806106490096a5a80b32a36021c008831508120d7499a828300ae010c00382f90952045c0dc8325131a0092044c0e10021021e0088e9f023d01b61f0806c80e313c40fc400986ca0024008406fa89e20dc025c3e122cd004600880cb0022012c1c992ce809702cc0384011a96a004201ec0050055004608e80310046004401594fd0506026405e80a3010e1b44a1084d711f202740258b59014a138c05c402380565b8404e40158046031c48f400d8056003401e81210056029c08e827d08ba244432684af2a02030c04c80f7017a00540a0403d8056003422e89110c9a504c291949702c6047412984bb0d960224037803d20f212bc3fa86f9134249042e6828f0b2a163c30b80ef05fe02ea037c00d00de46dc014406f801a00ac22e94130a46525c0b180c3075a163ca7c80b8801b00ac091806f005653e4a4b8163023a094c08a800d01bd048eb6a809c80df030c015949700520ec426594f902fa058ca7e80dd03a602f403780b909565842090d35b00510476a58802a823712a420482f4822b02e446380de80a3014429380f680a300c407b805101bd04362438481250901ee086807b067504361398259068d0176015805d1c7614e418a40f5811607a204bc5ad033e13c4045809701ea3a349e6916682171b8c1ef400380065b0a083c0031ec904160018e708207000c7c9410180063dfa07fc0031ead03f60018f3881f3000c79a40f780063ca2079c0031e5903c60018f9a81df000c79e40eb80063db2072c0031ebd038e0018f2a81bf000c7ad40dd80063d2a06dc0031f4503660018f2e81af000c79940d580063cda069c0031f01033e0018fb2819b000c7ba40cb80063d62064c0031f4901c600180708187000c7a440bf80063dc205ec0031e8902ee0018f7c8173000c7a940b780063e9a05ac0031f1d02be0018f8a8157000c7cc40a380063d32050c0031f5d02760018f548137000c7b3409980063d0a049c0031f6102460018f72810b000c7d44083800636ba02ec05d0056020c0004075807612b42708094800306e40158005000e0d7400082b10056017418a8e3b052a019c015805d062a01d401d84ad00b655c40e98a8706c9000603a805d0056001405b8001010a16a4a26408580ea000402e808529f6017403a831506ba074c1928409095a0a5426d812b06c90216135802a80ff136c3a08274808300ac0028006800300ac002800700820174000836480eb0104009405999325272000c35d00ae030c02c8001064a136c00781d28003095c02b80c327c600040c7814506ad016602b802b000a016c03a832509e2067c0fb85ad05a20f64af887e304024dec1078c7d0c2a01640b78565031606ec6c54075862a004c20482e2808301fc08b802b000a001c042835d0122010c0dc81b5284223cc45a88d9012638c49ef8301008200ac71d84c726ee058c99a825306ca010c02d8305039a086c03a91eb02520394066846b05a5024e01580911c764cd412981b9284223cc46c88b511f21b4404383650812021402b80ef02d612a44c68789014a0e040f7814b08d60c4c8f5821b0219024602e8314810b00ac02e8083816638ec18a407f80ba00ac9d1805b2c120c6203dc26703c901a605d835506c1017e0b9830080bb00ac5c38049000a4af423081e1084101662428481277a0a9a015c0030055015e01482da809b0f648b3404b80063d549b78f4a807b00a4181803180063d1a014c011003f007c840402188ce0edc76f8237008e09fc011823b0ced007e002801c8023098400e8011219652848664011800609848658f5108d2007c39e86cb0dc611eca0880110522126c7578dff1c02428c82b966f0a5e19547e7899b13b25b544b58cbb21a2530c01090c8803f0224021801d00b6139c0ac8e01039100760018f5080233804a0e400989ce4b3a001c0030022002416694e3002200f402f40118062024c00f94f9003a007c00880a3023237dc06b401d8012012c14b80290d96137c00f86251c4a1314041836504e20c0402681170cba18f400e83050136266c4d0852303a602844528e931f1253643f581430771013600f8e2500960d94180803f0052002413881e708d612ac39e84c503724ddc905951b02c604a40e980cd07c60ddc4588e3500f5012e00f8011079d00c6a7c801f807a004486b803d212a007c9ad803d214a00240148271003e00f4a8d81d321a612ac20482970d96137c37180831c623bdc8598fd12daa028486c838f1cc61fc44cd9447114a050ca6c401f807a0c92004c01f007a420c018801f000600f4b7081cb003e00f402e80031c665b8418d8009005238c4331831302620bc484a403180060de400f803d03dd007e0268007003e016420580030716017200fc00300ba01a403f801f2dc202b40ae804b029200c423582cf00ad012e034807f00ba000c00f96e11c660c84014804b03aa000c02e84c5001200a499089b70335012e3f88364803f) (ReplayFast.packedGroup 6 0x10c139826700da011a02dc06900b636a4061806080b7016c12d806b015a01a4030c0470585016e03482c31b1a363c023c02b00760204233804700f200ca011c05b070a081200fc02300c2007a058c03b008a00cc03ac07500f301e41b68076803b0074051408786d6021a013c00f004d013602680b08097003c02540c39b4e02b205cc0b900810306037837a817f514402040bd8056543a03ec07d008101de01d807680f300ec03c40b7816e010205dc06f060102a6037800080c70d9c028406182e6018a00dc0a91896013c25e801b004202cc31281f500c102e62708012811b0224191406f811a079a00ec02b003a141a00ad427100a3682008c0150021000e0378002809b01340014097812e000a025c04b000502de00a810a816b5584001406180c2000a01ac035000501c607a8002801b0034038800280d3005403440b1801a043a057c0150549002e00a800a8157005411540a9801a48aa053c0151cc9029608480028037006c00140a3a22e000a050c22d000502769198002813706540014099802a422a049d13300050246a058002811b3b34001408b802a594400140899c76000a042c4f70005020623d800280ff00545fc407d8152000a03ad24f000501b600a8e2c80d700546c94065802a3912031c0151f89016e00a83fa80a700542004051802a100a01fc015051500f600a82848077016c00140338162000a018cf41000500ae2738002804311740104029800601941048f40804b0034001824d00da459a011c0151d490086001804900b612d437a82c5295d00762be8206802f5284001400580060014001862b09e22ceca7c8003002e20fcb6881ad080a00744c181650df60a24610401d803a53e40c1401da986000a00bc0030c56010c02d8b9908f65bac023846716fe52da00ac0050005004616b8002801b022c001c0170022000c3f980c28007005c00681050b6a000c015801501725b4404e4015804a003408280210076005404e96e70022005c258913f12ee228c6588095003a008a012c02100560274b5c8033002a0274b738011002e00c406580b9023602f2010c02b002a0274b73800d00420412011d305020100460068105013a0054b7380251b9d0036015809d08ca004425d8023004a024c006920f019d0096091802a8047008c00880fe8047005401580a7013a00340118b5d01a5008e01580170fde00540538839080200442da880f0e8e098c061402180a61cb200ec27304f2039200bc0230039005604e80152da200aa00ac03d005202d400b8021002a026c05784d50816163c06c84b1006e05cc0198025020500cea52802a805300540158467075603fc01481050042005c25480b901ee00ac233950100a205cc01584670b1e0204254850b0c2e054c08982f712da1934372808d15ca02aa014c0170042005401480b716ba00aa014c029005612ecb6580d68053028c2c7802b09760044254840909aa119ca4b8b5d0122058c0a9896d010a501405f401780520274015844d002a10ec27282c9002e1a5c03180c1065e04349074029802a00ac03581dd29fa00aa010c023002a005c01580db08ca142c06d802b16ba041423284e50992483c12193ff090e00ca00ac023005202e401e8075004203742c7807f020a005401584b902e6020401f852708ce543c04884cb01760b2a00ac07f020a05cc015858f0fda110464a8089008e08dc76f807d0252005412982f70c36037a044c1730a4e026464f80fe80ff00ac2c780110976525c114950b02c6041c23380910225008603a80b9007a036406a8021020a004400680f8804300ac64a80fd01aa01fc01080e3024a03ca03fc0fb01f101d605c803d00ea03dc06e802b08ce163c0448105097653f4a4b809102c6054c4b6807f001a029203fc4a90812163c05080f109aa01fa044c52702e603fc04480ca80eb02e401e807501ed0166258805880eb0044082872d0056119c008810502e612c425c858f0a4e02442e38977114601d4018403d817200f401580c701d2028a01ec03d018f24a4015409b805613949678104807b00f406440918c2e001c282403d805603840828011007a2bc406380ca807b00f4065407fa80a033201ec011001a026c03f8101007a024203fc011005600342148389010900f6015807f007a0212070c0e109aa102c011801d01ee03fc2c784b1006e05cc15480bc81c300ac25a84590092108c01186790cd600a482d84b10c9a148c07b80d10185032637a802a802f005c01540c7801a021203dc26700f502ee25885b504a6000ca5e40a599320242041c4af010502262c784db0d9612cc040840900760294b19847f114624cc04a86ef083d021e19883670c01016612c8058809b08040ce804c8107149c08840298052032203dc6cd2c5d01a603d806880c313c404585a30a72452c948879729cd01561bb8171006e0a544af8299150d012e41881a50095010e3ba80179c16020c02188c509ca5b4c23280ad07565b54481920f093e12ec6f68e131bfe361420482731c0a38746ec8df10b1e1fbc3a384d5002d010e5f28083182a381402186371c39010e31880ad1bfe38646f6811b1bb100f6b6a8092804b0aa40754007800e139c0128c9501bd001e015800f000e0094002800a801319cc02a9340800f00f40078043000e004c00481b8800f003c19284b1001e))) (q (ReplayFast.packedGroup 5 0x540018009005600ec01988390126003401787af004e00c4021802108ce011c0168079000a006401288332ac60e0c25c86e10036007c0c18c1d29ae01fa00fc00300f20064016818b02bd006e001816306bd003600680291852009c0048cd70006119c016801b003d00a60048467005200b609d804500ed00a6001818b004f52c4004401b85be33aa006c00d001200ac41c8015809e0da400d949a801b00242338015001a5bfc0044015800600343d68009008600ac014836f007600cc0428467006a02c40c181651846212c60e400d99a60b92004c00900de000405c801500de0024000803b002602ec02f92d1001a008e44c8091241a029200ac003001202cc02b4009800609841a180bb00821d1c004806f002600dc02f807b037100460548008801b000c41c800d064a004c05d826125a212c42c7889f0baa0bdc92087ef062a171c1a1804908c2085a006c02d00070de402e837903ce5b8400680030986510c008806f008200041b2801301760c941ae81b900aa02d40e94003800619ac35a866d256e01bc00080b300820c54009811706ba12b406080c50371004600886310022179c00a80670c660ac200ac06f0002003400a918d015e19ac0f3401580de00040f3800d0986000c5a7866b0f5a1aec0578de70a6d004626180a300de0004009801100de000400684c30bbe14e472b4011813e01bc000800d00221934158801500820d941378523062a030446d4011813e130c38295970db61b64298853b1bee1ddc0ed8352801b130c00680a3100a0ac4006809f016620142618df706a20c9403885a3004e1544039400d8ffe20142e8809b0c4a20bc3188038800711ac05e8011001a20141b2806f000202cc23584c300061c2c382866d0079000e24786db0db2022c00181ab10f619b49b086ff010e02840114011801a201403780010166130c3148c4900220602006c46b0986014403886d900a60034007836500de000405980b50096022c02681810562081c1d381aa80a311ac26182b126da019a01cc04100a602ac192835d00720ac2027c0a100a1006e0508062801301840448315014e01840328009003602dc6fb81b9064a03b41b28041023201f4205804f04c21184503404f895e163c151401b80de0d446fb801b25ce495404b81848013013c0308009001e0d446fb803b08c201d40484009898200240328061017e002c41c804103720d7419280ab00a60a54679957b007101961a1806188ce00d202dc05b04a60184044806524aa0232032c04104a6096c92a81ce80c352cc02dc0690586016c021806100ca096471e804680cb01a4161805b00c2010c032804680c3) (q (ReplayFast.packedGroup 4 0x7400d40018002002c00440018002001c0028003001a004c00780830032005c0084001802a0002004c009008e000200ec4670001005e00b8000803754040004005800a026200cc00521c5000e002800321a1001e00380052159004e0028fd88023001486f400f800a41da006c00520c1002e0028e1e8013010c0004007804200060068003000201bc047803b04c202ec05c84b100be00dc01180948003002c059806f000200440208df701760d441ae801300be02e401b92d10962228444c889d113e223490688b52482003c18a84bf009211840048423138e463400385230a66045c119942101ce074a007c06f001600040598013002202ec020835d006e017c007400b800a002a008c00304c1003e19280590371003600880128013000c0048261096202ec25f918d138e108c08b85230c9a0342003c00304c202ec968889f248212c40078481000e0c942c782f70b8e0c54291804908410026037800100250016004800500b612e400640058012001400ac467005900360068008800b000c0048839000a203c25c800d88ce0272002c003001200ac41c8019001a12ec0028024801b006441c800d001200ac00a8025097200fa00cc00d003200fc004883900a612e400e40199072014c00484bb00390056001800500110036004802b1072) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40423 : (runProg 6 (evenMask 217) (s40423,get4 s40423 0) p40423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h52 h68 h80 h85 h94 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40423 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3195,(R Z7261 u52 52),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z4080,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5065,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2414,(R (R Z6328 u16 16) u80 80),Z2414,Z2414⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3315 u120 120),(R (R Z7428 u16 16) u80 80),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1137,Z4290,Z1137,Z1137⟩,⟨(R u101 Z1889 101),Z5214,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2590,(R Z6906 u94 94),Z2590,Z2590⟩⟩,⟨⟨Z506,Z3563,(R Z7519 u94 94),Z506⟩,⟨Z1319,Z4464,Z1319,Z1319⟩,⟨Z2032,Z5570,Z2032,Z2032⟩,⟨Z2788,(R Z6997 u52 52),Z2788,Z2788⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z3762,(R Z7691 u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1489,(R Z4608 u120 120),Z1489,Z1489⟩,⟨(R u108 Z2268 108),Z6034,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2950 57),Z7116,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3240,(R (R Z7302 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z1011 u52 52),Z4136,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1760,Z5096,Z1760,Z1760⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6358 u94 94),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z298,Z3378,(R (R Z7445 u16 16) u80 80),Z298⟩,⟨Z1164,Z4342,Z1164,Z1164⟩,⟨(R u37 Z1906 37),(R Z5308 u120 120),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2641,(R (R Z6932 u16 16) u80 80),Z2641,Z2641⟩⟩,⟨⟨(R u91 Z554 91),Z3603,(R Z7562 u52 52),(R u91 Z554 91)⟩,⟨(R u27 Z1364 27),Z4502,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2112,Z5629,Z2112,Z2112⟩,⟨Z2829,(R Z7031 u52 52),Z2829,Z2829⟩⟩,⟨⟨Z766,Z3814,Z7742,Z766⟩,⟨Z1511,Z4646,Z1511,Z1511⟩,⟨Z2299,Z6080,Z2299,Z2299⟩,⟨(R u121 Z2982 121),Z7150,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3268,Z7372,(R u1 Z45 1)⟩,⟨Z1033,Z4178,Z1033,Z1033⟩,⟨Z1818,Z5129,Z1818,Z1818⟩,⟨(R u121 Z2519 121),Z6462,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z3434,(R (R (R Z7464 u16 16) u52 52) u80 80),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1201,Z4386,Z1201,Z1201⟩,⟨(R u101 Z1938 101),Z5431,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2696 u120 120),Z6951,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z621,Z3644,(R Z7607 u85 85),Z621⟩,⟨(R u91 Z1389 91),Z4536,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2158 108),Z5695,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2868,Z7062,Z2868,Z2868⟩⟩,⟨⟨(R Z878 u85 85),Z3839,(R Z7783 u52 52),(R Z878 u85 85)⟩,⟨(R u27 Z1558 27),Z4672,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2345,Z6198,Z2345,Z2345⟩,⟨(R u108 Z3092 108),(R (R Z7188 u16 16) u80 80),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3284,(R (R Z7410 u16 16) u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1102,(R Z4238 u120 120),Z1102,Z1102⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5174 u120 120),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2570,Z6618,Z2570,Z2570⟩⟩,⟨⟨Z475,Z3501,(R (R Z7486 u16 16) u80 80),Z475⟩,⟨Z1228,Z4430,Z1228,Z1228⟩,⟨(R u101 Z1985 101),Z5481,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2748 u85 85),Z6972,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z670,Z3715,Z7650,Z670⟩,⟨(R u91 Z1422 91),(R Z4576 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2252 108),Z5768,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2932 121),(R Z7084 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z918,Z3876,Z7816,Z918⟩,⟨(R u91 Z1597 91),(R Z4710 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2379,(R (R Z6303 u16 16) u80 80),Z2379,Z2379⟩,⟨(R u121 Z3143 121),(R Z7211 u52 52),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3205,(R Z7268 u52 52),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),(R Z4106 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5072,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2427,(R (R (R Z6333 u16 16) u52 52) u80 80),Z2427,Z2427⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3323,(R (R Z7432 u16 16) u80 80),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1144 u85 85),(R Z4300 u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1893 101),(R Z5231 u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2594,Z6912,Z2594,Z2594⟩⟩,⟨⟨Z510,Z3569,(R Z7527 u52 52),Z510⟩,⟨Z1327,Z4472,Z1327,Z1327⟩,⟨(R (R Z2061 u72 72) u120 120),(R Z5583 u120 120),(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨(R Z2802 u120 120),Z7006,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z722 u94 94),Z3775,(R Z7696 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1498 u85 85) u94 94),Z4616,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u108 Z2274 108),(R (R Z6044 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2954 57),(R Z7127 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3247,(R (R Z7306 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4146,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1765,Z5101,Z1765,Z1765⟩,⟨Z2464,Z6372,Z2464,Z2464⟩⟩,⟨⟨(R u8 Z310 8),Z3388,(R (R Z7450 u16 16) u80 80),(R u8 Z310 8)⟩,⟨Z1181,(R Z4354 u120 120),Z1181,Z1181⟩,⟨(R u37 Z1910 37),Z5334,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2646,(R (R Z6936 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨Z565,Z3615,(R Z7570 u85 85),Z565⟩,⟨(R u27 Z1374 27),Z4512,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2137,(R Z5639 u120 120),Z2137,Z2137⟩,⟨Z2847,(R (R Z7038 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z772 u80 80),Z3820,Z7746,(R Z772 u80 80)⟩,⟨Z1515,Z4656,Z1515,Z1515⟩,⟨(R u101 Z2311 101),Z6092,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7167 u52 52),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3272,(R Z7394 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1044,Z4188,Z1044,Z1044⟩,⟨(R u108 Z1846 108),Z5137,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2532 121),Z6538,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z406,Z3441,(R (R Z7474 u16 16) u80 80),Z406⟩,⟨Z1208,Z4398,Z1208,Z1208⟩,⟨Z1957,Z5442,Z1957,Z1957⟩,⟨Z2700,Z6956,Z2700,Z2700⟩⟩,⟨⟨Z640,Z3663,(R (R Z7627 u52 52) u85 85),Z640⟩,⟨Z1394,Z4544,Z1394,Z1394⟩,⟨Z2170,(R Z5734 u120 120),Z2170,Z2170⟩,⟨Z2875,(R (R (R Z7071 u16 16) u80 80) u94 94),Z2875,Z2875⟩⟩,⟨⟨Z898,Z3858,(R Z7791 u52 52),Z898⟩,⟨(R u27 Z1565 27),Z4682,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2352,(R (R Z6233 u16 16) u80 80),Z2352,Z2352⟩,⟨(R u108 Z3098 108),(R (R Z7192 u16 16) u80 80),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3294,(R (R (R Z7414 u16 16) u80 80) u85 85),(R u65 Z129 65)⟩,⟨Z1106,Z4248,Z1106,Z1106⟩,⟨(R u68 Z1863 68),Z5180,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2578,Z6628,Z2578,Z2578⟩⟩,⟨⟨Z482,Z3512,(R (R Z7490 u85 85) u94 94),Z482⟩,⟨(R (R Z1250 u72 72) u120 120),Z4438,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z1995 101),(R Z5503 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2764,Z6979,Z2764,Z2764⟩⟩,⟨⟨Z678,Z3722,Z7661,Z678⟩,⟨(R u91 Z1426 91),Z4584,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2256 108),Z5841,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2936 121),(R Z7095 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z924,Z3882,Z924,Z924⟩,⟨Z1621,(R Z4718 u120 120),Z1621,Z1621⟩,⟨Z2383,(R (R (R Z6307 u16 16) u80 80) u94 94),Z2383,Z2383⟩,⟨Z3155,Z7228,Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3209 u94 94),(R (R Z7293 u16 16) u80 80),(R u1 Z17 1)⟩,⟨(R u91 Z977 91),Z4114,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5084 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2432,(R (R Z6337 u16 16) u80 80),Z2432,Z2432⟩⟩,⟨⟨(R u8 Z261 8),Z3331,(R (R (R Z7436 u16 16) u80 80) u94 94),(R u8 Z261 8)⟩,⟨Z1148,Z4308,Z1148,Z1148⟩,⟨(R u101 Z1897 101),Z5241,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2619 u52 52),(R Z6919 u85 85),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3575,Z7536,(R u27 Z522 27)⟩,⟨Z1347,Z4484,Z1347,Z1347⟩,⟨(R u57 Z2067 57),Z5596,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,Z7014,Z2806,Z2806⟩⟩,⟨⟨Z737,Z3784,(R (R Z7727 u52 52) u94 94),Z737⟩,⟨Z1503,Z4626,Z1503,Z1503⟩,⟨(R u37 Z2281 37),Z6054,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2974 121),(R Z7133 u52 52),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3259,Z7335,(R u65 Z33 65)⟩,⟨Z1022,Z4156,Z1022,Z1022⟩,⟨Z1788,Z5107,Z1788,Z1788⟩,⟨(R u108 Z2472 108),(R Z6414 u85 85),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z348 u72 72),Z3412,(R (R Z7455 u16 16) u80 80),(R Z348 u72 72)⟩,⟨Z1193,Z4360,Z1193,Z1193⟩,⟨(R u37 Z1914 37),Z5360,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2682,(R (R Z6941 u16 16) u80 80),Z2682,Z2682⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z3620,(R (R Z7585 u85 85) u94 94),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1380 91),Z4520,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2144 108),(R Z5659 u120 120),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2854 u120 120),Z7047,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z830,Z3825,(R Z7763 u52 52),Z830⟩,⟨Z1519,Z4662,Z1519,Z1519⟩,⟨(R u101 Z2322 101),(R (R Z6111 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7171,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3276,(R (R Z7401 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1067,Z4208,Z1067,Z1067⟩,⟨(R u68 Z1851 68),Z5156,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2551,Z6572,Z2551,Z2551⟩⟩,⟨⟨(R u65 Z434 65),Z3447,(R (R Z7478 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1212,(R Z4408 u120 120),Z1212,Z1212⟩,⟨(R u37 Z1961 37),(R Z5460 u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2716 37),(R (R Z6960 u85 85) u94 94),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z647,Z3670,(R Z7633 u94 94),Z647⟩,⟨(R u27 Z1398 27),Z4552,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2197 108),Z5744,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2883,(R (R Z7076 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z906,Z3862,Z7805,Z906⟩,⟨(R u91 Z1580 91),Z4690,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2358,(R (R Z6293 u16 16) u80 80),Z2358,Z2358⟩,⟨(R u57 Z3112 57),(R (R Z7197 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3302,(R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85),(R u68 Z183 68)⟩,⟨Z1110,Z4260,Z1110,Z1110⟩,⟨(R u37 Z1876 37),(R Z5187 u120 120),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2582,(R (R Z6886 u16 16) u80 80),Z2582,Z2582⟩⟩,⟨⟨Z488,Z3519,(R Z7499 u85 85),Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4446,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1999 101),Z5529,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2774,(R Z6986 u94 94),Z2774,Z2774⟩⟩,⟨⟨Z688,Z3745,Z7665,Z688⟩,⟨(R u91 Z1430 91),Z4592,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2260 108),Z5850,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2941 121),(R (R Z7103 u52 52) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z930,Z3886,Z930,Z930⟩,⟨(R Z1630 u16 16),Z4726,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2392,(R (R Z6314 u16 16) u80 80),Z2392,Z2392⟩,⟨Z3173,(R Z7238 u94 94),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3232,(R (R Z7297 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z985,Z4124,Z985,Z985⟩,⟨Z1726,Z5089,Z1726,Z1726⟩,⟨Z2437,(R (R Z6342 u16 16) u80 80),Z2437,Z2437⟩⟩,⟨⟨(R Z294 u72 72),Z3372,(R (R (R Z7441 u16 16) u80 80) u94 94),(R Z294 u72 72)⟩,⟨Z1160,Z4324,Z1160,Z1160⟩,⟨(R u101 Z1902 101),Z5265,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2627,Z6924,Z2627,Z2627⟩⟩,⟨⟨(R u91 Z544 91),Z3596,Z7543,(R u91 Z544 91)⟩,⟨(R Z1356 u94 94),Z4492,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u121 Z2093 121),(R Z5604 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2813,Z7024,Z2813,Z2813⟩⟩,⟨⟨Z761,Z3792,Z7736,Z761⟩,⟨Z1507,Z4638,Z1507,Z1507⟩,⟨(R u37 Z2290 37),Z6066,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2978 121),(R Z7141 u52 52),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3264,(R Z7347 u94 94),(R u1 Z41 1)⟩,⟨Z1028,Z4166,Z1028,Z1028⟩,⟨Z1813,Z5114,Z1813,Z1813⟩,⟨(R Z2485 u80 80),(R (R Z6436 u52 52) u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u8 Z356 8),Z3418,(R (R Z7459 u16 16) u80 80),(R u8 Z356 8)⟩,⟨(R Z1197 u85 85),Z4372,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1934 101),(R Z5404 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2689,(R (R Z6945 u16 16) u80 80),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z605 68),Z3637,(R (R Z7593 u52 52) u85 85),(R u68 Z605 68)⟩,⟨(R u91 Z1384 91),Z4528,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2154 108),Z5684,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2861,Z7052,Z2861,Z2861⟩⟩,⟨⟨(R u1 Z842 1),Z3832,(R Z7772 u52 52),(R u1 Z842 1)⟩,⟨Z1525,Z4668,Z1525,Z1525⟩,⟨Z2332,(R (R Z6174 u16 16) u80 80),Z2332,Z2332⟩,⟨(R Z3074 u52 52),Z7178,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3280,(R (R Z7406 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1098,Z4220,Z1098,Z1098⟩,⟨(R u108 Z1855 108),Z5163,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2562 u52 52),(R Z6613 u52 52),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z455,Z3491,(R (R Z7482 u16 16) u80 80),Z455⟩,⟨(R u8 Z1218 8),Z4420,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1971 37),Z5466,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2732 101),(R (R Z6967 u52 52) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z665,Z3694,Z7644,Z665⟩,⟨(R u27 Z1402 27),Z4566,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2205 108),Z5750,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2918 57),(R (R Z7080 u16 16) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z911,Z3868,Z7810,Z911⟩,⟨(R u91 Z1590 91),Z4700,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2374,(R (R (R Z6298 u16 16) u80 80) u85 85),Z2374,Z2374⟩,⟨(R u121 Z3136 121),(R (R Z7201 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z3311 u120 120),(R (R (R Z7423 u16 16) u80 80) u94 94),(R (R u68 Z190 68) u72 72)⟩,⟨Z1114,Z4272,Z1114,Z1114⟩,⟨(R u37 Z1882 37),Z5191,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2586,Z6901,Z2586,Z2586⟩⟩,⟨⟨Z498,Z3525,Z7506,Z498⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4456 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2028,(R Z5547 u120 120),Z2028,Z2028⟩,⟨Z2778,Z6992,Z2778,Z2778⟩⟩,⟨⟨Z702,Z3750,Z7680,Z702⟩,⟨Z1456,Z4600,Z1456,Z1456⟩,⟨(R u108 Z2264 108),(R Z5870 u120 120),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2946,Z7109,Z2946,Z2946⟩⟩,⟨⟨Z934,Z4064,Z934,Z934⟩,⟨Z1650,Z4980,Z1650,Z1650⟩,⟨Z2404,(R (R Z6319 u16 16) u80 80),Z2404,Z2404⟩,⟨Z3181,Z7248,Z3181,Z3181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3196,Z7263,(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z4094,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1657 u80 80),Z5066,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2418,(R (R Z6329 u16 16) u80 80),Z2418,Z2418⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3316 u120 120),(R (R Z7429 u16 16) u80 80),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1140,Z4292,Z1140,Z1140⟩,⟨(R u101 Z1890 101),Z5215,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2591,Z6907,Z2591,Z2591⟩⟩,⟨⟨Z507,Z3564,(R Z7520 u94 94),Z507⟩,⟨Z1321,Z4466,Z1321,Z1321⟩,⟨(R Z2058 u120 120),Z5575,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2797,Z7000,Z2797,Z2797⟩⟩,⟨⟨(R Z719 u80 80),Z3763,(R (R Z7693 u52 52) u94 94),(R Z719 u80 80)⟩,⟨(R (R Z1494 u85 85) u94 94),Z4610,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u108 Z2269 108),(R (R Z6041 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2951 57),(R Z7118 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3241,(R (R (R Z7303 u16 16) u52 52) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4138,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1761,(R Z5098 u120 120),Z1761,Z1761⟩,⟨(R (R Z2460 u16 16) u44 44),Z6362,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z300,Z3380,(R (R Z7447 u16 16) u80 80),Z300⟩,⟨Z1170,Z4344,Z1170,Z1170⟩,⟨(R u37 Z1907 37),Z5330,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2642,(R (R (R Z6933 u16 16) u80 80) u85 85),Z2642,Z2642⟩⟩,⟨⟨(R u91 Z555 91),Z3604,Z7565,(R u91 Z555 91)⟩,⟨(R u27 Z1365 27),Z4504,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2117,(R Z5634 u120 120),Z2117,Z2117⟩,⟨Z2830,(R Z7032 u52 52),Z2830,Z2830⟩⟩,⟨⟨Z768,Z3816,Z7743,Z768⟩,⟨Z1512,Z4650,Z1512,Z1512⟩,⟨(R u101 Z2304 101),(R Z6086 u52 52),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2998,(R Z7159 u52 52),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3269,(R Z7373 u52 52),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1034 68),Z4180,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1819,Z5132,Z1819,Z1819⟩,⟨(R u121 Z2523 121),Z6464,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z3436,(R (R Z7465 u16 16) u80 80),(R u8 (R Z376 u4 4) 8)⟩,⟨(R u8 Z1204 8),Z4388,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1939 101),Z5432,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2697,Z6953,Z2697,Z2697⟩⟩,⟨⟨Z634,Z3645,(R (R Z7608 u52 52) u85 85),Z634⟩,⟨(R u91 Z1390 91),(R Z4538 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2160,Z5696,Z2160,Z2160⟩,⟨Z2869,(R (R Z7068 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z883,Z3840,(R Z7787 u52 52),Z883⟩,⟨(R u27 Z1559 27),Z4676,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2348,Z6202,Z2348,Z2348⟩,⟨(R u108 Z3094 108),(R (R (R Z7189 u16 16) u80 80) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3288,(R (R (R Z7411 u16 16) u80 80) u85 85),(R u65 Z125 65)⟩,⟨Z1103,(R Z4240 u120 120),Z1103,Z1103⟩,⟨(R u68 Z1860 68),Z5176,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2571,Z6620,Z2571,Z2571⟩⟩,⟨⟨Z478,Z3508,(R (R Z7487 u16 16) u80 80),Z478⟩,⟨Z1229,Z4432,Z1229,Z1229⟩,⟨(R u101 Z1986 101),Z5487,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2753,Z6974,Z2753,Z2753⟩⟩,⟨⟨Z671,Z3716,Z7652,Z671⟩,⟨(R u91 Z1423 91),Z4578,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2253 108),Z5771,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2933 121),Z7087,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z920,Z3879,(R Z7844 u52 52),Z920⟩,⟨(R u91 Z1598 91),(R Z4712 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2380,(R (R Z6304 u16 16) u80 80),Z2380,Z2380⟩,⟨(R u121 Z3144 121),(R (R Z7216 u85 85) u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3206 u94 94),Z7269,(R u1 Z13 1)⟩,⟨(R u91 Z970 91),(R Z4108 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5073,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2429,(R (R (R Z6334 u16 16) u52 52) u80 80),Z2429,Z2429⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3325,(R (R Z7433 u16 16) u80 80),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4302,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u101 Z1894 101),Z5233,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2606,(R Z6913 u52 52),Z2606,Z2606⟩⟩,⟨⟨Z511,Z3570,Z7528,Z511⟩,⟨Z1329,Z4476,Z1329,Z1329⟩,⟨(R (R Z2062 u72 72) u120 120),Z5587,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨(R Z2803 u120 120),Z7010,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z3776,(R (R Z7701 u52 52) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R Z1499 u85 85),Z4618,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2275 108),Z6046,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2955 57),Z7128,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3252,Z7312,(R u65 Z30 65)⟩,⟨Z1016,Z4148,Z1016,Z1016⟩,⟨Z1773,Z5103,Z1773,Z1773⟩,⟨(R u108 Z2466 108),Z6390,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z326,Z3394,(R (R Z7451 u16 16) u80 80),Z326⟩,⟨Z1182,(R Z4355 u120 120),Z1182,Z1182⟩,⟨(R u37 Z1911 37),Z5335,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2675,(R (R Z6937 u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z3616,(R Z7575 u85 85),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨(R u27 Z1377 27),Z4514,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2138 u44 44),(R Z5648 u120 120),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2850,Z7039,Z2850,Z2850⟩⟩,⟨⟨(R Z773 u80 80),Z3821,(R Z7755 u52 52),(R Z773 u80 80)⟩,⟨Z1516,(R Z4657 u120 120),Z1516,Z1516⟩,⟨(R u101 Z2316 101),Z6094,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7168 u52 52),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3273,(R (R (R Z7398 u16 16) u80 80) u85 85),(R u65 Z66 65)⟩,⟨Z1063,Z4196,Z1063,Z1063⟩,⟨(R u68 Z1848 68),Z5139,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2537,Z6558,Z2537,Z2537⟩⟩,⟨⟨(R u1 Z408 1),Z3443,(R (R (R Z7475 u16 16) u52 52) u80 80),(R u1 Z408 1)⟩,⟨(R u8 Z1209 8),Z4400,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1958,Z5443,Z1958,Z1958⟩,⟨(R u37 Z2703 37),Z6957,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z642,Z3665,(R (R Z7628 u52 52) u85 85),Z642⟩,⟨(R u27 Z1395 27),Z4546,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2188,Z5735,Z2188,Z2188⟩,⟨Z2879,(R (R Z7072 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z901,Z3859,(R Z7792 u52 52),Z901⟩,⟨(R u27 Z1566 27),Z4684,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2353,(R (R Z6234 u16 16) u80 80),Z2353,Z2353⟩,⟨Z3100,(R (R Z7193 u16 16) u80 80),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3296,(R (R (R Z7415 u16 16) u80 80) u85 85),(R u65 Z130 65)⟩,⟨Z1107,Z4250,Z1107,Z1107⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5181,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2579,(R Z6676 u52 52),Z2579,Z2579⟩⟩,⟨⟨Z484,Z3514,(R Z7491 u85 85),Z484⟩,⟨(R (R Z1251 u72 72) u120 120),Z4440,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z1996 101),(R Z5505 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2766,Z6980,Z2766,Z2766⟩⟩,⟨⟨Z679,Z3739,Z7662,Z679⟩,⟨(R u91 Z1427 91),Z4586,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2257 108),(R Z5847 u120 120),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2938 121),(R (R Z7096 u85 85) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z925,Z3883,Z925,Z925⟩,⟨(R Z1627 u16 16),(R Z4720 u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2385,(R (R (R Z6308 u16 16) u80 80) u94 94),Z2385,Z2385⟩,⟨Z3158,Z7230,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3210 u94 94),(R (R (R Z7294 u16 16) u80 80) u85 85),(R u1 Z18 1)⟩,⟨(R u91 Z979 91),Z4116,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5086,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2433,(R (R Z6338 u16 16) u80 80),Z2433,Z2433⟩⟩,⟨⟨(R u8 Z263 8),Z3337,(R (R (R Z7438 u16 16) u80 80) u94 94),(R u8 Z263 8)⟩,⟨Z1151,Z4312,Z1151,Z1151⟩,⟨(R u101 Z1898 101),Z5244,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2621,Z6920,Z2621,Z2621⟩⟩,⟨⟨(R u27 Z528 27),Z3578,Z7540,(R u27 Z528 27)⟩,⟨Z1353,Z4486,Z1353,Z1353⟩,⟨(R u57 Z2070 57),Z5598,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2807,Z7015,Z2807,Z2807⟩⟩,⟨⟨Z738,Z3786,(R (R Z7728 u52 52) u94 94),Z738⟩,⟨Z1504,Z4628,Z1504,Z1504⟩,⟨(R u37 Z2284 37),Z6056,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2975 121),Z7134,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3260,Z7337,(R u65 Z34 65)⟩,⟨(R u68 Z1025 68),Z4160,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1791,Z5109,Z1791,Z1791⟩,⟨(R u108 Z2473 108),(R Z6418 u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z349 u72 72),Z3413,(R (R Z7456 u16 16) u80 80),(R Z349 u72 72)⟩,⟨Z1194,Z4364,Z1194,Z1194⟩,⟨(R u37 Z1915 37),Z5375,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2683,(R (R (R Z6942 u16 16) u52 52) u80 80),Z2683,Z2683⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z3632,(R (R Z7586 u85 85) u94 94),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1381 91),Z4522,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2145 108),Z5660,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z2855 u120 120),(R Z7049 u52 52),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z833 1),Z3828,(R Z7764 u52 52),(R u1 Z833 1)⟩,⟨Z1520,Z4664,Z1520,Z1520⟩,⟨Z2325,(R (R Z6112 u16 16) u80 80),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7172,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3277,(R (R Z7402 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1095,Z4210,Z1095,Z1095⟩,⟨(R u108 Z1852 108),Z5159,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2558,Z6578,Z2558,Z2558⟩⟩,⟨⟨(R u65 Z437 65),Z3449,(R (R (R Z7479 u16 16) u52 52) u80 80),(R u65 Z437 65)⟩,⟨(R u8 Z1215 8),Z4412,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1962 37),Z5461,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2719 37),(R Z6961 u85 85),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z648,Z3689,(R Z7635 u94 94),Z648⟩,⟨(R u27 Z1399 27),Z4556,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2198 108),(R Z5747 u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z2884 u52 52),(R (R Z7077 u16 16) u80 80),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z908,Z3863,Z7806,Z908⟩,⟨(R u91 Z1584 91),Z4692,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2367,(R (R Z6294 u16 16) u80 80),Z2367,Z2367⟩,⟨(R u57 Z3117 57),(R (R (R Z7198 u16 16) u52 52) u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3303,(R (R (R Z7420 u16 16) u80 80) u85 85),(R u68 Z187 68)⟩,⟨Z1111,Z4264,Z1111,Z1111⟩,⟨(R u37 Z1879 37),(R Z5188 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2583,Z6895,Z2583,Z2583⟩⟩,⟨⟨Z492,Z3521,(R Z7500 u85 85),Z492⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4448,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2000 101),(R Z5538 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2775,(R (R Z6988 u52 52) u94 94),Z2775,Z2775⟩⟩,⟨⟨Z689,Z3746,(R Z7674 u52 52),Z689⟩,⟨Z1447,Z4594,Z1447,Z1447⟩,⟨(R u108 Z2261 108),Z5851,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2942 121),(R Z7104 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z931,Z3888,Z931,Z931⟩,⟨(R Z1631 u16 16),Z4728,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2398,(R (R Z6316 u16 16) u80 80),Z2398,Z2398⟩,⟨Z3174,(R Z7239 u94 94),Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3233,(R (R Z7298 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z989,Z4128,Z989,Z989⟩,⟨Z1734,Z5090,Z1734,Z1734⟩,⟨Z2438,(R (R Z6344 u16 16) u80 80),Z2438,Z2438⟩⟩,⟨⟨(R Z295 u72 72),Z3373,(R (R (R Z7442 u16 16) u80 80) u94 94),(R Z295 u72 72)⟩,⟨Z1161,Z4328,Z1161,Z1161⟩,⟨(R u101 Z1903 101),(R Z5294 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2630,Z6926,Z2630,Z2630⟩⟩,⟨⟨(R u91 Z546 91),Z3598,Z7544,(R u91 Z546 91)⟩,⟨Z1357,Z4496,Z1357,Z1357⟩,⟨(R u121 Z2100 121),Z5606,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2815,Z7025,Z2815,Z2815⟩⟩,⟨⟨Z763,Z3810,(R Z7737 u52 52),Z763⟩,⟨Z1508,Z4640,Z1508,Z1508⟩,⟨(R u37 Z2291 37),Z6070,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z7143,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3265,(R (R Z7349 u52 52) u94 94),(R u1 Z42 1)⟩,⟨(R u68 Z1029 68),Z4168,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1814,Z5115,Z1814,Z1814⟩,⟨(R u57 Z2490 57),(R Z6438 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u8 Z357 8),Z3420,(R (R Z7460 u16 16) u80 80),(R u8 Z357 8)⟩,⟨(R Z1198 u85 85),Z4376,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1935 101),Z5421,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2693,Z6947,Z2693,Z2693⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3639,(R Z7595 u85 85),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1385 91),Z4530,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2155 108),(R Z5689 u120 120),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2862,(R (R Z7053 u16 16) u80 80),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z849 1),Z3833,Z7773,(R u1 Z849 1)⟩,⟨Z1526,Z4669,Z1526,Z1526⟩,⟨Z2339,(R (R Z6176 u16 16) u80 80),Z2339,Z2339⟩,⟨(R (R Z3076 u44 44) u52 52),Z7180,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3281,(R (R (R Z7407 u16 16) u52 52) u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,Z4230,Z1099,Z1099⟩,⟨Z1856,Z5164,Z1856,Z1856⟩,⟨(R Z2563 u52 52),(R Z6614 u52 52),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z459,Z3493,(R (R (R Z7483 u16 16) u52 52) u80 80),Z459⟩,⟨Z1219,Z4424,Z1219,Z1219⟩,⟨(R u37 Z1972 37),(R Z5469 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2734 101),(R Z6968 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z666,Z3707,Z7646,Z666⟩,⟨(R u27 Z1403 27),Z4568,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2222,Z5751,Z2222,Z2222⟩,⟨(R u57 Z2929 57),(R (R Z7081 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z913,Z3873,(R Z7812 u52 52),Z913⟩,⟨(R u91 Z1591 91),Z4704,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2376,(R (R (R Z6300 u16 16) u80 80) u85 85),Z2376,Z2376⟩,⟨(R u121 Z3137 121),Z7205,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),(R Z3312 u120 120),(R (R Z7424 u16 16) u80 80),(R u68 Z191 68)⟩,⟨Z1115,Z4280,Z1115,Z1115⟩,⟨(R u37 Z1883 37),Z5192,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2587,(R (R Z6902 u16 16) u80 80),Z2587,Z2587⟩⟩,⟨⟨Z499,Z3536,Z7509,Z499⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4458,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u8 Z2029 8),(R Z5555 u120 120),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2779,Z6993,Z2779,Z2779⟩⟩,⟨⟨Z704,Z3752,(R Z7683 u52 52),Z704⟩,⟨Z1469,Z4602,Z1469,Z1469⟩,⟨(R u108 Z2265 108),(R Z5871 u120 120),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2947 57),Z7110,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z935,Z4068,Z935,Z935⟩,⟨(R (R Z1653 u80 80) u94 94),Z4988,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2406,(R (R Z6320 u16 16) u80 80),Z2406,Z2406⟩,⟨Z3186,Z7251,Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3198,Z7266,(R u1 Z9 1)⟩,⟨Z959,Z4096,Z959,Z959⟩,⟨(R (R Z1658 u80 80) u94 94),Z5067,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2421,(R (R Z6330 u16 16) u80 80),Z2421,Z2421⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3317,(R (R (R Z7430 u16 16) u52 52) u80 80),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4296,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u101 Z1891 101),Z5221,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2592,Z6909,Z2592,Z2592⟩⟩,⟨⟨Z508,Z3566,(R Z7521 u94 94),Z508⟩,⟨Z1324,Z4468,Z1324,Z1324⟩,⟨(R Z2059 u72 72),(R Z5581 u120 120),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R Z2800 u120 120),Z7001,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z3764,(R Z7694 u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),Z4612,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u108 Z2270 108),(R (R Z6042 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2952 57),(R Z7122 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3245,(R (R Z7304 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4140,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1762,Z5099,Z1762,Z1762⟩,⟨(R u108 Z2462 108),Z6366,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u8 Z308 8),Z3382,(R (R Z7448 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1173,Z4346,Z1173,Z1173⟩,⟨(R u37 Z1908 37),Z5331,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2644,(R (R Z6934 u16 16) u80 80),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z557 91),Z3613,(R (R Z7567 u85 85) u94 94),(R u91 Z557 91)⟩,⟨(R u27 Z1371 27),Z4508,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2126,Z5635,Z2126,Z2126⟩,⟨Z2831,Z7035,Z2831,Z2831⟩⟩,⟨⟨Z770,Z3817,(R Z7744 u52 52),Z770⟩,⟨Z1513,Z4652,Z1513,Z1513⟩,⟨(R u101 Z2307 101),(R Z6088 u52 52),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7161,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3270,Z7374,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1035 68),Z4184,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R Z5134 u120 120),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨(R u121 Z2525 121),Z6484,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3437,(R (R Z7466 u16 16) u80 80),(R (R u8 Z377 8) u16 16)⟩,⟨Z1206,Z4392,Z1206,Z1206⟩,⟨(R u101 Z1940 101),(R Z5439 u120 120),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2698 u120 120),Z6954,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z637,Z3656,(R Z7609 u85 85),Z637⟩,⟨(R u91 Z1392 91),(R Z4540 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2162,(R Z5704 u120 120),Z2162,Z2162⟩,⟨Z2873,(R (R (R Z7069 u16 16) u80 80) u85 85),Z2873,Z2873⟩⟩,⟨⟨Z894,Z3841,Z7788,Z894⟩,⟨(R u27 Z1560 27),(R Z4678 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2350,Z6214,Z2350,Z2350⟩,⟨(R u108 Z3095 108),(R (R Z7190 u16 16) u80 80),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3291,(R (R (R (R Z7412 u16 16) u80 80) u85 85) u94 94),(R u65 Z126 65)⟩,⟨Z1104,Z4242,Z1104,Z1104⟩,⟨(R u108 Z1861 108),Z5177,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2573,Z6622,Z2573,Z2573⟩⟩,⟨⟨Z480,Z3509,(R (R Z7488 u16 16) u80 80),Z480⟩,⟨Z1232,Z4434,Z1232,Z1232⟩,⟨(R u101 Z1987 101),(R Z5490 u120 120),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2760,Z6976,Z2760,Z2760⟩⟩,⟨⟨Z676,Z3719,Z7654,Z676⟩,⟨(R u91 Z1424 91),Z4580,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2254 108),(R Z5783 u120 120),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2934 121),(R Z7091 u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z921,Z3880,(R Z7845 u52 52),Z921⟩,⟨Z1603,(R Z4714 u120 120),Z1603,Z1603⟩,⟨Z2381,(R (R (R Z6305 u16 16) u80 80) u94 94),Z2381,Z2381⟩,⟨(R u121 Z3149 121),(R Z7218 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3207 u94 94),Z7270,(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z4110,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5074,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2430,(R (R (R Z6335 u16 16) u52 52) u80 80),Z2430,Z2430⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3326,(R (R (R Z7434 u16 16) u80 80) u94 94),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4304,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u101 Z1895 101),Z5234,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2616 u52 52),Z6915,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z512,Z3572,Z7531,Z512⟩,⟨Z1330,Z4478,Z1330,Z1330⟩,⟨(R (R Z2063 u72 72) u120 120),Z5591,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨Z2804,(R Z7012 u52 52),Z2804,Z2804⟩⟩,⟨⟨Z724,Z3780,(R Z7702 u94 94),Z724⟩,⟨Z1501,Z4620,Z1501,Z1501⟩,⟨Z2276,(R Z6050 u85 85),Z2276,Z2276⟩,⟨(R u57 Z2956 57),Z7131,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3257,(R (R Z7321 u85 85) u94 94),(R u65 Z31 65)⟩,⟨(R u68 Z1018 68),Z4150,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1786,Z5105,Z1786,Z1786⟩,⟨(R u108 Z2467 108),(R Z6404 u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z346,Z3395,(R (R Z7452 u16 16) u80 80),Z346⟩,⟨Z1183,(R Z4356 u120 120),Z1183,Z1183⟩,⟨(R u37 Z1912 37),(R Z5336 u120 120),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2676,(R (R Z6938 u16 16) u80 80),Z2676,Z2676⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3617,(R (R Z7579 u85 85) u94 94),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1378 91),Z4516,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2140 u44 44),(R Z5649 u120 120),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2852,(R Z7042 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z774 u80 80),Z3823,Z7756,(R Z774 u80 80)⟩,⟨Z1517,(R Z4658 u120 120),Z1517,Z1517⟩,⟨(R u101 Z2317 101),(R (R Z6109 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7169 u52 52),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3274,(R (R Z7399 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1065,Z4200,Z1065,Z1065⟩,⟨(R u108 Z1849 108),(R Z5153 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2541,Z6562,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z411 1),Z3445,(R (R Z7476 u16 16) u80 80),(R u1 Z411 1)⟩,⟨Z1210,Z4404,Z1210,Z1210⟩,⟨(R u37 Z1959 37),(R Z5450 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2710 37),Z6958,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z643,Z3666,(R Z7630 u85 85),Z643⟩,⟨(R u27 Z1396 27),Z4548,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2193 u44 44),Z5736,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z2880 u52 52),(R (R Z7073 u16 16) u80 80),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z904,Z3860,Z7795,Z904⟩,⟨(R u27 Z1571 27),Z4686,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2354,(R (R Z6235 u16 16) u80 80),Z2354,Z2354⟩,⟨Z3105,(R (R Z7194 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3297,(R (R (R Z7417 u16 16) u80 80) u85 85),(R u68 Z175 68)⟩,⟨Z1108,Z4252,Z1108,Z1108⟩,⟨(R u37 Z1873 37),Z5182,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2580,(R Z6696 u52 52),Z2580,Z2580⟩⟩,⟨⟨Z485,Z3515,(R Z7493 u85 85),Z485⟩,⟨(R (R Z1252 u72 72) u120 120),Z4442,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z1997 101),Z5511,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2768,(R Z6982 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z680,Z3742,(R Z7663 u52 52),Z680⟩,⟨(R u91 Z1428 91),Z4588,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2258 108),(R Z5848 u120 120),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2939 121),(R Z7097 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z927,Z3884,Z927,Z927⟩,⟨Z1628,Z4722,Z1628,Z1628⟩,⟨Z2388,(R (R Z6310 u16 16) u80 80),Z2388,Z2388⟩,⟨Z3167,Z7232,Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R (R Z7295 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z4118,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5087,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2434,(R (R Z6339 u16 16) u80 80),Z2434,Z2434⟩⟩,⟨⟨Z272,Z3339,(R (R (R Z7439 u16 16) u80 80) u94 94),Z272⟩,⟨Z1152,Z4316,Z1152,Z1152⟩,⟨(R u101 Z1899 101),Z5255,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2623,(R Z6921 u94 94),Z2623,Z2623⟩⟩,⟨⟨(R u27 Z531 27),Z3589,Z7541,(R u27 Z531 27)⟩,⟨(R Z1354 u94 94),Z4488,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u57 Z2076 57),Z5599,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2808,Z7022,Z2808,Z2808⟩⟩,⟨⟨Z739,Z3787,(R (R Z7729 u52 52) u94 94),Z739⟩,⟨Z1505,(R Z4634 u120 120),Z1505,Z1505⟩,⟨(R u37 Z2285 37),(R Z6058 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2976 121),Z7135,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨Z35,Z3262,Z7340,Z35⟩,⟨Z1026,Z4162,Z1026,Z1026⟩,⟨Z1801,Z5112,Z1801,Z1801⟩,⟨Z2475,(R Z6420 u85 85),Z2475,Z2475⟩⟩,⟨⟨(R Z350 u72 72),Z3415,(R (R (R Z7457 u16 16) u52 52) u80 80),(R Z350 u72 72)⟩,⟨(R Z1195 u85 85),Z4366,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1932 101),(R Z5378 u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2687,(R (R Z6943 u16 16) u80 80),Z2687,Z2687⟩⟩,⟨⟨(R u68 Z593 68),Z3633,(R (R Z7587 u85 85) u94 94),(R u68 Z593 68)⟩,⟨(R u91 Z1382 91),Z4524,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2147 108),Z5661,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z2856 u120 120),Z7050,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u1 Z836 1),Z3829,Z7766,(R u1 Z836 1)⟩,⟨Z1521,Z4666,Z1521,Z1521⟩,⟨Z2329,Z6122,Z2329,Z2329⟩,⟨Z3052,(R (R Z7173 u16 16) u80 80),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3278,(R (R Z7403 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1096,Z4212,Z1096,Z1096⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5161 u120 120),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2560,Z6596,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z443 65),Z3460,(R (R Z7480 u16 16) u80 80),(R u65 Z443 65)⟩,⟨Z1216,Z4416,Z1216,Z1216⟩,⟨(R u37 Z1969 37),Z5462,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2720 37),(R Z6963 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z656,Z3690,(R Z7640 u94 94),Z656⟩,⟨(R u27 Z1400 27),Z4562,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2201 108),(R Z5748 u120 120),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z2885 u52 52),(R (R (R Z7078 u16 16) u52 52) u80 80),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z909,Z3864,Z7807,Z909⟩,⟨(R u91 Z1585 91),(R Z4696 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2368,(R (R Z6295 u16 16) u80 80),Z2368,Z2368⟩,⟨(R u57 Z3118 57),(R (R Z7199 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3306,(R (R (R Z7421 u16 16) u80 80) u85 85),(R (R u68 Z188 68) u72 72)⟩,⟨Z1112,Z4268,Z1112,Z1112⟩,⟨(R u37 Z1880 37),(R Z5189 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2584,Z6896,Z2584,Z2584⟩⟩,⟨⟨Z496,Z3522,Z7502,Z496⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4452,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2011,Z5539,Z2011,Z2011⟩,⟨Z2776,(R Z6990 u94 94),Z2776,Z2776⟩⟩,⟨⟨Z690,Z3747,Z7676,Z690⟩,⟨Z1450,Z4596,Z1450,Z1450⟩,⟨(R u108 Z2262 108),Z5852,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2943 121),(R Z7105 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z932,Z4052,Z932,Z932⟩,⟨(R Z1632 u16 16),Z4732,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2401,(R (R Z6317 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3178,(R Z7243 u94 94),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3234,(R (R Z7299 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z990,Z4130,Z990,Z990⟩,⟨Z1735,Z5091,Z1735,Z1735⟩,⟨Z2443,(R (R Z6346 u16 16) u80 80),Z2443,Z2443⟩⟩,⟨⟨(R Z296 u72 72),Z3375,(R (R (R Z7443 u16 16) u80 80) u94 94),(R Z296 u72 72)⟩,⟨Z1162,Z4332,Z1162,Z1162⟩,⟨(R u101 Z1904 101),Z5296,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2632,(R Z6928 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z548 91),Z3601,(R Z7553 u52 52),(R u91 Z548 91)⟩,⟨(R Z1358 u94 94),(R Z4498 u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u121 Z2106 121),Z5610,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2824,(R Z7027 u52 52),Z2824,Z2824⟩⟩,⟨⟨Z764,Z3811,Z7738,Z764⟩,⟨Z1509,Z4642,Z1509,Z1509⟩,⟨(R u37 Z2294 37),Z6072,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2980 121),Z7146,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3266,(R Z7358 u52 52),(R u1 Z43 1)⟩,⟨(R u68 Z1031 68),(R Z4174 u120 120),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1815,Z5116,Z1815,Z1815⟩,⟨Z2511,(R Z6440 u85 85),Z2511,Z2511⟩⟩,⟨⟨(R u8 Z363 8),Z3432,(R (R Z7462 u16 16) u80 80),(R u8 Z363 8)⟩,⟨Z1199,Z4380,Z1199,Z1199⟩,⟨(R u101 Z1936 101),(R Z5427 u120 120),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2694 u120 120),(R Z6948 u94 94),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3641,(R Z7597 u85 85),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1387 91),Z4532,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2156 108),Z5690,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2863,Z7056,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z859 65),Z3835,Z7774,(R u65 Z859 65)⟩,⟨Z1553,Z4670,Z1553,Z1553⟩,⟨Z2341,(R Z6190 u94 94),Z2341,Z2341⟩,⟨(R (R Z3077 u44 44) u52 52),Z7182,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3282,(R (R Z7408 u16 16) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,Z4232,Z1100,Z1100⟩,⟨(R u68 Z1857 68),Z5165,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2567 u52 52),(R Z6615 u52 52),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z471,Z3495,(R (R (R Z7484 u16 16) u52 52) u80 80),Z471⟩,⟨(R u8 Z1220 8),Z4426,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1973 37),Z5474,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2738 101),(R Z6969 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z668,Z3708,(R Z7648 u52 52),Z668⟩,⟨(R u27 Z1404 27),(R Z4573 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2250 108),Z5752,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2930 121),(R Z7082 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z914,Z3874,(R Z7813 u52 52),Z914⟩,⟨(R u91 Z1592 91),Z4706,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2377,(R (R Z6301 u16 16) u80 80),Z2377,Z2377⟩,⟨(R u121 Z3138 121),Z7207,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3313,(R (R Z7425 u16 16) u80 80),(R (R u68 Z192 68) u72 72)⟩,⟨Z1133,Z4286,Z1133,Z1133⟩,⟨(R u37 Z1885 37),Z5194,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2588,(R Z6904 u85 85),Z2588,Z2588⟩⟩,⟨⟨Z501,Z3539,Z7510,Z501⟩,⟨Z1307,Z4460,Z1307,Z1307⟩,⟨(R u8 Z2030 8),(R Z5562 u120 120),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2784,Z6995,Z2784,Z2784⟩⟩,⟨⟨Z706,Z3756,Z7685,Z706⟩,⟨Z1470,Z4604,Z1470,Z1470⟩,⟨(R u108 Z2266 108),Z5872,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2948 57),Z7113,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z936,Z4072,Z936,Z936⟩,⟨(R Z1654 u94 94),Z5003,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2407,(R (R Z6325 u16 16) u80 80),Z2407,Z2407⟩,⟨Z3187,(R Z7253 u52 52),Z3187,Z3187⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3201,Z7267,(R u1 Z10 1)⟩,⟨(R u91 Z964 91),Z4098,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1659,(R Z5069 u120 120),Z1659,Z1659⟩,⟨Z2424,(R (R Z6332 u16 16) u80 80),Z2424,Z2424⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3321,(R (R Z7431 u16 16) u80 80),(R u37 (R u1 Z213 1) 37)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4298 u120 120),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u101 Z1892 101),Z5230,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2593,Z6911,Z2593,Z2593⟩⟩,⟨⟨Z509,Z3568,Z7525,Z509⟩,⟨Z1325,Z4470,Z1325,Z1325⟩,⟨(R (R Z2060 u72 72) u120 120),(R Z5582 u120 120),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨(R Z2801 u120 120),(R Z7005 u52 52),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z3773,(R Z7695 u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1496 u94 94),Z4614,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u108 Z2272 108),(R (R Z6043 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2953 57),(R (R Z7124 u52 52) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3246,(R (R Z7305 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4144,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1763,Z5100,Z1763,Z1763⟩,⟨Z2463,Z6370,Z2463,Z2463⟩⟩,⟨⟨(R u8 Z309 8),Z3384,(R (R (R Z7449 u16 16) u52 52) u80 80),(R u8 Z309 8)⟩,⟨Z1180,Z4348,Z1180,Z1180⟩,⟨(R u37 Z1909 37),Z5332,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2645,(R (R (R Z6935 u16 16) u80 80) u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u91 Z558 91),Z3614,(R Z7568 u85 85),(R u91 Z558 91)⟩,⟨(R u27 Z1372 27),Z4510,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2135,Z5636,Z2135,Z2135⟩,⟨Z2832,Z7037,Z2832,Z2832⟩⟩,⟨⟨(R Z771 u80 80),Z3818,Z7745,(R Z771 u80 80)⟩,⟨Z1514,Z4654,Z1514,Z1514⟩,⟨(R u101 Z2310 101),Z6090,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7163 u52 52),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3271,Z7375,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1037,Z4186,Z1037,Z1037⟩,⟨Z1845,Z5136,Z1845,Z1845⟩,⟨(R u121 Z2529 121),(R Z6494 u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z3439,(R (R Z7467 u16 16) u80 80),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨(R u8 Z1207 8),Z4396,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1941 101),Z5441,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2699 u120 120),(R Z6955 u52 52),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z639,Z3661,(R Z7610 u85 85),Z639⟩,⟨(R u91 Z1393 91),Z4542,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2168,Z5706,Z2168,Z2168⟩,⟨Z2874,(R (R Z7070 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z896,Z3854,Z7789,Z896⟩,⟨(R u27 Z1564 27),(R Z4680 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2351,Z6230,Z2351,Z2351⟩,⟨(R u108 Z3097 108),(R (R (R Z7191 u16 16) u80 80) u94 94),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3293,(R (R (R Z7413 u16 16) u80 80) u85 85),(R u65 Z127 65)⟩,⟨Z1105,Z4244,Z1105,Z1105⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5179 u120 120),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2577,Z6624,Z2577,Z2577⟩⟩,⟨⟨Z481,Z3510,(R Z7489 u85 85),Z481⟩,⟨Z1238,Z4436,Z1238,Z1238⟩,⟨(R u101 Z1988 101),Z5493,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2762,(R Z6978 u52 52),Z2762,Z2762⟩⟩,⟨⟨Z677,Z3721,(R Z7656 u52 52),Z677⟩,⟨(R u91 Z1425 91),Z4582,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2255 108),(R Z5784 u120 120),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2935 121),Z7092,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z922,Z3881,(R Z7849 u52 52),Z922⟩,⟨Z1606,(R Z4716 u120 120),Z1606,Z1606⟩,⟨Z2382,(R (R (R Z6306 u16 16) u80 80) u94 94),Z2382,Z2382⟩,⟨(R u121 Z3150 121),(R (R Z7223 u52 52) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3208 u94 94),(R Z7288 u52 52),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z4112,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5078,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2431,(R (R (R Z6336 u16 16) u52 52) u80 80),Z2431,Z2431⟩⟩,⟨⟨Z247,Z3327,(R (R (R Z7435 u16 16) u80 80) u94 94),Z247⟩,⟨(R Z1147 u94 94),Z4306,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 Z1896 101),Z5237,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2618 u52 52),(R (R Z6917 u16 16) u80 80),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3574,(R Z7535 u52 52),(R u27 Z518 27)⟩,⟨Z1331,Z4480,Z1331,Z1331⟩,⟨Z2064,Z5595,Z2064,Z2064⟩,⟨(R Z2805 u120 120),Z7013,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z735,Z3782,(R Z7721 u94 94),Z735⟩,⟨Z1502,Z4622,Z1502,Z1502⟩,⟨(R u37 Z2278 37),(R Z6052 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),Z7132,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3258,Z7333,(R u65 Z32 65)⟩,⟨(R u68 Z1021 68),Z4152,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1787,Z5106,Z1787,Z1787⟩,⟨Z2469,(R Z6410 u85 85),Z2469,Z2469⟩⟩,⟨⟨(R Z347 u72 72),Z3399,(R (R Z7453 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1184,Z4358,Z1184,Z1184⟩,⟨(R u37 Z1913 37),(R Z5359 u120 120),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2677,(R (R Z6940 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3619,(R (R (R Z7584 u52 52) u85 85) u94 94),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1379 91),Z4518,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2141 u44 44),Z5656,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z2853 u120 120),Z7043,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z775 u80 80),Z3824,(R Z7759 u52 52),(R Z775 u80 80)⟩,⟨Z1518,(R Z4660 u120 120),Z1518,Z1518⟩,⟨(R u101 Z2320 101),(R (R Z6110 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7170,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3275,(R (R (R Z7400 u16 16) u80 80) u94 94),(R u65 Z68 65)⟩,⟨Z1066,Z4204,Z1066,Z1066⟩,⟨Z1850,Z5154,Z1850,Z1850⟩,⟨Z2547,Z6570,Z2547,Z2547⟩⟩,⟨⟨(R u1 Z424 1),Z3446,(R (R Z7477 u16 16) u80 80),(R u1 Z424 1)⟩,⟨(R u8 Z1211 8),(R Z4406 u120 120),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1960 37),Z5452,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2714 37),(R Z6959 u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z645,Z3668,(R Z7631 u85 85),Z645⟩,⟨(R u27 Z1397 27),Z4550,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2194 u44 44),Z5737,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z2881 u52 52),(R (R Z7074 u16 16) u80 80),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z905,Z3861,(R Z7804 u52 52),Z905⟩,⟨(R u27 Z1572 27),Z4688,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2355,(R (R Z6236 u16 16) u80 80),Z2355,Z2355⟩,⟨(R u57 Z3106 57),(R (R Z7196 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3300,(R (R (R Z7418 u16 16) u80 80) u85 85),(R u68 Z176 68)⟩,⟨Z1109,Z4256,Z1109,Z1109⟩,⟨(R u37 Z1875 37),Z5186,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2581,Z6884,Z2581,Z2581⟩⟩,⟨⟨Z486,Z3517,(R Z7498 u85 85),Z486⟩,⟨(R (R Z1253 u72 72) u120 120),Z4444,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z1998 101),Z5518,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2771,(R Z6984 u94 94),Z2771,Z2771⟩⟩,⟨⟨Z681,Z3743,Z7664,Z681⟩,⟨(R u91 Z1429 91),Z4590,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2259 108),(R Z5849 u120 120),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2940 121),(R Z7099 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z929,Z3885,Z929,Z929⟩,⟨(R Z1629 u16 16),Z4724,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2389,(R (R Z6312 u16 16) u80 80),Z2389,Z2389⟩,⟨Z3172,Z7235,Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3219,(R (R (R Z7296 u16 16) u80 80) u94 94),(R u65 Z20 65)⟩,⟨(R u91 Z982 91),Z4120,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,Z5088,Z1712,Z1712⟩,⟨Z2435,(R (R Z6340 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z293,Z3341,(R (R (R (R Z7440 u16 16) u52 52) u80 80) u94 94),Z293⟩,⟨Z1158,Z4320,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z5263,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2626,Z6922,Z2626,Z2626⟩⟩,⟨⟨(R u91 Z541 91),Z3593,(R Z7542 u52 52),(R u91 Z541 91)⟩,⟨(R Z1355 u94 94),Z4490,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u57 Z2080 57),Z5601,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2811,(R Z7023 u52 52),Z2811,Z2811⟩⟩,⟨⟨(R Z747 u16 16),Z3789,Z7733,(R Z747 u16 16)⟩,⟨Z1506,(R Z4636 u120 120),Z1506,Z1506⟩,⟨(R u37 Z2287 37),Z6062,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2977 121),Z7137,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3263,(R Z7343 u94 94),(R u1 Z40 1)⟩,⟨(R u68 Z1027 68),Z4164,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1812,Z5113,Z1812,Z1812⟩,⟨(R u108 Z2478 108),(R (R Z6434 u52 52) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z352,Z3417,(R (R Z7458 u16 16) u80 80),Z352⟩,⟨(R Z1196 u85 85),Z4368,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1933 101),(R Z5386 u120 120),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2688,(R (R Z6944 u16 16) u80 80),Z2688,Z2688⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3635,(R Z7589 u85 85),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1383 91),Z4526,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2148,(R Z5668 u120 120),Z2148,Z2148⟩,⟨(R Z2857 u120 120),Z7051,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u1 Z840 1),Z3830,Z7771,(R u1 Z840 1)⟩,⟨Z1524,Z4667,Z1524,Z1524⟩,⟨Z2330,Z6138,Z2330,Z2330⟩,⟨(R (R Z3073 u44 44) u52 52),Z7176,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z88,Z3279,(R (R Z7405 u16 16) u80 80),Z88⟩,⟨Z1097,Z4216,Z1097,Z1097⟩,⟨(R u68 Z1854 68),Z5162,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2561,Z6606,Z2561,Z2561⟩⟩,⟨⟨(R u65 Z450 65),Z3488,(R (R Z7481 u16 16) u80 80),(R u65 Z450 65)⟩,⟨(R u8 Z1217 8),Z4418,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u37 Z1970 37),Z5463,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2729 101),(R Z6966 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z660,Z3691,Z7643,Z660⟩,⟨(R u27 Z1401 27),Z4564,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2203 108),(R Z5749 u120 120),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2915 57),(R (R Z7079 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z910,Z3866,(R Z7808 u52 52),Z910⟩,⟨(R u91 Z1586 91),Z4698,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2371,(R (R Z6296 u16 16) u80 80),Z2371,Z2371⟩,⟨(R u121 Z3132 121),(R (R Z7200 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3309,(R (R (R Z7422 u16 16) u80 80) u85 85),(R (R u68 Z189 68) u72 72)⟩,⟨Z1113,Z4270,Z1113,Z1113⟩,⟨(R u37 Z1881 37),Z5190,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2585,Z6898,Z2585,Z2585⟩⟩,⟨⟨Z497,Z3524,Z7504,Z497⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4454 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u8 Z2021 8),Z5540,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2777,(R Z6991 u94 94),Z2777,Z2777⟩⟩,⟨⟨Z691,Z3749,Z7679,Z691⟩,⟨Z1455,Z4598,Z1455,Z1455⟩,⟨(R u108 Z2263 108),(R Z5869 u120 120),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2945 121),Z7108,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z933,Z4060,Z933,Z933⟩,⟨Z1641,Z4910,Z1641,Z1641⟩,⟨Z2403,(R (R Z6318 u16 16) u80 80),Z2403,Z2403⟩,⟨Z3180,(R (R Z7244 u52 52) u94 94),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3239,(R (R Z7301 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z1010 u4 4),Z4132,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1737,Z5093,Z1737,Z1737⟩,⟨Z2449,(R (R Z6348 u16 16) u80 80),Z2449,Z2449⟩⟩,⟨⟨(R Z297 u72 72),Z3376,(R (R Z7444 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1163,Z4336,Z1163,Z1163⟩,⟨Z1905,Z5301,Z1905,Z1905⟩,⟨Z2639,Z6930,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z550 91),Z3602,Z7554,(R u91 Z550 91)⟩,⟨(R u27 Z1363 27),(R Z4500 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2109 121),(R Z5613 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2827,Z7029,Z2827,Z2827⟩⟩,⟨⟨Z765,Z3813,Z7739,Z765⟩,⟨Z1510,Z4644,Z1510,Z1510⟩,⟨(R u37 Z2296 37),Z6078,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2981 121),Z7149,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3267,Z7371,(R u1 Z44 1)⟩,⟨(R u68 Z1032 68),(R Z4176 u120 120),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1817,Z5127,Z1817,Z1817⟩,⟨(R u121 Z2516 121),Z6454,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 Z369 8),Z3433,(R (R Z7463 u16 16) u80 80),(R u8 Z369 8)⟩,⟨(R Z1200 u85 85),Z4384,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1937 101),Z5430,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2695 u120 120),Z6949,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z618,Z3642,(R Z7602 u85 85),Z618⟩,⟨(R u91 Z1388 91),Z4534,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2157 108),Z5691,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2867,(R Z7057 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z866 65),Z3837,Z7775,(R u65 Z866 65)⟩,⟨(R u27 Z1554 27),Z4671,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2342,Z6194,Z2342,Z2342⟩,⟨(R u108 Z3090 108),(R Z7184 u52 52),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3283,(R (R Z7409 u16 16) u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,Z4236,Z1101,Z1101⟩,⟨(R u108 Z1858 108),Z5171,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2568,(R Z6616 u52 52),Z2568,Z2568⟩⟩,⟨⟨Z472,Z3496,(R (R (R Z7485 u16 16) u52 52) u80 80),Z472⟩,⟨(R u8 Z1221 8),Z4428,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1974 37),Z5479,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2740 101),(R Z6970 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z669,Z3713,Z7649,Z669⟩,⟨(R u91 Z1421 91),(R Z4574 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2251 108),(R Z5764 u120 120),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2931 121),Z7083,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z916,Z3875,Z7815,Z916⟩,⟨(R u91 Z1596 91),Z4708,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2378,(R (R Z6302 u16 16) u80 80),Z2378,Z2378⟩,⟨(R u121 Z3142 121),Z7209,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),(R Z3314 u120 120),(R (R Z7426 u16 16) u80 80),(R (R u68 Z193 68) u72 72)⟩,⟨Z1134,Z4288,Z1134,Z1134⟩,⟨(R u37 Z1888 37),(R Z5204 u120 120),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2589,Z6905,Z2589,Z2589⟩⟩,⟨⟨Z504,Z3540,(R Z7512 u94 94),Z504⟩,⟨Z1318,Z4462,Z1318,Z1318⟩,⟨(R u8 Z2031 8),(R Z5568 u120 120),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2786,Z6996,Z2786,Z2786⟩⟩,⟨⟨Z715,Z3759,(R Z7688 u94 94),Z715⟩,⟨Z1473,(R Z4606 u120 120),Z1473,Z1473⟩,⟨(R u108 Z2267 108),Z6030,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2949 57),Z7115,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4078,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5059,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2412,(R (R Z6326 u16 16) u80 80),Z2412,Z2412⟩,⟨Z3192,Z7260,Z3192,Z3192⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40423 ok40423)
