import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s20830 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144019867797536832) (lf 155655) (lf 155655)) (node (lf 417811) (lf 846761396367867930) (lf 417811) (lf 417811)) (lf 16711852185) (lf 70927023743041)) (node (node (lf 46732801187861) (lf 774704905331245084) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393243) (lf 13288996934) (lf 138001394393243) (lf 138001394393243)) (lf 9003074085041038983332) (lf 3178821)) (node (node (lf 10671579279) (lf 1026930673720262728) (lf 10671579279) (lf 10671579279)) (lf 1581121) (lf 68727060930605) (lf 3416479)) (node (node (lf 128104984289445) (lf 16577822828) (lf 128104984289445) (lf 128104984289445)) (lf 876635) (lf 16712114389) (lf 1116999921246863400))) (node (node (node (lf 1335435) (lf 116561319690324) (lf 1335435) (lf 1335435)) (node (lf 6936804533563976614036) (lf 96768029442084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16846119067) (lf 3178761)) (node (node (lf 5838725143) (lf 9371846796239801221150) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860061) (lf 129754989428796) (lf 68723570860061) (lf 68723570860061)) (lf 62129454243941) (lf 3293515)) (node (node (lf 2885984291) (lf 9372081032898448162936) (lf 2885984291) (lf 2885984291)) (lf 581699) (lf 1135037413930401964) (lf 1116976279800709144)) (node (node (lf 1417261) (lf 84671925551130) (lf 1417261) (lf 1417261)) (lf 7315628109) (lf 113643749955258445950943288) (lf 1144008872681259052))) (node (node (node (lf 2751668231) (lf 1135032463510175844) (lf 2751668231) (lf 2751668231)) (node (lf 2023615) (lf 11006623780) (lf 2023615) (lf 2023615)) (lf 6913040483) (lf 3293467)) (node (node (lf 32437673631771) (lf 7084387488397454164012) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021045) (lf 1062957271447470148) (lf 139100906021045) (lf 139100906021045)) (lf 66528037642281) (lf 3211615)) (node (node (lf 125905692565667) (lf 135802839924778) (lf 125905692565667) (lf 125905692565667)) (lf 8412670170696942895236) (lf 139654017663150) (lf 954870333855924252)) (node (node (lf 129754989985965) (lf 1163392) (lf 129754989985965) (lf 129754989985965)) (lf 64327672045637) (lf 16846250171) (lf 1035926879670681652))) (node (node (node (lf 1812111379) (lf 1144050654123114616) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 1062957271447273514) (lf 12416622745) (lf 12416622745)) (lf 130307766132963) (lf 3375413)) (node (node (lf 1946378261) (lf 9371846811632964010042) (lf 1946378261) (lf 1946378261)) (node (lf 9298023808193998979228) (lf 15838576734) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1117020816129196200) (lf 3482023)) (node (node (lf 1368103) (lf 1112497972765573188) (lf 1368103) (lf 1368103)) (lf 4899528773) (lf 2056403) (lf 107212987826206)) (node (node (lf 1071961176731410574) (lf 882786896999645204) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14430036119) (lf 139105000128700) (lf 1144021520219095098)))) (node (node (node (node (lf 548899) (lf 1035937878545055816) (lf 548899) (lf 548899)) (node (lf 1466515) (lf 103364428267546) (lf 1466515) (lf 1466515)) (lf 16711753881) (lf 70926621089857)) (node (node (lf 99516339626131) (lf 9150395794262824747036) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126003273486450842) (lf 15839133804) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 131407277777123) (lf 3293509)) (node (node (lf 87421577519247) (lf 9150620998433449492552) (lf 87421577519247) (lf 87421577519247)) (lf 1441222253865320508) (lf 110016382146554406048989228) (lf 878288798956634136)) (node (node (lf 8560118009301034123428) (lf 2023552) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1925325) (lf 16980549813) (lf 1144021519011135528))) (node (node (node (lf 1597603) (lf 1144030862913814612) (lf 1597603) (lf 1597603)) (node (lf 9002857884217955877012) (lf 1062939679261016100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 68725718605853) (lf 3260685)) (node (node (lf 14429708439) (lf 7822320299542938452008) (lf 14429708439) (lf 14429708439)) (node (lf 35738221912093) (lf 891820484533469252) (lf 35738221912093) (lf 35738221912093)) (lf 66528037642343) (lf 3490133)) (node (node (lf 1351717) (lf 16577052800) (lf 1351717) (lf 1351717)) (lf 1630403) (lf 69826572574823) (lf 1143997877564981272)) (node (node (lf 4094009387) (lf 130851414065194) (lf 4094009387) (lf 4094009387)) (lf 6375989319) (lf 16712114409) (lf 1035923581135798318))) (node (node (node (lf 4899282969) (lf 1117019164512288870) (lf 4899282969) (lf 4899282969)) (node (lf 1515577) (lf 11006902308) (lf 1515577) (lf 1515577)) (lf 8634112179769926238370) (lf 3227941)) (node (node (lf 10404224882845128286226) (lf 8486457131592242069548) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557138589) (lf 13288308806) (lf 106115557138589) (lf 106115557138589)) (lf 108807751488355205353373736) (lf 3375461)) (node (node (lf 125905692598437) (lf 2023466) (lf 125905692598437) (lf 125905692598437)) (lf 56630687899719) (lf 70926084202605) (lf 107212853608476)) (node (node (lf 61026049810471) (lf 84672327663636) (lf 61026049810471) (lf 61026049810471)) (lf 14295916741) (lf 68727732019293) (lf 1116999922052169780))) (node (node (node (lf 10403094675) (lf 9150449835259330035736) (lf 10403094675) (lf 10403094675)) (node (lf 12416524441) (lf 770090) (lf 12416524441) (lf 12416524441)) (lf 130307766132933) (lf 3359031)) (node (node (lf 6241361947) (lf 1026926275673751616) (lf 6241361947) (lf 6241361947)) (node (lf 4362592287) (lf 130857453863016) (lf 4362592287) (lf 4362592287)) (lf 7315742763) (lf 3506547)) (node (node (lf 11745435815) (lf 1112516664463523908) (lf 11745435815) (lf 11745435815)) (lf 128106595147973) (lf 9224480056518695862450) (lf 878296496611885096)) (node (node (lf 106114751783081) (lf 108861583835156) (lf 106114751783081) (lf 106114751783081)) (lf 16711868629) (lf 2089087) (lf 954870336271843392)))) (node (node (node (node (lf 1204357) (lf 1117002671837872200) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337364) (lf 108861986488346) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241869907) (lf 3260675)) (node (node (lf 7822122132367603810436) (lf 864776897878818844) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738222026797) (lf 107764756545596) (lf 35738222026797) (lf 35738222026797)) (lf 131407143526567) (lf 3227975)) (node (node (lf 12953313433) (lf 1144024264971518024) (lf 12953313433) (lf 12953313433)) (lf 12953575601) (lf 139104127639781) (lf 878304192119652376)) (node (node (lf 1044936280432255140) (lf 882786900355088404) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 1925339) (lf 1040503) (lf 864785690951942188))) (node (node (node (lf 13221798021) (lf 1117010368419266646) (lf 13221798021) (lf 13221798021)) (node (lf 1564857) (lf 1062946280089419812) (lf 1564857) (lf 1564857)) (lf 12839352759550854397980) (lf 3227925)) (node (node (lf 1677910037) (lf 9371846801737359360040) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 8781541999571487998020) (lf 68723570810925) (lf 68723570810925)) (lf 66527500754985) (lf 3539287)) (node (node (lf 55528894341157) (lf 12013748250) (lf 55528894341157) (lf 55528894341157)) (lf 55531042054213) (lf 110621361578709332567834702) (lf 878300893853155356)) (node (node (lf 7315234853) (lf 13154500676) (lf 7315234853) (lf 7315234853)) (lf 5839167571) (lf 8389615675) (lf 1116999921649516590))) (node (node (node (lf 368669) (lf 136348770959472) (lf 368669) (lf 368669)) (node (lf 8120639541) (lf 1441834) (lf 8120639541) (lf 8120639541)) (lf 55531981545509) (lf 3457321)) (node (node (lf 102815008792731) (lf 9371846805035894243374) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996946589) (lf 130855172161606) (lf 103915996946589) (lf 103915996946589)) (lf 136904835915945) (lf 3309933)) (node (node (lf 125905692565637) (lf 1441843) (lf 125905692565637) (lf 125905692565637)) (lf 98531217821732469624815622) (lf 2023669) (lf 1144000076588236828)) (node (node (lf 105015240155279) (lf 882786895388819476) (lf 105015240155279) (lf 105015240155279)) (lf 14295802005) (lf 70926889361469) (lf 864793392365174842))) (node (node (node (lf 14161240211) (lf 8412471988117571960860) (lf 14161240211) (lf 14161240211)) (node (lf 33539064422427) (lf 1048618) (lf 33539064422427) (lf 33539064422427)) (lf 134706081079493) (lf 3359035)) (node (node (lf 6241624093) (lf 1144019866925006912) (lf 6241624093) (lf 6241624093)) (node (lf 12953575599) (lf 15972958318) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 3408249)) (node (node (lf 15503581351) (lf 16577511494) (lf 15503581351) (lf 15503581351)) (lf 647245) (lf 8121131093) (lf 878307491728326696)) (node (node (lf 97318457409704) (lf 9932881940) (lf 97318457409704) (lf 97318457409704)) (lf 1761433) (lf 1148555360443678910) (lf 1026927930309902400)))) (node (node (node (node (lf 1204359) (lf 963886877818667092) (lf 1204359) (lf 1204359)) (node (lf 101716973625493) (lf 127553684439066) (lf 101716973625493) (lf 101716973625493)) (lf 6376087579) (lf 3416479)) (node (node (lf 7822230220957885309060) (lf 1026906484464451612) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33539064504349) (lf 108864268189756) (lf 33539064504349) (lf 33539064504349)) (lf 9076843046387410583718) (lf 3162443)) (node (node (lf 1286297) (lf 1117019159479058534) (lf 1286297) (lf 1286297)) (lf 12953526449) (lf 139104127393965) (lf 900827138058944536)) (node (node (lf 10994520702001000833058) (lf 96767359172634) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1679437) (lf 2089207) (lf 94567329038380))) (node (node (node (lf 11208351879) (lf 125353654616164) (lf 11208351879) (lf 11208351879)) (node (lf 1564851) (lf 882795693092667428) (lf 1564851) (lf 1564851)) (lf 69825364418591) (lf 3162395)) (node (node (lf 12416393365) (lf 1116985074618597416) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187765) (lf 129755526299716) (lf 106115557187765) (lf 106115557187765)) (lf 62129454227497) (lf 3277149)) (node (node (lf 10773348927599370633253) (lf 1112496871106445348) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 11953940565911115702338) (lf 131407411994799) (lf 878307490923020316)) (node (node (lf 130304007577765) (lf 1163358) (lf 130304007577765) (lf 130304007577765)) (lf 14698569875) (lf 16980599003) (lf 864790093830291508))) (node (node (node (lf 95667109314694) (lf 139646433361987) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120639529) (lf 12616957994) (lf 8120639529) (lf 8120639529)) (lf 57731139018789) (lf 3309867)) (node (node (lf 8043618172539944263818) (lf 8412616116499787612212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084401006900703232156) (lf 15838576732) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136904835670185) (lf 3260783)) (node (node (lf 8412490009117514285188) (lf 12616958003) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1035937878814244998) (lf 2007219) (lf 878296495940796446)) (node (node (lf 131404458745999) (lf 103364025614356) (lf 131404458745999) (lf 131404458745999)) (lf 52232641470535) (lf 139105067180221) (lf 1116994971498381370))) (node (node (node (lf 46732801122323) (lf 6641602571436743295004) (lf 46732801122323) (lf 46732801122323)) (node (lf 67623924883483) (lf 107763951435844) (lf 67623924883483) (lf 67623924883483)) (lf 9003074085041039229092) (lf 3408193)) (node (node (lf 103364630364308) (lf 8486457146985404858440) (lf 103364630364308) (lf 103364630364308)) (lf 17114325179) (lf 16846282987) (lf 3506553)) (node (node (lf 10920940896786378440740) (lf 2023518) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 745551) (lf 7852564533) (lf 1035935127954047016)) (node (node (lf 1466419) (lf 9933160468) (lf 1466419) (lf 1466419)) (lf 2040021) (lf 70927023841393) (lf 107215269527616))))) (node (node (node (node (node (lf 286727) (lf 1144021520621748288) (lf 286727) (lf 286727)) (node (lf 1482931) (lf 10335109146) (lf 1482931) (lf 1482931)) (lf 2040009) (lf 70926889590897)) (node (node (lf 10182836931263069331474) (lf 9297933718055750565916) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 855787295844221082) (lf 1441884) (lf 855787295844221082) (lf 855787295844221082)) (lf 1892455) (lf 3195205)) (node (node (lf 12819095707) (lf 9150611991234194735176) (lf 12819095707) (lf 12819095707)) (lf 1441187619047702584) (lf 68726792429613) (lf 3539325)) (node (node (lf 128105521160357) (lf 15973376110) (lf 128105521160357) (lf 128105521160357)) (lf 12175328519692063703106) (lf 16712114357) (lf 1134999474403246120))) (node (node (node (lf 1597579) (lf 1117009265149542484) (lf 1597579) (lf 1597579)) (node (lf 9002857885867424759972) (lf 846766893926006820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 137453652033690) (lf 3178765)) (node (node (lf 10671562903) (lf 1144001175227334686) (lf 10671562903) (lf 10671562903)) (node (lf 35738221977645) (lf 130854501072956) (lf 35738221977645) (lf 35738221977645)) (lf 66527500755045) (lf 3342667)) (node (node (lf 2886000675) (lf 1466487) (lf 2886000675) (lf 2886000675)) (lf 680003) (lf 9298226494919463764140) (lf 1116999920173121560)) (node (node (lf 33538124898341) (lf 96768030261284) (lf 33538124898341) (lf 33538124898341)) (lf 761933) (lf 13872528070710259515448) (lf 1144021519279570988))) (node (node (node (lf 335897) (lf 1144039659006836836) (lf 335897) (lf 335897)) (node (lf 1368215) (lf 127554355527716) (lf 1368215) (lf 1368215)) (lf 15504023779) (lf 3326235)) (node (node (lf 32437539397651) (lf 9297996777246626889772) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399599773) (lf 1044942872669569092) (lf 103916399599773) (lf 103916399599773)) (lf 62129453998121) (lf 3277151)) (node (node (lf 125906229436579) (lf 417834) (lf 125906229436579) (lf 125906229436579)) (lf 8412670172895966150788) (lf 139654017630382) (lf 963856091493089308)) (node (node (lf 129754989961380) (lf 6936669407425293664276) (lf 129754989961380) (lf 129754989961380)) (lf 51132995510293) (lf 16846119099) (lf 98965375549492))) (node (node (node (lf 1812127763) (lf 1144050657881211000) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 1071964470836232234) (lf 16711622837) (lf 16711622837)) (lf 130307497681093) (lf 3391797)) (node (node (lf 33537051025429) (lf 1144016568390123578) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 15972810846) (lf 1564735) (lf 1564735)) (lf 1117020815994978472) (lf 3359091)) (node (node (lf 3154452519) (lf 13154803780) (lf 3154452519) (lf 3154452519)) (lf 7047028807) (lf 2056371) (lf 1116999920575774750)) (node (node (lf 1071961176664227982) (lf 8560172037099036901396) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 118211661586583) (lf 139105000063164) (lf 900825487919087680)))) (node (node (node (node (lf 1161964990027153414) (lf 109960491827272) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1482805) (lf 846761398515499034) (lf 1482805) (lf 1482805)) (lf 1117010369560772760) (lf 3162371)) (node (node (lf 99516339658901) (lf 9297969746852769595420) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004372998078618) (lf 15973351534) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131407277777095) (lf 3342661)) (node (node (lf 855771350710796430) (lf 9371981927318366765128) (lf 855771350710796430) (lf 855771350710796430)) (lf 1441222253865320504) (lf 110016824881924623630434348) (lf 756688309610414104)) (node (node (lf 1044931881915957412) (lf 127555362357352) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1679499) (lf 16443547829) (lf 878300894926897196))) (node (node (node (lf 7158066364012550996100) (lf 1144030866671910996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516153) (lf 1071946878649974820) (lf 516153) (lf 516153)) (lf 68725718556749) (lf 3293453)) (node (node (lf 14429642887) (lf 8486403086197690269736) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 891820484667686980) (lf 68723839311917) (lf 68723839311917)) (lf 62129454243913) (lf 3359063)) (node (node (lf 29140078370853) (lf 12013699092) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 62129856897071) (lf 1144021517937393688)) (node (node (lf 59927477723179) (lf 1441934) (lf 59927477723179) (lf 59927477723179)) (lf 7449731143) (lf 16712114361) (lf 1035935128356700206))) (node (node (node (lf 1188989886728962054) (lf 1135033563021803622) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 4362543157) (lf 1044925282094219300) (lf 4362543157) (lf 4362543157)) (lf 1876069) (lf 3309861)) (node (node (lf 10404368998033204142098) (lf 1026915280557473836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472885) (lf 13288325190) (lf 139101174472885) (lf 139101174472885)) (lf 136904835916005) (lf 3309929)) (node (node (lf 125906229469349) (lf 12013535274) (lf 125906229469349) (lf 125906229469349)) (lf 47833655336967) (lf 70926084202601) (lf 1116978478823964700)) (node (node (lf 1360147564766552102) (lf 693635712649740308) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 14295916693) (lf 70926889558109) (lf 1135014320561684532))) (node (node (node (lf 14161191059) (lf 8412616101106624823320) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 15570108458) (lf 16711622825) (lf 16711622825)) (lf 130307766132901) (lf 3408183)) (node (node (lf 51131384569883) (lf 9371972915721065496640) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 15570305128) (lf 8523341883) (lf 8523341883)) (lf 7449960547) (lf 3539315)) (node (node (lf 15503532199) (lf 1112519962998456388) (lf 15503532199) (lf 15503532199)) (lf 15638012103) (lf 2007157) (lf 878300894658461736)) (node (node (lf 106114751766697) (lf 891794096254402580) (lf 106114751766697) (lf 106114751766697)) (lf 14430150809) (lf 70927023726687) (lf 963875882702389312)))) (node (node (node (node (lf 1335429) (lf 1135017070347386952) (lf 1335429) (lf 1335429)) (node (lf 93091568007182266614972436) (lf 8781541976481743814682) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 6241869851) (lf 3293443)) (node (node (lf 7822230220957885309074) (lf 9298023790048298139676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738222026781) (lf 882808887232200764) (lf 35738222026781) (lf 35738222026781)) (lf 131407143297191) (lf 3260743)) (node (node (lf 1302681) (lf 9372062992111659581512) (lf 1302681) (lf 1302681)) (lf 106115557171377) (lf 139104127590605) (lf 864774700667502616)) (node (node (lf 32438747504683) (lf 9933275156) (lf 32438747504683) (lf 32438747504683)) (lf 1794187) (lf 974951) (lf 878307491996762156))) (node (node (node (lf 107763146588293) (lf 1135024766928781398) (lf 107763146588293) (lf 107763146588293)) (node (lf 1515687) (lf 103365099356196) (lf 1515687) (lf 1515687)) (lf 12839492372788972978204) (lf 3277077)) (node (node (lf 1261038683667218452) (lf 1026913081534218280) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570810909) (lf 13154091076) (lf 68723570810909) (lf 68723570810909)) (lf 57731273269289) (lf 3178845)) (node (node (lf 10773132750418941878306) (lf 16577151002) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 97926681115943860034904130) (lf 110620845065368920025317422) (lf 837755301926486044)) (node (node (lf 7315365933) (lf 1044942875219787844) (lf 7315365933) (lf 7315365933)) (lf 14698586323) (lf 8523833403) (lf 1135014320159031342))) (node (node (node (lf 630829) (lf 136352529055856) (lf 630829) (lf 630829)) (node (lf 4362543145) (lf 11811913770) (lf 4362543145) (lf 4362543145)) (lf 59930430971973) (lf 3162411)) (node (node (lf 102815008776339) (lf 7084387492795500675124) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905971885) (lf 13288603718) (lf 139100905971885) (lf 139100905971885)) (lf 128108608430249) (lf 3342701)) (node (node (lf 125906229436549) (lf 1466544) (lf 125906229436549) (lf 125906229436549)) (lf 127007083520135) (lf 2056437) (lf 1144000075715338268)) (node (node (lf 131404458762415) (lf 9932455956) (lf 131404458762415) (lf 131404458762415)) (lf 134704470204565) (lf 68727329366109) (lf 878307492936286266))) (node (node (node (lf 7748434236364146507923) (lf 8486258964412544385052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67624059232299) (lf 130850474541098) (lf 67624059232299) (lf 67624059232299)) (lf 134706081079461) (lf 3522875)) (node (node (lf 10537361557) (lf 9298276011418640646208) (lf 10537361557) (lf 10537361557)) (node (lf 17114341567) (lf 8781713156148537688168) (lf 17114341567) (lf 17114341567)) (lf 15906726115) (lf 3424633)) (node (node (lf 8486285992611741450374) (lf 1466460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 630851) (lf 8121131061) (lf 900812293779554344)) (node (node (lf 105564995961004) (lf 127553281785876) (lf 105564995961004) (lf 105564995961004)) (lf 14430052505) (lf 140204511772862) (lf 1035933476740448320)))) (node (node (node (node (lf 1335431) (lf 1026937272601968724) (lf 1335431) (lf 1335431)) (node (lf 103915996881045) (lf 129752707727386) (lf 103915996881045) (lf 103915996881045)) (lf 6107586587) (lf 3514795)) (node (node (lf 2080579607) (lf 9150611967044938924060) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860085) (lf 12617220156) (lf 68723570860085) (lf 68723570860085)) (lf 9076870068535266164902) (lf 3195211)) (node (node (lf 1581213) (lf 1135043453861691504) (lf 1581213) (lf 1581213)) (lf 869299194305118384) (lf 1135037413930598604) (lf 1035911486507892760)) (node (node (lf 10994736874783114616866) (lf 846761401870942234) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6241755205) (lf 2023655) (lf 107213927350316))) (node (node (node (lf 13355835527) (lf 125357412712548) (lf 13355835527) (lf 13355835527)) (node (lf 1466535) (lf 8707745998485074772004) (lf 1466535) (lf 1466535)) (lf 12913288357382577635406) (lf 3195163)) (node (node (lf 1253525) (lf 6862999537914772619308) (lf 1253525) (lf 1253525)) (node (lf 106115557187757) (lf 130855037943876) (lf 106115557187757) (lf 106115557187757)) (lf 66527500738601) (lf 3293533)) (node (node (lf 95119098552483) (lf 12013830180) (lf 95119098552483) (lf 95119098552483)) (lf 8412670172896167502018) (lf 140203773452463) (lf 900805696709787676)) (node (node (lf 130304812916909) (lf 15570419816) (lf 130304812916909) (lf 130304812916909)) (lf 8043744303020015894674) (lf 16980598971) (lf 878307492533633076))) (node (node (node (lf 95668115988618) (lf 139651063988336) (lf 95668115988618) (lf 95668115988618)) (node (lf 8120639513) (lf 1071960072789655594) (lf 8120639513) (lf 8120639513)) (lf 64328745918533) (lf 3326251)) (node (node (lf 8043618171440365453450) (lf 9371846808334429126708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697964) (lf 15972810844) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1117020816129425608) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 12617932860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1035945575395639430) (lf 2056439) (lf 864777999202385950)) (node (node (lf 855780697969049742) (lf 846758099980615700) (lf 855780697969049742) (lf 855780697969049742)) (lf 12618104422856248672278) (lf 139104664527037) (lf 1116999922454822970))) (node (node (node (lf 29139004497941) (lf 6862963500321660567580) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 1044942877501489220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8707908163813707907236) (lf 3440961)) (node (node (lf 1302559) (lf 954873079682203720) (lf 1302559) (lf 1302559)) (lf 12819226783) (lf 1941613) (lf 3539321)) (node (node (lf 97318121824421) (lf 15570722920) (lf 97318121824421) (lf 97318121824421)) (lf 876623) (lf 7852433461) (lf 92368305782824)) (node (node (lf 434227) (lf 81372451143700) (lf 434227) (lf 434227)) (lf 1745049) (lf 70927023841345) (lf 1116998270033264704))))) (node (node (node (node (node (lf 286739) (lf 954873081494143048) (lf 286739) (lf 286739)) (node (lf 1532083) (lf 11812421658) (lf 1532083) (lf 1532083)) (lf 1646745) (lf 70926889590849)) (node (node (lf 10182981059645553156114) (lf 6862999529118679597084) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1126004373065261234) (lf 1441886) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 61029942616135) (lf 3227973)) (node (node (lf 10671546511) (lf 9371972920119112007752) (lf 10671546511) (lf 10671546511)) (lf 11806492703664705601592) (lf 110016824881924623630630988) (lf 3383707)) (node (node (lf 128105521225897) (lf 16577839214) (lf 128105521225897) (lf 128105521225897)) (lf 1679555) (lf 16980549861) (lf 1135014319756378152))) (node (node (node (lf 1335443) (lf 1117009268907638868) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759956) (lf 882795691481841700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 68725718605909) (lf 3195149)) (node (node (lf 14429642899) (lf 6862963506918730334248) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 12617515068) (lf 35738221977629) (lf 35738221977629)) (lf 57731273498697) (lf 3375445)) (node (node (lf 11208532131) (lf 1466510) (lf 11208532131) (lf 11208532131)) (lf 811075) (lf 1135037413527748780) (lf 1134990678310223896)) (node (node (lf 3020251173) (lf 11007016996) (lf 3020251173) (lf 3020251173)) (lf 893005) (lf 13872496543863466164280) (lf 864786795295408174))) (node (node (node (lf 598041) (lf 1144039662764933220) (lf 598041) (lf 598041)) (node (lf 2023591) (lf 129753378816036) (lf 2023591) (lf 2023591)) (lf 15772475619) (lf 3178789)) (node (node (lf 32437673615379) (lf 9298023798844391161900) (lf 32437673615379) (lf 32437673615379)) (node (lf 139100906021037) (lf 8707908145663846449220) (lf 139100906021037) (lf 139100906021037)) (lf 66527500509225) (lf 3318163)) (node (node (lf 99517413531813) (lf 1466410) (lf 99517413531813) (lf 99517413531813)) (lf 1630279) (lf 1144045712696983726) (lf 1026906486276390940)) (node (node (lf 1062952877965025444) (lf 7231817312605183361044) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 12544308438262509879316) (lf 9372081034554964132026) (lf 107214464221236))) (node (node (node (lf 5570256915) (lf 1144052856904466556) (lf 5570256915) (lf 5570256915)) (node (lf 12953526441) (lf 13288128554) (lf 12953526441) (lf 12953526441)) (lf 130307497681061) (lf 3473717)) (node (node (lf 51129237069845) (lf 8412616123096857378880) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592315) (lf 1048670) (lf 4362592315) (lf 4362592315)) (lf 1925227) (lf 3391859)) (node (node (lf 6912548903) (lf 16577495108) (lf 6912548903) (lf 6912548903)) (lf 7047028805) (lf 1859795) (lf 1135014319085289502)) (node (node (lf 97318524526761) (lf 8707745989688981749780) (lf 97318524526761) (lf 97318524526761)) (lf 1108003719927611542) (lf 1139548161054703804) (lf 900827140743299136)))) (node (node (node (node (lf 1106053) (lf 109964249923656) (lf 1106053) (lf 1106053)) (node (lf 33538661720085) (lf 107762474844186) (lf 33538661720085) (lf 33538661720085)) (lf 1794139) (lf 3195139)) (node (node (lf 117110136348821) (lf 7084387479601361141788) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 1441920) (lf 1548349) (lf 1548349)) (lf 131407277777063) (lf 3162439)) (node (node (lf 12953313437) (lf 1117002666804641864) (lf 12953313437) (lf 12953313437)) (lf 1441222253865304120) (lf 110016824868412175078228012) (lf 878294296514854936)) (node (node (lf 1044936279962468516) (lf 135805256335464) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1794243) (lf 16443416757) (lf 878304193461829676))) (node (node (node (lf 11074183301) (lf 117660831318102) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123072213014) (lf 90168543756324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 68725718556701) (lf 3326221)) (node (node (lf 7895918115861830975622) (lf 900812291967615016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311901) (lf 8560181070686570725444) (lf 68723839311901) (lf 68723839311901)) (lf 62129454243881) (lf 3408215)) (node (node (lf 55528357437477) (lf 16577101844) (lf 55528357437477) (lf 55528357437477)) (lf 1859779) (lf 69826572574767) (lf 756690503801831452)) (node (node (lf 7315234859) (lf 130853696028782) (lf 7315234859) (lf 7315234859)) (lf 7449862223) (lf 16712016057) (lf 95666840666158))) (node (node (node (lf 1171595) (lf 1144040758518464614) (lf 1171595) (lf 1171595)) (node (lf 3825639465) (lf 103365904662570) (lf 3825639465) (lf 3825639465)) (lf 57731139264549) (lf 3326245)) (node (node (lf 10404369013426501156891) (lf 1144008871808729132) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557073053) (lf 127556637229126) (lf 106115557073053) (lf 106115557073053)) (lf 128108608659625) (lf 3178861)) (node (node (lf 125905424130181) (lf 16576938026) (lf 125905424130181) (lf 125905424130181)) (lf 98530627489893313900199942) (lf 70926084186217) (lf 1116999920441557020)) (node (node (lf 97318524477583) (lf 7231862348601457147924) (lf 97318524477583) (lf 97318524477583)) (lf 117112149942421) (lf 70926889492573) (lf 1144013270727770164))) (node (node (node (lf 10403111059) (lf 9371846792941266337816) (lf 10403111059) (lf 10403111059)) (node (lf 9150449853405299277976) (lf 15838576682) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 134705812644005) (lf 3424567)) (node (node (lf 4093878293) (lf 1116998268758130752) (lf 4093878293) (lf 4093878293)) (node (lf 4228243487) (lf 130857722298476) (lf 4228243487) (lf 4228243487)) (lf 8255299691) (lf 3252619)) (node (node (lf 11745419427) (lf 13289021510) (lf 11745419427) (lf 11745419427)) (lf 15638012101) (lf 8389599349) (lf 878304193193394216)) (node (node (lf 864788446912544936) (lf 8781541973183208931348) (lf 864788446912544936) (lf 864788446912544936)) (lf 1761481) (lf 140204578824383) (lf 963877535526600768)))) (node (node (node (node (lf 1597573) (lf 1144024265844047944) (lf 1597573) (lf 1597573)) (node (lf 103916265447589) (lf 10335518746) (lf 103916265447589) (lf 103916265447589)) (lf 6376087635) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 8412616103305648078876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723839311931) (lf 8560172059089269456956) (lf 68723839311931) (lf 68723839311931)) (lf 9076870068535266394310) (lf 3293511)) (node (node (lf 1581215) (lf 9372081006510169096264) (lf 1581215) (lf 1581215)) (lf 12953559225) (lf 139104127590573) (lf 878307490654584856)) (node (node (lf 32438613270563) (lf 81373390667796) (lf 32438613270563) (lf 32438613270563)) (lf 1925259) (lf 974935) (lf 900827139401121836))) (node (node (node (lf 581639) (lf 1144031962425442390) (lf 581639) (lf 581639)) (node (lf 1515671) (lf 8781496945983028166692) (lf 1515671) (lf 1515671)) (lf 105181121517887267174711324) (lf 3408153)) (node (node (lf 10268893333) (lf 1035920280788975656) (lf 10268893333) (lf 10268893333)) (node (lf 68723570745373) (lf 13154107460) (lf 68723570745373) (lf 68723570745373)) (lf 66528037642341) (lf 3195229)) (node (node (lf 10773348923201055662114) (lf 98417296883748) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 11953868503918762827842) (lf 110621361578709332567638062) (lf 878304192388087836)) (node (node (lf 11068532865973856059428) (lf 13288718406) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14698602707) (lf 17114833147) (lf 1144009972192886830))) (node (node (node (lf 147339658756124) (lf 138551552344176) (lf 147339658756124) (lf 147339658756124)) (node (lf 4362543129) (lf 129754184122410) (lf 4362543129) (lf 4362543129)) (lf 59930430971941) (lf 3195179)) (node (node (lf 6862900449933387776138) (lf 9297996781644673400884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905971869) (lf 770140) (lf 139100905971869) (lf 139100905971869)) (lf 136904835899593) (lf 3162479)) (node (node (lf 6641602578041397330052) (lf 1441911) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1035945575462789314) (lf 2007267) (lf 1144021518205829148)) (node (node (lf 131403519221903) (lf 882802293920530452) (lf 131403519221903) (lf 131403519221903)) (lf 1098995421161226388) (lf 68726792364093) (lf 102263910432826))) (node (node (node (lf 1220629) (lf 756690506821730332) (lf 1220629) (lf 1220629)) (node (lf 67624059232283) (lf 12617908284) (lf 67624059232283) (lf 67624059232283)) (lf 130307497435301) (lf 3277117)) (node (node (lf 12684861595) (lf 9372062987713613070400) (lf 12684861595) (lf 12684861595)) (lf 12819325103) (lf 16846266603) (lf 3449251)) (node (node (lf 1384489) (lf 2023516) (lf 1384489) (lf 1384489)) (lf 745549) (lf 8389566549) (lf 900827139132686376)) (node (node (lf 105564995961000) (lf 129752305074196) (lf 105564995961000) (lf 105564995961000)) (lf 16711868569) (lf 140204243271870) (lf 1035935129564659776)))) (node (node (node (node (lf 1597575) (lf 1035944471856726100) (lf 1597575) (lf 1597575)) (node (lf 134702859460773) (lf 130852219371546) (lf 134702859460773) (lf 134702859460773)) (lf 8255135771) (lf 3547567)) (node (node (lf 5838675991) (lf 1116978477548830748) (lf 5838675991) (lf 5838675991)) (node (lf 33539064438813) (lf 12617236540) (lf 33539064438813) (lf 33539064438813)) (lf 9076870067985174806694) (lf 3244363)) (node (node (lf 1581209) (lf 1144050653250650224) (lf 1581209) (lf 1581209)) (lf 1597507) (lf 1135037413930598572) (lf 83572212760600)) (node (node (lf 10994736881380318609451) (lf 882790198889971738) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7315497029) (lf 2023639) (lf 1116999921515298860))) (node (node (node (lf 13355901063) (lf 1117018061242564708) (lf 13355901063) (lf 13355901063)) (node (lf 1564839) (lf 108862657576996) (lf 1564839) (lf 1564839)) (lf 12913148743045081579550) (lf 3244315)) (node (node (lf 1515673) (lf 7084360466799689891884) (lf 1515673) (lf 1515673)) (node (lf 139101174472891) (lf 13154385988) (lf 139101174472891) (lf 139101174472891)) (lf 57731139051561) (lf 3342685)) (node (node (lf 99517145063587) (lf 16577232932) (lf 99517145063587) (lf 99517145063587)) (lf 7822338331541218279556) (lf 139654017663206) (lf 900805692213452828)) (node (node (lf 130304812884133) (lf 15838855276) (lf 130304812884133) (lf 130304812884133)) (lf 1744981) (lf 17114816731) (lf 900827139937992756))) (node (node (node (lf 783713206178758790) (lf 1135043454868357240) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526453) (lf 13153894442) (lf 12953526453) (lf 12953526453)) (lf 59930162274341) (lf 3457325)) (node (node (lf 8043618172539877081226) (lf 9298023806540972556346) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808194401632412) (lf 1048668) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117020816129425576) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 12617441340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1646665) (lf 2023603) (lf 878307491057238046)) (node (node (lf 1071961176731410598) (lf 7305793440084505690132) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12618104419007622332438) (lf 139105000128748) (lf 1135014320964337722))) (node (node (node (lf 46731190542357) (lf 7084324429206577840156) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 1062957276011003972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9003056068993060733092) (lf 3522881)) (node (node (lf 52228882915351) (lf 9371900862525073948744) (lf 52228882915351) (lf 52228882915351)) (lf 17114325167) (lf 68727060930661) (lf 3187075)) (node (node (lf 128104984289447) (lf 16577790056) (lf 128104984289447) (lf 128104984289447)) (lf 745539) (lf 16980582645) (lf 107213658914856)) (node (node (lf 483379) (lf 90170288537626) (lf 483379) (lf 483379)) (lf 16711852233) (lf 70927023808625) (lf 1116999922857476160))))) (node (node (node (node (node (lf 548883) (lf 1026930679290298440) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 7231970438291049119770) (lf 1466531) (lf 1466531)) (lf 2039961) (lf 70926889525313)) (node (node (lf 10182981059645553180693) (lf 7084360458003596869660) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 9224227824150620029082) (lf 15570698344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 61029808365639) (lf 3260741)) (node (node (lf 12819095695) (lf 1035937872975020104) (lf 12819095695) (lf 12819095695)) (lf 11806492703664705601592) (lf 110016824881924623630630956) (lf 878287699444989976)) (node (node (lf 828759099802173604) (lf 1466496) (lf 828759099802173604) (lf 828759099802173604)) (lf 1794253) (lf 16980549845) (lf 1144006673658003496))) (node (node (node (lf 1597587) (lf 1135023667417153620) (lf 1597587) (lf 1597587)) (node (lf 9002839869819446395028) (lf 11006197796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 51133398294557) (lf 3244301)) (node (node (lf 10671546503) (lf 7379472340983537303592) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311925) (lf 108864805060676) (lf 68723839311925) (lf 68723839311925)) (lf 57731273498665) (lf 3391829)) (node (node (lf 15235063971) (lf 2023566) (lf 15235063971) (lf 15235063971)) (lf 1614019) (lf 1957999) (lf 1135014318682636312)) (node (node (lf 59926403964965) (lf 1163306) (lf 59926403964965) (lf 59926403964965)) (lf 15906480325) (lf 13872528070710259417144) (lf 878307492130979886))) (node (node (node (lf 598057) (lf 126456924340326) (lf 598057) (lf 598057)) (node (lf 9076653869361316282518) (lf 130852890460196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15504007331) (lf 3195173)) (node (node (lf 50031738707987) (lf 9371846803936382615596) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557138605) (lf 8781695121958818873412) (lf 106115557138605) (lf 106115557138605)) (lf 108807456308923179341512744) (lf 3514795)) (node (node (lf 95119098552453) (lf 974890) (lf 95119098552453) (lf 95119098552453)) (lf 47834058006599) (lf 62129856946281) (lf 85771236016156)) (node (node (lf 1433647) (lf 7305604288900155785236) (lf 1433647) (lf 1433647)) (lf 12544308434414017740820) (lf 2072701) (lf 1116991672963498036))) (node (node (node (lf 10134659219) (lf 9371756720948718764056) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 753706) (lf 16711688377) (lf 16711688377)) (lf 134706081112293) (lf 3506485)) (node (node (lf 4093878299) (lf 9371846814931498893376) (lf 4093878299) (lf 4093878299)) (node (lf 4362592303) (lf 129757942218856) (lf 4362592303) (lf 4362592303)) (lf 7449976939) (lf 3473779)) (node (node (lf 6912598055) (lf 1044942877702815812) (lf 6912598055) (lf 6912598055)) (lf 13490512069) (lf 1859763) (lf 1144001176099864606)) (node (node (lf 106114751783085) (lf 8781532965983954173972) (lf 106114751783085) (lf 106114751783085)) (lf 1761493) (lf 139104597409980) (lf 954868683447631936)))) (node (node (node (node (lf 1138821) (lf 1117002668079775816) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337380) (lf 882790195534528538) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6376104027) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 9297996768450533867548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026805) (lf 1071984266475061352) (lf 35738222026805) (lf 35738222026805)) (lf 131407143526599) (lf 3211591)) (node (node (lf 1302685) (lf 1135017065582559304) (lf 1302685) (lf 1302685)) (lf 12953575613) (lf 110016824881924623227781164) (lf 810731505138958360)) (node (node (lf 1044936280432255142) (lf 846758103336058900) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 1925315) (lf 991351) (lf 864785695783780396))) (node (node (node (lf 13221666949) (lf 1117010364661170262) (lf 13221666949) (lf 13221666949)) (node (lf 1515699) (lf 11812503588) (lf 1515699) (lf 1515699)) (lf 12839492372788973043788) (lf 3178773)) (node (node (lf 1253401) (lf 9150485872852442087464) (lf 1253401) (lf 1253401)) (node (lf 33538661785629) (lf 8707755023276515573828) (lf 33538661785629) (lf 33538661785629)) (lf 66527500755017) (lf 3490135)) (node (node (lf 55528894308389) (lf 882803943590625306) (lf 55528894308389) (lf 55528894308389)) (lf 1613893) (lf 69826438291503) (lf 878296495806578716)) (node (node (lf 4094009381) (lf 12617629756) (lf 4094009381) (lf 4094009381)) (lf 1728595) (lf 1121531563521933496) (lf 107214061568046))) (node (node (node (lf 1269899) (lf 1144040762276560998) (lf 1269899) (lf 1269899)) (node (lf 3825639449) (lf 107763951239210) (lf 3825639449) (lf 3825639449)) (lf 59930162520133) (lf 3375401)) (node (node (lf 10404369013426366930962) (lf 8412616113201252728878) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472877) (lf 129755660517446) (lf 139101174472877) (lf 139101174472877)) (lf 136904835915977) (lf 3244397)) (node (node (lf 125906229502117) (lf 107764153450564) (lf 125906229502117) (lf 125906229502117)) (lf 98531217785703672605851654) (lf 111830139851395718072385586) (lf 1135014318951071772)) (node (node (lf 131403519221927) (lf 90169885884436) (lf 131403519221927) (lf 131403519221927)) (lf 16443416773) (lf 70926889492541) (lf 1144021519816441908))) (node (node (node (lf 14161207443) (lf 1026904285441196056) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 15972810794) (lf 1531963) (lf 1531963)) (lf 128108474179749) (lf 3506487)) (node (node (lf 6241361941) (lf 1135012667536048192) (lf 6241361941) (lf 6241361941)) (node (lf 12953575611) (lf 15838740588) (lf 12953575611) (lf 12953575611)) (lf 7449960491) (lf 3375481)) (node (node (lf 15503515811) (lf 13288529990) (lf 15503515811) (lf 15503515811)) (lf 127556839325892) (lf 8121131109) (lf 864783496760524840)) (node (node (lf 864788446912544936) (lf 9932865556) (lf 864788446912544936) (lf 864788446912544936)) (lf 2040023) (lf 140204511772910) (lf 1026926277485690944)))) (node (node (node (node (lf 1138823) (lf 1144024269602144328) (lf 1138823) (lf 1138823)) (node (lf 103916265447573) (lf 10335535130) (lf 103916265447573) (lf 103916265447573)) (lf 8255168603) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 9371846795140289593372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33539064504365) (lf 8707746011679214305340) (lf 33539064504365) (lf 33539064504365)) (lf 9076870068535266394278) (lf 3342663)) (node (node (lf 12953297049) (lf 1144031961552912470) (lf 12953297049) (lf 12953297049)) (lf 12953559217) (lf 130307497500845) (lf 900803497686532120)) (node (node (lf 58827831877675) (lf 1071938084704993300) (lf 58827831877675) (lf 58827831877675)) (lf 1053962173263921290) (lf 2040055) (lf 1026927928967725100))) (node (node (node (lf 10134610055) (lf 1035953271707844708) (lf 10134610055) (lf 10134610055)) (node (lf 2023609) (lf 107763145932836) (lf 2023609) (lf 2023609)) (lf 52232909938719) (lf 3490073)) (node (node (lf 1253527) (lf 9150620980841263448104) (lf 1253527) (lf 1253527)) (node (lf 95509714816837451367415836) (lf 127556503011396) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 62129454227529) (lf 3244381)) (node (node (lf 10773348927599370608674) (lf 135800692228132) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 11953940561512800755778) (lf 110621361578709332299202606) (lf 864776899690758172)) (node (node (lf 103915728511141) (lf 1163356) (lf 103915728511141) (lf 103915728511141)) (lf 14430134419) (lf 16980599019) (lf 1144021519413788718))) (node (node (node (lf 86871016292486) (lf 139647305891952) (lf 86871016292486) (lf 86871016292486)) (node (lf 8120705081) (lf 882808885621522474) (lf 8120705081) (lf 8120705081)) (lf 64328477483045) (lf 3244331)) (node (node (lf 8043492070650799079562) (lf 9298023803242437673012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905906333) (lf 15570108508) (lf 139100905906333) (lf 139100905906333)) (lf 136904835899561) (lf 3211631)) (node (node (lf 8412526040113757855906) (lf 2023600) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 963880284776317062) (lf 2007251) (lf 878294296917508126)) (node (node (lf 131403384938639) (lf 11812372500) (lf 131403384938639) (lf 131403384938639)) (lf 1761367) (lf 114852675792889672658419772) (lf 107214866874426))) (node (node (node (lf 46730922074131) (lf 9150341751067296202780) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576050203) (lf 13154779204) (lf 34638576050203) (lf 34638576050203)) (lf 9003074085041039229124) (lf 3350935)) (node (node (lf 12684861589) (lf 9372081002112122585152) (lf 12684861589) (lf 12684861589)) (lf 12819325087) (lf 16040943843) (lf 3473785)) (node (node (lf 7046766629) (lf 1466462) (lf 7046766629) (lf 7046766629)) (lf 876621) (lf 7852564565) (lf 1026927928699289640)) (node (node (lf 105564995944616) (lf 130851816718356) (lf 105564995944616) (lf 105564995944616)) (lf 1745097) (lf 70927023841401) (lf 105562445316160)))) (node (node (node (node (lf 1204363) (lf 116557561593940) (lf 1204363) (lf 1204363)) (node (lf 134702322458773) (lf 10335813658) (lf 134702322458773) (lf 134702322458773)) (lf 14698569883) (lf 3383707)) (node (node (lf 5838659603) (lf 1144000075715706908) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860077) (lf 127555966140476) (lf 68723570860077) (lf 68723570860077)) (lf 1908841) (lf 3260747)) (node (node (lf 105563720745112) (lf 1144052852273938544) (lf 105563720745112) (lf 105563720745112)) (lf 565315) (lf 1067481769849749676) (lf 107212585173016)) (node (node (lf 10994736881380184383522) (lf 10335928346) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 630853) (lf 2039929) (lf 1135014320024813612))) (node (node (node (lf 13356032135) (lf 1117018065000661092) (lf 13356032135) (lf 13356032135)) (node (lf 1564823) (lf 11006607396) (lf 1564823) (lf 1564823)) (lf 12913288357382577569822) (lf 3277083)) (node (node (lf 1269787) (lf 9297969755648862617644) (lf 1269787) (lf 1269787)) (node (lf 103916399665309) (lf 1044942872669552708) (lf 103916399665309) (lf 103916399665309)) (lf 66528037642313) (lf 3162463)) (node (node (lf 125905424130211) (lf 103366105989162) (lf 125905424130211) (lf 125905424130211)) (lf 8412634141899923931268) (lf 131407344877742) (lf 954848892238331932)) (node (node (lf 103365905588388) (lf 15973073006) (lf 103365905588388) (lf 103365905588388)) (lf 51132995625029) (lf 17114816699) (lf 1026927929504596020))) (node (node (node (lf 1204243) (lf 1135043458626453624) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 1044942872669356074) (lf 12416622761) (lf 12416622761)) (lf 107598678076773038304280644) (lf 3440943)) (node (node (lf 1286173) (lf 8412616119798322495546) (lf 1286173) (lf 1286173)) (node (lf 9298010295745849426076) (lf 15570108510) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1049465172316979368) (lf 3342703)) (node (node (lf 8412526040113757855876) (lf 16577429564) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 57729259987013) (lf 2056419) (lf 86870747643934)) (node (node (lf 1071953480082833550) (lf 107762072190996) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14430134471) (lf 1139548161054703804) (lf 1144016569262653498))) (node (node (node (lf 46732801155093) (lf 7379472334386467536924) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559963) (lf 107763951730756) (lf 105016045559963) (lf 105016045559963)) (lf 9003074083391570215076) (lf 3547567)) (node (node (lf 10671579287) (lf 9371909869724328706120) (lf 10671579287) (lf 10671579287)) (lf 17114325151) (lf 62129722662957) (lf 3219847)) (node (node (lf 101716705222821) (lf 15839158380) (lf 101716705222821) (lf 101716705222821)) (lf 876611) (lf 16712114405) (lf 1116985075893731368)) (node (node (lf 417827) (lf 96767358353434) (lf 417827) (lf 417827)) (lf 14295834777) (lf 70927023808577) (lf 1135014321366990912))))))
set_option maxRecDepth 524288 in
private def p20830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62622f86690716008c00f800f096e1fec2c785fd100216642da8b0f0eb606242aa856b0b0e16242c287e70f720d0c3f78251096a1694377861f0d5617cc421823d09320d1435887eb07da0fc43f18713012a0cc403f89e28d6302841d883dc831316d42cc8189046217ca0c4c5b50b320e541c581890be6210c11c823d13a906261fb8023003e0e4c1f683bb0b6a16641ca838b0be6062442144b78b2e1c5a22fc6690726008c00f860908be16642da878f0fa21c5c3ec82e5096e0fdc20283ed10461c8441783bb04aa02742ca83b10be6210c11e8b390aaa162424c87c7068a0a3c35883dc967316642da8395071617cc4218231031308e411e8569088616d42f081890bb912de2cc87d10e2e16d41ca838b108605ac2f98231047212dc4eac5e10bba21740c4c51f037a18dc0c4485d8046005c2218a010ad20f7c1ab44b7901e0e2c0268023001e161c2c28823067a20f425b83311365213616b851e8e2f09ac38b47d18fa2133442147d18fa2134c421c5b50b320e5442e47d1872a0e4c1c5804d0046008400f857709a2203c3e8848b0f491f463c787d905ca07f41c5800f00460cfc2da87d10aae15ac2c385890f8e0a3c42185990be608fc1f248438496208c20586790496084404081190e951f4641e85b5072a0e2c3e883fb07ce1c842f085dd105e095404e828d0a3e0b4c16b87c70e9615e441ac07b102b2ce43b747d1907a16d41c98023003e208c19886c907760fc441183950716007c00785e10bba147c16981bb05ae02543e389d501021d2a364c5b50b3217cc3d28239091215a22bbc5b509b615f41fc83ef07761f442ee445f8c02182433483950716008c00b800f10c2165c135857d0b5e1364268840707f20fbc5a5849f067e20541ac853d109a1ca441488351086164c220857707620d2404e833107ba2ac435585490c3e1b2422f4b4d82d207a40ed4b4b8b2e135c2d749ff8b2e1c5a4d0c0bb011d21762f987a510730bf429f47d18b3209ac2d784d109ae112428f8569047208ec2f8853f03ca076a3d6c589044d1e3e17c8b4a8edf07ec108470b86c227a2334c669080a1c2c08e80bd016e1dbc599804703ea2cdc3c747a58b3216d42f7477b81de0384027804d134119a6334870b0ef61ca42fe871c8ef719a438580430ef51e1e10182cb04ba1624112477b8f0e17f43bd478f902a17f44054725809e01f439280f90e6d1c9603e807f107119a638587250b6a166459685f30bde0b8c17c82ff05fa149c5a6876f0cd21c4c304871c8edf1dbc304877a8cd3026c12d858f0cd216142f085dd0a2a07bc3c786090faa1eb40fe816303951e3e14687d10f4a1fdc3c784c113fe217441cc73705aa1ee2334c58f1072182426087d10f4a1fbc0fe81630cd120e62c787d50f5a20e40fe8163097619a62b78668969b1d6c304875e8cd308b42d286690e0a1bba328c6e10ca12d2e02782050b7e0a2a3c1c31716651c96385872500861e0c301877a8e4b1c94301871c94a7081415d82828deb19ec379c6f50de527fe027819314a603a44ff4b498b0a1782114c20304511bde32886e10ded2d1e101825d0449217612c858f03f615cc09585a5041e1c0437846798cc6186433c830285671d2c3e3804f168e0acc14c885c968f1d2c3e3804f003e003c390808f00f6276e4e180e913b52d162c485e0968716242da85e08d631ac4181861d8c3a19f25a0c0bb01212cfe03a80b2967b165c2bf8a01046616ba59dc5970b06098c2d74b39967202ca371c61f0dc6153a59cc7010c69280622184988f6b19e4380c7010cc5042e11a8231009e013408547a18b7e17ca3bfc61f0cd208b238bc57d0b5d1c2e38b877f080e100c3854767809e1d443b387b50f421f7c060829d0326280259ac563048d2cc62da85688e2f2cc459a840300861c5a59bc59905fa17cc2fa8563039e091a598c405080e2cc231bc5b50bba06ec2f0461b8c3618da42ec85d05121f6259ac0430e411dce10285990b7e15a2385c70b0ee51c5e023871694f3080c11142278406089a52aca7d0b9a29e2385c0450e15288651081a50362295213dc1fd04f5288651881ad14412cce02689aa96631dfc023880e965f0e940d684e90a1507862da85f083bf077c11e81e08c671b6c31945e7820603fc06d8205050a156c1234221840608822f1c5e70aa6178a144c2050b760a22588c205050512062cd816f088e125a23dc47b0aaa120248ec38300aa2c4434c491b846208f40c648ed91da246c2fd891c965b0bcc2f94b2b84d2063a365c3ad1371185630a86ca8d0b1b3c336c6ed0d09197e132818f093708f418d41cb839608b432f86f50cd90d661948358832305ac24d418b831608cc0c84b29809a0162593c1710886125a592c6fd0ca52c8e18f839d08a60cda590c433163f18a458ec6db0d712c6e18f839d08ba0cda58cc45502ee04d232cc6150cb12c5e2788396962b1a24325c6c50c951ab6278851e8cab1bfc32a43db87b6153c35686e58e021b92346c6fd0d192c4e3298b118dfa188a587c2ff161b16d45824b0b8372147a31cc6fd0c712c2636886c50c552c1e31386498dda1922582c5990be52c0e2cd816b048d2c0617c85bf050d2bfe09f814d00552bf6174830a95f7166429d8af982e2127257bc16b092d2bd60c2817d048d051e125828f060904ee09d81470055) (ReplayFast.packedGroup 6 0x13c06b43bb86560eea2d7c5970b5d0cf6193833c8beb16642fa4073841201ca112c203044912662cd84988f53166c57c449d8b36127224ac59b09291c3e2cd8af6892f166c24b435786520d5a224c32d08910cee193833a86870c9c1a14341864e0d0219fc327067d015e026805687cb16741f2455d8aba1c3a36dc535087e1b6636c86c38db61b0a22fc0e100c2117c02a4173892605ca3d0c2470172086404746dd839a091a362c6c50db91e662f585348f1f075429f478389d229623bdc02d02b11d9e18881d303e91d7e19b86e58d0a1422335c1ad14b1057e116854f0dca19aa0abc15f0026055a02cc04d0072075c02c45e58b0a1792392c72507520eac571463b8dfe18ea3adc4e309c2110c24e46258dfe18923a8c32700620cfa3a5c20516011ae635c86db0d0d1cfe2de8b048ca71cfc3294287840a0bdc1434285840a0a123a2ca1f04e229c23a1c01b02b118c637686308e7f1bf4340473b8ad22c442e2473789f213dc2b4405b809a016a394c15b0432091a392cad1075a2b2a390c027072d1c762dd82848e370cb42b44717841604e2389c3bd086919d636d86748c5b19dc31646b58dfe1ad2387c23b0ace125a385c48b0a7d18fe36d863e8e0b02ec1e880908e0706dc0f646d18d061aea364c209040e00aa358cb090a151aae36286d10a151a9e245836906b11a8e0828107048d1a0e36286d08cfb00c41a042618b320be43d0408b8406022c13082248507081414146718d460e0a141c2f7050519a6179831a8cc7076c0b8853c8c3f1ed43b7427d83fa09f230cc59704d616ba2f9c0610195158637f868288bf032c31c8622887318b433b868a856719f433f8702851301fc3b742238e0a19c2108c14b05b1062607489c4822705ac24c410b8cd20e541c5818904221fdc08583f90b0e0fdc42885ff10ae16d42f085dd02260b5c28f85b50b3217cc4218239047a133442e411387f61c74587875f0f1e1f542c385b50bc217742cc839507161d1c06082230be610e4118807b0f861eb416981128447161c2da85dd0bc216641fd83950716007c00783cb011e080c16985690a3e110c421410b8312207c33482110fee013c085822301f2043c08c828d05aa1d7c38e87c304aa026c2bd807f1029088e0858669072a0e2c00f800f023203dc04a85e30406097c2c48223028a044e0a5851e821706243a3881f0cd208443fb804f0ef60acc08587d5040a0a242dd82c1051a0a2c3e182e3049615ec33c876e821706243bd866904221fdc089871d087203043af810b161e215c2ff88510b2e15f42d784d9008a202a21cc04f1391044e3bd838b009e008c00b800f080a0fc4089833d06ae202c3af80c10e162712159c01f001e2d02108c04f003e003c08d87470422207c15982890faa047408a871d01221d7c03e878701821f0c14c89c28567046c3a382cf00a21e62108c78307f61c742c3811b0e8e0e541c5804f003e003c14485e10bc61f542b18439011e1f0c03d829913b10626334839507160134011801f002e003c0c4811b04220fe42c383fb07ee0f9c1ab845f0f0617842f185610ac610e404782b30aef0bc45a6443984ca10e411181450a3d0ace02782890236161c1c58023001e1e1c1ea82b3022a0cfc2fe85150ecd117e2cc85b505e617842ee8b4d03c20b3c28f853f099a05ac5004211831208441d7c5990b6a2cb2108c6690312046c00f800f042212dc1d78787023a02421d7c01f001e046c04b8555023a0ebc30f8822875f047400f800f0236025c2fe861f105108460c4811b0cd2127c1d784d70872117c3c182b30bfa08422aac74b0bfa1d4222fc11d031110e62c2826504060b2c0a58222875f127c334818902360ebc2fe811d042320a42b887510b1e013c00f800f01221ca43c3825b00fa1f342d281fb0de218643318211051a0a6414487de875f046c1ca804d003e003c2bb853d08be10e404887870aaa13641f786a70c3e206c4148805075e2062353c3950a7a046c3a2873b0ea20ebc3a1461f809e1a9c30f89c88d4f01f4040870e8c3f013407489948aab007c0078091009a2184411874b0e42155403e89968aef008c1c5800f0686046c026801f09a2134c411883d0e96203c198811d01221c8403e89908aab14b429487a888bf101c20284da875f008c00b83d706b60e2c00783430236007c1ae84db080e02443c3845f069214a41d7445f8f521f0440e871b0a5a01fc19889e6887307a40ef43af809e2ac450989ed0662038439f418988be19a41ca838b0046005c0078189075e1d6c58788010bfa1fec26c84d107f20fbc26b87e306ae0cf43f9853d0fce1fac3f783490a520cc455843af8312117c334839507260e2c02680230042007c00b800f075e1fec26c84d107f20fbc26b87e306ae0cf43f987e70fd615dc3f7834910020cc421c8aaa875f062424f845f0cd20e541c5858f0bfa20042da83af0b0e0fec2f085dd0e260a3412d8843099a1fbc28f856f05a60b5c2d287b90e6e1bc403d86190cc61dba230c4610ad10ebe3f383af0fd60ec4011801f07260eec2b8859f0b1e127c42186c9099a134c2c487ef0fc6102c3dc833104a2169437886190d4e0f1c04081190e6d0ebe2b885b50b32163c24f83ed07e21f8c38985f30f4a210c12d823f091613342d283e50fde1bc41d783310c321a9c1e380750e49)) (q (ReplayFast.packedGroup 6 0x2a6c53a8815873e01d413e88510c461a0419b833508960ef41e189d901762324519885d070e205402a80e914122566080854e919306e40c0802d02b20094048470586da1c1242ec3a300ea09f440a88510c461fcc02a89d901d2282408080690a9e03541c8805b0a36215e17a867690a31bac1d186ff0c211c1613e83a7064e013454c835d153e1c1455184f1072e29d440dc4f10dd2075402c81010a7e150424c85bd0aca108a382c03506420eac242834f0d1e2a6c37586ff07461a6237fc4ef14b117ce07085f28ac313c45854467805e1c12063c39b07860cd203ac07514b2031c4d7803b08ce1bfc551446789de29d401d8b29038e158406f827d037228cc090819b164a188c42e40c780ea158406f80c7154626bc2338a91073e0154313866d14ea09f44ad895f03721ba40ea8a33021a041c08281f510462bd454f4467818e2a8c54c89af00ea206c233482f806211d41a1446794b2158406f805514ea188c346862b0c9609f41d384f1006a06e40ea86fd146614fc0068121153a120c4ac83a9069e0d7419f40c794b229d406f8561135e2a641d584ef006a0c8403a827d037228cc090881b00aa18ac31186590c1618440cf819b018e071c50480798202016a03ac0751522296403c8a7488c3119c23040798ac2037c1cf80550c5a0c7c03c8a99135e214433f8aa3020217242778a9d1412106433840798ac2037c1cf80550c461a344ad895f006a0d844d7885115460eac1a7848511922a7a03aca59105e28cc090827d074e158406f807513b200bc54d83a300aa18ac325895910c101d603a8079135e00ec02b810101f101e653a827d0ac220bc5198a99135e00d409083a712b6257c42b84f109ea13cc55183ab11922a7c1b18485069e1a3c323883d12b201e41a1802f13b12326464818502fa1a8c02b805b006e074412348c983ee07c4188810d06320734306c057006e091a03cca9915460eac01a832112b6257c54f849502ee0d8c2428133069e1a3c41e860d00f223224acc44b08d204d40bb8a9e90af20bc519812104fa0e9c4058857153d21861e8834290af05dc2b0827d10c2215c09a48618ac2037c324862710bb015440dc3a3153520661d3881a8ac3206453a89af03421584428c6e903aa04340f94561954626bc4288a91073e06844ad895f14b213bc54d8561153200ec33f8b29021a041c08281cd048e1f460bf81f68ac309f44ad895f075600d41b085610d1e0d341a783d70906121454f818108d613740f881f702ae160c0e681d1021a0c6408b8247006e2d1c04480ac8ac30c7c2b08699066a104c1e187d090af112c28f485190320684417c03104fa0e9c23a834312b6257c417884389ea13cc41ec3c9079e15a2417c3a70a3d207e22c835f103d20a61f080ac904711641b28336903f0cdc24286810d1a0d3a092c311024a078a40ec46b0a3d206e23a851e903328cc40ac1a514b1203e346862090170e9c234851e900b0d841a74801886a1ae43f547fb8242066a1aac48b06a91f1e1f583568f0700240cd471d8c2e19c2375c40f153919ce1b083348cd7066c2e9c65b0ce109f63e3827c8b930eb454e444186d60d6213ec27d15362a841d284410c4626bc33581011412170e0748054888309f407d89af02021104504427d84fa1bac4d7454f81e61f3213ecaa104fa2a8c2a48aa484fb26bc38e8aa1135e19ac54d83a504fa03ec0808a0901d21104299c62300a9110654d80e915420e943c187e284fb2a8454d89af14ea0e943748aa30cd609f43f989d900aa037c0748a0900d21f3406a84118b86016c0e8828484fb139c4ac895d0c5618b434186c50cb2142c28485c90ba6016c0e385350a662964220819b033a002417586710822153c209867304f91fde092802a879b0f342b447f381de01523f7c02f06851b8607986e08fd70f0c19c4479888611e23d0c02d0f411f9e36285328fc718e420980cb000e18423efc4130fb3018406747d5890a0d3a3e8c9d901e628223e6c06901ad1f1e4d7871d953a0eb41d48aa3153200ec37fca750dfb075459446ed8832117a375c6e914e902d605a80b9048d1ba60ea805a8dcf00ec02e46e180d2024236ac48b06b11b1e01d86a68cff00ec02b45e7809e179a19ac31f06690ce618f833886670c7c1994337863e0cda2d1c58f0b45169e2c785a68b43163c2d045a58b1e16921eec59507b90d461908350869f0c841a7420f83f6083a109c1fb04250d36190834c828f0b940a34677840a1c72339c67f0ce5185e33b86168cb719dc32d464d8cee1932321c6770c851a6637f86988c1b1bfc30646478dfe191a357c6c70d5d1aa636386a88cbb1b8432e460f8dda183a348c6ed0d21184637e86108c171bf430546bf8dfa1b52350c6fd0d7d153e375854e8d3f1ba42a7469d8dce153a1c1c69f07051a6e34e83828d331a6c1c1466f8d420e0a308c699070508b6337822c80171844005460d8c1a002a30bc6170015184e309800a8c1f183c005460b8c16002a3afc31f06ca114c1ce875e8227166c08941e18b3207823e1c26b169519f6193867c8997132c59e47c18b3628023dcc59916591ed62cd8b268323166c0c840d9809e036206ac04f01a9036e02780da81bb013c06e47ad86ca2c8a1adc32906b50d56194835480bb013402e45ef8b3217ba145c205051517c62cc85f081af) (q (ReplayFast.packedGroup 6 0x27ba13cc57304f12ede17e85f4976b0bd42a0419d8afa18da0cccb250c7206740cc8381000a033a09bcb07026d0f4e2b683d2844f097c2c5814b044d098e13182248ceb098c2c18a78856f0adc33a86288e3b0e541c581b90a41065e5838132832b06540cb871c976706b45d8c3a500a91b6613386688a6f14dc36c843a80c7018c04d80ca975f00ec0154b93882609c45cc800517252eb607d805a9757086c0348b78975307545aa4ba7835e0152045c58301152e960e88b4a952f29840d48a968e8700343a14ba387562e3a221c44309292e860d28a60901f203c0254b9f86fa001c1bf8b9904e22e763208b9b8cb2067a5ccc27101d6033a110c25f04412e162778b84972f11cc23285688db7015c59480fb038e1b6a5cac10f0cfd2d361c38b4c8e43175427386b08cdf013c21082810e41147610e8568835713a40d58271070619bc31f8659019e001428e4b938c722c940668199172303ec58a4335873e0cd25c7c035069d10be35c842e971b11ac1c44b8b820219fa5c4c1a516e32dc402a4b8786261f4213cc2510b4500f601e8278970b17ac298434d87560d3237bc1790b4b1bdc2d24b8386520e5a5c0c03b06ad1c8639080da90bb003442e4a29805a0254511c02502b522fe2b885a2917b161c2ee48bb85520abc14e88d2915f22ec14c8879051e21f214cc8bb05260a6445e48ab836622fa25fc4bf115e12a445548c583722d3a460c39f12c522ee43d88bb054a2302461c1b1035a288a45fc1a9035e28a2287c50f118a22fc14788c28a1f143c460829b1179143e14a82a71175141e28383770a1d2a4631580549213029401548b786ca0d8c55344c38ae62a4225fc4c1095a2422255c4ab097e130c45b4b7f87222df62cd85990a792dee01e835896f300b40474b7780ce023a555c02d012602441018aaa96eb004400680ac96e703a420980ca96e32c7c2184b6f8b760a1a17bc0db05ee035a5b6c5eb087d2dae320865903391b7e27783a50a9206b429a80550c5a1b7a5b4c26903191ac61d286b100a92d9e18b81f296cb1f7c042829b08691f8e3f1853296c70cd435c843096c3040402b4525842e023a28ec4e9033d0e2628e83890a491b260b8849682db00ac364816d048d2d7e2db85b9072d2256017836711292d76006801b02b92d6e0ec810700b52d662da85dc96af15cc2d24b5580762ca25a9c2e9060d2d4616a808a850f034414343d38c0a095c1e985a2969f13c42904b0b881e10ca519c3211615199626386150d29048e09181670335194632886648f9b28cc3e642f785ee19da5a6c3910a3d0f4e37a8304879b0f4c1e64b4b817a02dc1234b4181d2104c2184b3d87062c742174b398b2e1372375c5250a3e16dc3754b2d830206e40fb4b27834a048402a860f0c4d2c8e23486ac962b071c02d464d8c9a1b4a585c41d09ce1a42584c67701b92c06090813495f31bf401c81ec95ef104c34c41ed8dd20754351831902fe07b22e0c5c1072d2ac627885409557019c12347e78fce19ba551c5c70a450cf61e8836d06792a8658a8134811300ac044815c8b930eac2e44a999532032a54fc6830cdd0ce622e83388d3713a430846918d221a6a504c3d114112a761eb8356953713a40cd4a99800a066a548c2510b4129d61ce833494b30dac36a4a3385ee036a509c421083e11c623184710ad128261b3833c940311bc0ad49ed8c5a01524f3c41913b30eb430846dd80ae1b7459447178e2e01520ebc1d703b2091a36ec2fb0db9170606d85c10509275610581369387091c2d684e2935f050c01549978832032a3eac4ef033509de1d38276883b0eac3ea441b883610741e286a90d3d264606e895f85f216fc142495b805e22561d383d10679217600d815a902b0ca458b4279807e091a13bc4750ac107760b481dc82bf09dc13c815e8e7b122c26f472d8c6618a238bc439066d1bfe27a86eb89e615a221ec08f0122163453c4099890614fa03ac099135e10f403a8a7484fb0ef41988717012501d603a895b12be2a6c1d1827d153219fc4c88107020a040457a8a0901d21cb4023873c84fb2a6c4af895b11922a8c19083ab04fa2a441b0881484fb257c4ad827d11922a8c1d58321074e11a43a8885d146517262778698887b26bc04c8a7515360e8c026827d0dd61bfc01d867f06b20d5c37e8b2914b203ec08083d7154607342778a9d0b92125c2b2855f09e6108c4ca8a91087a0c7c40dc6990d811bfe54d8a9f009a01d413e895b12be2a6401a83630dfe2a8c27886e903aa016440d899502021a8c29f8a9114120c643e080e903e622540dc84591465265619383a7072d1bfe19086eb07460eac242834f0d1e1bfc34c481f8756207a4aec02d01211d461d387508e1713c4385477b804a05623a8c4750ea11c163bd822481331c144ae836915220c7c1cf89af132229d2049c0990022024a4c8c03b04fa256c4af86fd0cfe2ca452c8aa3020e041408081c7039a17242778af5153a28243518419063219bc0fb8659034206e40cd8121146525763828a9f12ba2a4418f839f135e2a6c53a803b0dfa1bac5948a5915460fb42e481c709de0d6c54e8aa50d32120c2a585eb0dae14da4aec3670e09214620f85688e0b256c4af89af0e0a2a441b7885114ea232637481d500b2041c08286a315ea0c640fa485195320c841ae8aa30756) (ReplayFast.packedGroup 6 0x1a2432586590b210ade15b8c7d835a269a63dc5cf01da1ac215bc2b718f3264c21c89b6856f02ec0c0839f184a270403a85cf134e0adc34584878c5a015407889b6856f00b41cf8a75090e0ef410586e1133e039c13882b68e7b0dac39e450b8a92142a5f0c1b1134916464d28be10b2130c62a48c308b23269427d859103ea07c418b81c298ef03b402a4c758b9e06dc03a4b9f836e2e7a639c5cf01ce1ac2612c317184931c62748a6e98df30cc5204c5786ca26ea608c1b7182110a634486810d161a0c308862d0a1a10a402a4c498ace11fa61dc85101b927b607489ec984b06dc0fb472181e21c825f0c17517572c044d34aab88da16240ab4a2989d2269a322c0b5155516460e38c33134d066613880e7033214ca298c5910b2614c2243c39f066e0cd42258a28883703844f38532873b09c40cc41c1951231ac0e08a89073e0c7c1ce89d70176121c5e58a8b150a139c5d58a2f0836188c322868100aa2c6c19c804701be09f25d5cbab17c20152243c03b150e114c2438a2f18562c6c34486591875121e1cf8bab18561c5a1cec1c115120e7c18f839d17962a2c54284e7090e1fcc5414be1950a2f2c5458a8909ce121e311841b978e2a0a1cecc2b18dd07065448c6b15120e7c0e08a2f08ba106c4eb8c2516361a2434586590c5a01542438a8b073a139c62284291505121e06f80bb12ae254c61d8b5b00b20064006860d011e2a0c10b8bf08837309463741c1950225444aa8a89073e0c7c61281c11516139c1d58c6f13ae2eac02a86230c4e1a34308866d171e103419b8335090e256422d8a050826106a5d5c0bb01be2a0c07480f1140a2eac03a41c195122a045f08a87184a255c4a98b5b00b218345a585ad030631bc4eb802d043209b418a81c1003631220e0c05916b6183418a8219005a08d402b81c1021a055401287a097c3255c4a9839f06be2f84340868b0c721a34316805501be2f6c5458b5b00b218345a5823518de275c0168c570f4203ec080805f140a2dcc5414c6f88722a0a636c43913ad31ae0d68a50987730ec5944be1873e114c5f04c6994d2279c5014c6785de0af433b4c658b5a09b2631c0ef18c317343584c5f87522fea62ec45d08a6290a20bc4ed082e184244cc4bb11311f9e20c87e698b7085c049439d873a0c7c5178a8b15022c6c1ed868098b325e44bb86a28da31b442834c5780ae0064047825d023d315620983c301ca10c2629c7a10432288a628c0bb189f03dc10d8092989b1cdc41c4c4b8b5a091a624c1c102a9311e07b821707ee024a622c39d066e1a142864c4389ce2f1a1edc4e7075618421e0c4e707561a621dfc3c1077e0f6a5c9c2f30be903ae0758b929883124c1ad409981322e3a61fc127089128a61de8a288a17139c285433388960cca61ec02502b930ee0e38c3314a130e6168815a986f2dac0644c358406081c0ad4c3389d2069c3fd4c3189ce1b92617c02502a930b60ec86e698570d945434c2989d22c04326850c984f0d845674c2586c22a02611c06d01b9308610a8074983f0d941b08acc935f054c4d74c1d82ae1e1c0fb477b80221dea60dc203040e057260cc1a9035e289a60bc39f01d2304c60acb1f00a9304e20980e90865304610d80f7181f0c5c1704391870e0e44290405b83a2016a606c03b0cfe041436e4c038b36167401d835a97b3040406c4a5b837211ac0c08b3902ae080c6014a35873e039c1388bd900a928ae52d8a35035228aa605c1d1020e0172604c3171549296e0d781a514b5300e60181cd03a2301e3068c05863206140fb4c039652016c0f88037020e2bd2053c1d516b613c42a080a71803158c5824439818e10e43f94bff88b204845504bfd8b360d6a3eac1210fa92fee20c861093b3103c27789d897b700d45ed4bf982fe2faa5fbc413081e285a5fac203040a0b7a5f9c209040a036a15bc2b700a92fc6078807490a31084428495d817625725f7c03916512fb600a802902a92fae10a815697d3162c53c4be785b603d41454be58aa6157c23e478f85160b62306c6a30c19029e0ea84f10f1e1bf42a081f103e6016c05382ff04ca2c0a054c59d0152091a59cc59b16712f8e0f881f304ca06323ccc3ad0f312f861af8336952319645484bdf863207da5dfc58508f90c4e18981f6973f086c0ab472183661c825c2c7a5177d0ace30282b291770eb45c2429991760a625ccc413173112fe0048b9e895712ac25f48c38366230a40ec1b910390cf6017833c86730e7419c4b5784a22d5a504c02f14111fce1d187f28fbf03943ef46e5873a1b9419b4bbd85962ef25a8c58916a11f0e2bf87c297bb13bc0cf47058e0a055a5ebc4ef17ad2f6e1af841c97b318ac2778b9a97af07f40ff81a9033d2f5607f811e97a706943354839907214f25e8c0f504fe040c06a4bcf808e2c023f3c3ad0fcd2f3657a81f6979700ec52c471b86561c6a551c43309ca2a8a5e4c321081e0ea43084a3386c628ca430c02f10c120be1d3882e95432a8419b4bc7881e27625e2c36308392f0e1628856978301a406a47f7865200fc3fb4bbf8bea098417982dc960f15e43b748bf8ade12ec12c85a084b7096c45f466384b213042d341df872a013433181de8baf0c5c03a45b1960e2c02183c1ad14590ace12b856d052a16c418382b30bad2ef612e8bbb8b1229e25dcca1501c2)))) (q (q (ReplayFast.packedGroup 6 0xc7c524845d163610a456e43f187e20ce61e2810709ce0ce4372845315d50fc61f883c50302041c1cf831f184a2a945388ae515ba10564ec80f10a650fc60e383c5020e10541f88a70882b041c52443f19636194c3ea43c5820e06b45398107034206cc1e28c0903e50f1609c83c5035a0fc420a839f08a60cdc340868d17b6299220ac1ad14d50fc6273839f063e19fc0808a6b08a614321e2c13903a207340d981ad036206840838c0903ee30140c08935126e183215bc0f318fd041e1e2835d056e04e460f8c030cfe2d5401d8359020e07340ea855d0f6a2d2c213841508a631741f88ae8884f0ce42a68ae8882b011443743c5856e04e421381d50dd201645ad8b5502020f1420a854d12fa25ec306831902fe07d220ac2b7082a109c09c81d516aa1ba408083c5087a114c02c87ad0ebe1a242748683129225142838c7503d910f6374810100b225f44bd8a1914d607b427481b70e790f16197836f073e0c7c62e83370d021a341e2854d159a2b7c50c83a9171e2fec24184e50a7d109e20a82b7084e2ba42a68c710ebd109e15b8415087a04e4618844b08a60fc456683ab084e2b5a1f8c97b12fa2d546068a6b15be071c0bf85eb075a30941f886de887b13ec1cf832f08f6317419b8c310d122ba452386830c2a15340bb84c9119607ac4594415836601d418b81ad0362068409c81f303ee07340e88a27128a25240bf860c878b13ec197847b18ba24020d5c41901ce06aa15bc139073e0f141ae82b706c2113c5e58c030cfe2d545c0843d130604040838105038e073405481ad143a2bd45a583190b5a10540cc8c2104d9113e568841792e225b446444159796300c33f8b55170210f44c18a47020e04140e381cd015230cc090845d15ea2d2c18c85ad0cae09b432489d4856f0f1409c839f063e105415b84170a92139c33f8b550076110408081c709061f9c50a4415878a10540c08139089e1524273897712f20d84565867f181a040418c85ad017a285c1368c731841113e0d68a69056e299a217c1b717f110562a484e7078a04e41cf846d082a0adc51f845d0a121b3435f8799038e2d5420bc36115911056520845d06c2142456586cd16aa2c940e38c6e878b04e4243818109ee0f1420b85cd087210542078c17085e0ef422d81d50dd21bf402c8b5b03ea0404082810d003224cc22789c888b728744fb80f300d2257220bc3c509ee121c0c08139082e06dc03a843d0b9e13a4622844b16722b6c37e88c9001a30d2227c9310f41105e0c0813903e2075456d441582720f1439b8ae2878b13dc24381810a9230c422583c508721c8421383ad118601d21e2c139090e13dc618844b089e116c2a484e70a4e0e7c18f8ad50bd60eb436581b700ea173c63d850b0d9a1b3c59286bf082e18443368531082a29d41e286a50dc62f5c4a146cb83021d0c60585f511991ac60b2868584b21bda27bc139035a10f42438181034206cc0d684f70b9a1a14225815700ea29a410d840f13a60f0c21744f7835a299a243c139090e1734236886909ee117462284e9087b10f453744f78272121c23688690d96291a243c13909f60cbc3588487145207545ad86d309ca13dc27c8b050a86166c464855908fe292c22e8c450dca173c30385f900ea0c5c4754a4b94521b2c09c4a298d622b6a243c1390362121c52346b188da30c422e8a3e885f0e7c2178a74884f17341cf831f09ce152428586b10d9a1b3c308866d084e29d2461cb9f13e11a161cf83370d0a1412434c5cd073e0c7c2738c310a1611743668bc714811d9e18b87028e7b31cc03a46d383aa2d6c5be86d30a8110f64a489451191044618b8319022210f239bc97912ee2322369cc0111911b2e49e893b1191143619b8c690d01121e0d081d5118607ca236c1ad0362289a1aac45d08a6292a15bc3ad167909f62e6850a82730adc1ae86cb027209f44c3898906ca0d845758ad303020d5213ec2b704fa315a1f8c231046608d44bd897d01be321c0168c5284fb04e40c086cb18fa0adc1ae839f06c21d9c03a85cf04fa0fc4274850d090e1b4a1f8c949128a29941aac48b14b20d5439e84e107be11b42d6873707e109f615b81390d960604225873d04f91d9e64681398272315c15b4139827227021f8c839007904e615b813904fb0d844da4139873e31f436582b706ba0d542458b7b14b20cbc27d876707de06140ba859d007e26946268139008a28a449289a7048e13a4614831104fa180c1f888688ecf0d542ce8a59007e122c5bd873d0ece13842d685a91892091a626c35d0896117449e893b06c228f424583550e7a2dec26d83df15ea16a462646cb8d9626fa646c18118491b2e4e082b70d9626e459e89b68673151c2a48aea84fb14343038508827311741cf86cf0da61924336862d0672015402380df027202044c980bb04f9322e58e8434967b1734273839f063e103c5e38b3d0d9a0cc428248e9804a02ec5bc42b7856e31f41cf8453066e1a2434189c10a9a28a215bc2b71375141627385490a0913262a68507099223a2644c07501da27e42a685cf0a0d321e03a80ed13e5230e18b88c2990b16642a144c98c0a1322514ca290a11320e10b824699030094009809693f703b407889fa98df31bc5344c7f80d21e825f0ca710332287a2c8c54909ce31ea15bc2b717c20adc4d2845d1636) (ReplayFast.packedGroup 6 0x16964e5868901de1a2a12cc1630e5209642b885a489c72bd4271450d80ea17442e78ac0898b06a40d98a60896707345f744af983e2ada255c4b30a1a12ac25784c5116922e61ab87c0896714342558919096622e24c6c44b138626324e5c0ed0d11270e25d84b50ef926363c08853097220fa02ec039039a01724c5c03900b9261e1ed86cc91db173458548d588b205dc55048d3873e0cda041c39b01050ac60a282b08adf15bc25a85a08e2f0c7c1cd89d8840303c438b41ff83fe080430b45c1809a2c5a22ec45d08aa2afa2b2c5650abe108a25ec5530abe11fa186c4d102250c2625e812f14850ad6588828500d210842e04003805e000a067c0cf0ce107660ec805c8563097c5dd42af8406097c123422b861a08ac184429f853e0a5c15882af111d0a7e14f8885056a235214fc29f053a222a151c2b1053e234a148c29105560a8c46a4539911a23b429c88f0911b17a4446425584aa2d4a282c3a10a091a9619386a492bb0c8462f494d836e2e1a49acc0318190ace17282b28b930c842e447cd88ca24d2175c0690f99084e2bd821284f70bac13d4441807611024a5c1b917191fae1cd87ea8db70eb436d45c1809e17020afc1fd02bd14de1d68536811300b4044469189de1a443d047678f4212143b38694927f00bc05d83d10dc124de02c8b5b0c190f6e19083da926b049c24786428d4f1a9c0068002924314f441c873e920f0b842dd828a920703bc59087f2920329f453d854d14fd23ce0788ba691df30e40ac48eb8a7223b4457c539115d223647588ed0a722232475c5fd0c0217e447948af8c0e248229cc6090bfe14e2446c5fd0bee23ba29cc605123d111629c81710889111e1d18c1282df05bc22384988427093c03f8212853322bc14c888d110a0a44443488d85460a5c44648e5835e069452648df805a086c0ae464389e611221f4c3e907fa0d5a2d9cb2905f6015a13dc5b304f502961db80a500e5033e321865b019d171617785c4912700c40c0889291b300ec1ac4205840a082408080f301a9232e07b88ca919f080c10489a091970814101831703760b621b4c1b9030211ac0ab4207809a081c1048329175d000e1d3846906d20cfa000c0030001230e1028209020203d406a47e788d21f9a459c3a708d2146a456c51508fd224e1038203140122060d281af127d21f60ea84f10a7d21be449829b111919461cf81a900aa28d431180050c722e6220ac1a90829125e1d1839f156511162228496841f19441074481874e0cf20c8c191088612040ac4341805e0f441b6834090d711d4434c3a710c1203e3c5884310151f9e1b684de8f5b14ac3ea47a1806a2f121f8c061164d09be365826f01b90f261d384690f160f241f8478b874e0db4234833a8ecf1b1445d475f8d261b0c21d473d834609c43654737806a0eac519427d874209f2282c5cd0a091996242854706c605dc22a8665174510761b1803502ee203c20e472984b205e230fc1a50c3d193632685088def069453746e581ce2e9a371c3a315ad1b7e277812117a51b4e0d881ad14491b3e3c5812f0f2d1b2e0908bdc8d7f10640718271024213bc0d18b9d0fb10c4e0dd8312826f03b4106813700a91a961968385071e14845df851e8d170384505407b820201ea344c9db0ca7039c07889ca8c3f01542f3cb130fa9156e2ad8b348a67306403a453181ee086c16c450d8956243448384b11159032606480cd000a0e040cf450b85a202521e2c17f02f6091a0bec29f0869010602089ba8107031c3438b1d18a901060be83c518f1000609980010082020a1e2c33902fa06841e2818108d630745c645078afa178227cc06901e6036a27bc5e701ad0de61bc837b019f033c002819e89cb048451a43f183760e242ed86ea82fb26ec1f88339136e05f403a89b909c227020bec925124e02ec0dd80f7062e047c0fb81f305f627040be899f01d2305c440860710f913861cf84c981e23054243c5d11615116e1e583ba87e30fc4229c1a9134d113e03480f3011d05f60be8af5016a2f52214c05f16e50fc603a83c51376086c0d0818102ae11ac19c43c5934a0d560d289a6867301e44de430785e615020f6c1cf03d90a962cd859709c109a6101820702a907b60e98246827305dc5804111805a30d400d80370e51041e57a89c280f304e40888b5500f2041c0d5c36115a504460888079020e0d9457541118222060409c81c700f2041c1cf8a71035a30945528be106c2040433f8ad28223041c08881c700f2041c5388a4908ba30cc32b8649179d04460d8830680f703d408f4079878a04e403c81d516aa0cbc1b786e902022d6c02c810700f604440fa81f302fe06dc0a481ab154a2c44229874511bd044618c89871312183203dc139020e01e40f683c503aa2d54197836f0dfa003400c80590dd213ec1cf847b06aa0cdc46786890d161a0c3168055022207d4472818d04d2097c13582e7049221ac46c8903061615cc03d82a50c3d044606f83170222322419c41ed80b206840d881ad145a252c4a681ec878b04e403c81d516b6041c36984f9160a150c2cd8987119101e603c810715e10ce618c81ab931626343514079867204e41f88b550e4a0f140c087670272041c5528079073e0c7c5728a1f035629c21e2c13907e22d5439283c5085110f607880e7142910a62738107073e)) (q (ReplayFast.packedGroup 6 0x6ac21c43b5954a06a45384369871a009c06b810113810c1656e8329143e0c14546807915de2624185c201071e0e140dd855c860b2a940d582c381c60b0a173cb1f08690b0e1cd8458854f21bc14782a7111d09e60768ba684b717b4558422b81fe308a007c22b02a6053400a800f08ea11ac28985850402096c1b7840508062d7c2f08c2502e3166c4d58b550cfe05c4351811504d906263b7818913c1096e115800d08ea11ac1b7825587da0d6a115c22b04b611d423584af06ca258c12a88d9136108ae13c825b005a11d44ef89ef045627c213cc25b029a11d423585150b0a07e412a84ab04f20cd40fb8a8284ab0534006851504aa07c4158cb29135509e625583f9066a09e40fb83c314ed0a1e40f87c10a790956232846b0d9205c412a87c084b700b423a846b0b8e112c56b89f3156e2b7c07783c3081e0a1a12ac00f0a22144c5c18b7f001e14442898255170616e45cb422b805a112c1b288d30d0208ac4fb871713a508ae016892b04b60054007800d08d614442898397103e14f411588b8850f0e6c400427991f222a425688fa84b7053428a825a84c707dc4d5425b8f4a16d40068b0d0f720bfc17e81d903de26aa12bc23d093220e212ac00f001a0d5c1da8814845716742dc8368844302542858674828f11f40dc847681a319e4385409b903610fa046c91311ce095c046822b11b6088404d89150dea130c37d861d028e232c460409b844208ac46d809b011a244c47382570c0a130c37d861d04aa238416180d116a6228212ac60509861bec30e81468443244c04d808d04420b0c47082d7122a239c17283d2844302344738221122508ae04d808d11ce244c168822b0443244411082628457026c168808d1226239c12b891104c618245a8886d0b4e095418288a105ca2dbc470409b811a244c473809b122a18142b682570b461814115409b912e023448988e71222096c04d88fc84b7088430482570ae208ac2d04221896a08842c289048443127c26084b5095222c4482890b0292145423c409b8c12095c04d88db056222c4115866281370fec1f3886d11fe027441a408d91ce244c04d8897011a245414988e11786234417385bb051a1bd4110409b9226239c0468915051a1bd404d8b5111b60a3c4708bc30b7623441738221844224142b78910844314542f2409b9226239c046891510da026c470828f11b60ac402188b08137023448a86f51786234404d88db0562162c458409b84f20b9c12b86fb0c3a0c2a046c28d04ae181415682a7052a225c46d88e1023221b42c588b104be08840a2808d14f223f42a9825b050e1be4450861b0135162e1468257117e24142c5814f0452023447e825b0df21bec30d861d11ee234448488a10137026c59f48bf84ae22fc37d861d11ee23444848afd114124265e18909122a0ab444b46638cc62442115c6fb0c3a08aa158c2d30561242616180d091ef0b9c1854221828a0882475c26503d60c6a465c2e706091bd630489108adf095c18586f50add23064708bc311a1224e01e835a90f3007c007808e906b15cc41a482384ba0b1c18d481f8a7a05c42a0416f82de1264196802a88bb2b0422e8a388fab0a6c43c476f81c203bc50a470b81021dba368c5110a260e5a285c50b01211a1e0de88de8cfb0d843f2455d8aba14822b3c4030fc915762ec85db0e3508962c4822488b3018420983c3018e1a0434386390c662c745b24451847a08c40c743c788b22c021dfc3a10b9a1b44476437b88de0db433e4369876a2e5a01fc03f09260d621a8c39f103d0d3e074841316c50cd613385ae85070bcc39f4273876201fc1e34263860223ac55242078b06098a068c0d1050502ae0558908840308140fcc03312c5067e28d81b908f9027e1b0804080671f54102895312fe159c49288c1006601d44b9820306d224ec4a281a50242248c18f81f911ee03c402a862b0c46189c31686590d1a19b42ae820712da0d8401a8201066a182c2288671130621f4241834f06a20dec1d4809f033e09cc1df467189de0eac33842078e16260c4ec897680671f544bf895311961f544bf89530406159c1b4893b128a06944928205125600cc103896d06c210e44b9456792f6254c4a2831f040a08ec11788c10ace2494103803b0cfe1bf45b080fb18b2260c49884ef075a10641c189e70c7e1a042f98823125600b449d4567840a23043ea897b12a625fc2b3823b093225b44928945063e21f44c183ab0d2223dc4b9488189e214f23b3c54b0ecd1f5603c89528e270e7c2b1c1a517fd08e608086e8840b254c11c8925040a25ea2aec1c703aa1f544c14205912624ec4b98945040a24c407483a3034a015431586230cb203ac03a83170aba260c0ea8b5503e625dc4b681bb12ba13a44bf455d8faa13bc0e38b5512da25744bb40eb8c7203aa102cb8b040a0404461896d12ee24ac374897311020c843f989830746188c4ec89448a87171c3894239924a127c4a985670ac608ec11c855d03aa2d5424c8b050a85157624f855d128a25b44c189730f420e8c47b85c90d1d23de20789768de7223447588f68cf7045402b455d8aba0d9c46c45a78cf61bcc2d348b78a7e17c237bc6f7148d12be45b84ae923329f40d68a4e916b07044d547ef80ae26aa1a1c3a706851ca61d387ee8d17015c0ed419983520662344c03f1881) (q (ReplayFast.packedGroup 6 0xaf43a585c5023a051c19384c5064e0b340f5899d0e221d5c02187088e23030438880430ed90b36193878d0eb203044ce42bd8572051c2f1811b004e0e3408a80d7002a047415c8147020a0c9c28688550e9e21942d285fd01220fe442f42bb90a6216c2fb88548573051c082838d004e0c5c15c82c7059a0aec16780db0db20c9c0c48a550e9d0ae608d82b9002a009c4d08317028e0e3419380270f7e0af406d872e8f7f0ae441b8317028e041416f87bf0f3e17e413087a28f7f0c9c48c42b9862e051c1c68327004e0ae416480db0f7e1cbe48c832703121cba3dfc2c905960c5c0828015004e086c51087bf10db02ec1fc8090906f051c1c68327004e21b43cd811b10de0ae406d86d3043620da437c11d002a009c047838d004e20dc08a80d690db0e3401382c7059a0aec06d86d9106f1d2441ac32703111b6600a8027023a023a1dac029002a16141da46d38da61b6240dc0430e4d20061c7830785e20c1a3f7c13114751f0627e87968f7f1e7c3ce86030f351ee600a802713411b665d08a3a898b2a5c0d684c514ad0c263c2881310820c243e545039076140c42a4369931a0da233dc32d064e00a400a847b08ee08740aa45c5803a19ea133c267071e0e3436c85c506351c6e2fe883e8df3161c1ea46f58f8a1f242fe87ce8dd7010c38a46cf8d9e04ac09687be8dbb0414194849d09961fd4352c34907de1fb2331c0db031117ee3f284d5093917b624e84d5101912ae255881285cf0e8c5d3841305cd179e43185fb10bd141e2dd85068bcb130c3fc45a18bfe216a2b7c01d022a1fba24dc2fd03b908ce119849a89630cb419487f502261dc2253c849096a20da0a3c147064e29da12bc38f065a0ca412b4405823a010c38f4287880a0a1c42943fb88062032185c5990b6a1c6a14ec07f1399067e2bf847c833b0dbc3ba41478ade0c2c0cf820106520cb424a838f070a051c28f851b03720a740ce83fb1076128c2538853096e1df21fdc4a107f612a425b883e833b068408284b104020c9c54a8ac714be290c55f819d074603c429585e7174d0a761c783850ade067c10081470a3e146c1968329092a0c9c4238837156e0fec25a84b71091051e1c78385020a15bc0cf81470a421a94258830b06562e5c2f6829c89630ca41968495064e25844b485e512d50a762b78105033e051c352829d086b00a400a8b3b0f86055214ec38f070a04142b7819f028e14842dd8329065a125418583270aba10d426185ab0962218c3f084a9152a0a7408d875489630c9c2fe85a10fb607a425887b08b5721242fe884e8b430c9c2fe85290f0212b45634435820a15bc0cf8147071e0e14290830b10a6216c2ff87f9023610d43a444b1832614bc531414786520cb424a8327028e14542bf849d03d616844d983fb10a6211c143c4b10ef9067e185856f020a0e3c193832916fa16ac33189670dba0a1c2f6819f093a154c3dc46dd8ade0c9c2d5866306162a541c783850ac2146c55f8a430b8e10d41d18ba70c522c745858ac2833f0e3c1c2832d064e1c6c2da819f0a4116ae1c78b7d070a0cb41938329167619e436e823304d616ac24c871b0dd614f42da819e8dd70e14196832706562fb423e86ea8dbb0e3c1c289ff0b5e15fc28d4679845e15642d74663871e0c2c1c28663090614fc29e86dd095a12a4250883f0cf21e0236ec66309060c2c1c7853d0a7e0e1442984a3096220ec3be867983ca17b45a74663861615bc19683270652198c4d8887d06de12bc089881109821dd2331c38f020a0e1419683270652211c0898499131a207c41d85ed118a12745f287b88bdb16d45a4430b8ade04141c78327061625a42f68b7d12d517b6193832912c2166c2f2c4850a96211a2d3c349155915be082838f070a20742b7830b03760c9c2cb85991272157419381a51281168e2da84c2833b0684082883b0b461fe42d388530bfe216c2da895f168a06743e245a78cea15f43e2871b0b7606722d1c1eb177a1df409787c48adf01d4193838f070a20742b78a36893b127442a88530c0a1fe22d0c01d03ce2ca22b7c56f0209162e3a787490c061d322b7c1af064e125c2b780f10ba201543148b1d16162ad22b7c32715650676082828f0f1a1f5c30086090fc206743ed456d8b6a130c42d85ff10a515763d1879b0bfa1e72261c4c30c02182443145458bfa1eda288c5110c02181c432451190b617ec42a450b80921c7a261c8030bfa1ff2255c0490e4d127624e87ff0c061ff224ec6090c0e217a23cc4790c06181c3a6811b0ff911e63a7885f023618243ff4459874630542194435871a0c9c01380df086a0bdc54980e9140d10d61c68327004e037c07880e705ee283a064c27101910fee24f832d064e10d43bc84b9098220dc1fd8848886b0cb419384a9095a12843c083fb0eed101625484ad0f010fee2bf814687a705ac24e43b58b12056a114c58d04510da641d8777098220fa122c59b048209142cc81db0a890416193810515790c165a58c64835716b436e4105951a0e3c1c68385063a00741948079073e2bbc18289f903562b74082849f103a0104524895916521bf450f8725038e29c457884130dbd041618289f901760ca454681ab00f22bbc4c48201064e00741b78719008627043ba80570b662ca408283c503ca1a92182c32915ba0c141b480f5076a) (ReplayFast.packedGroup 6 0xfbc3b9857504a6164c0b2882d0fae0ec404e81fd05ca0a543bf822d0cc21abc14483dd0f8a0d242f68b3a8313205c42283311055051e3958045102d022e08283010939020641d8331104101de082808b032a02042be820b00ee037c0a3838f070a0c9c2f185dd0cde0622105c2bf010201dc06f8147071a0c9c013821d0416036c0c48015004e21b210ec10501160656288808b0572041440187ff0bf21fe2045c07701be005404580270102065420080970539065603b80df01160054013808f0579022e040807701be0e34196832b004e160c3b980db0115012602487848117020403b80df002a009c20383f9012220d2040c2b9020a127403b827301021f6c162802701be0e3406d8327161e1d8c060892f061616240ca408181160b1411182c10102080c2c4830a81170ae4082849d05721ff4162808b04020c2c2c285890fe2087425d84a309610b0616082be858b009c03b80df071a09cc06d8327058a0afc0c442c5820a0ae416687fd100617dc16287fe859b041415c84c30b42041415c84c310a5065606f8327065606542c387b907a909ce03b80df0572051c0828015004e09842618273059a16ec10588bd012e02044294273820a0ae413085e481170414045827284f70e34013827a859b179c30285ff10c9022e24f808b043a0b16160802700ee037c1c681470416036c41a42c1828e0ae408283270bc60b4c10d82c10da617fc3c942c184061624185832705a6086c36987a2843b087415fc07701be1ee210ec0770572051c193832b01021eec12885730bc60a345ab86f10e021c2c37c87e881030414193832b0bfe1be403b821d01020af603b80df053b0e34013883504f7098406d421d80ee0c9c0c48147064e27942f1807701be0e3401380db04fe0b144e881ad161a1e8a040c82b01021f3a105c5890b760b042ef408b80ee037c0a383270656178c105858707aa1ee4169821b0115082e0a3810500ee0ae406f838d064e0054013885309862d64587858901ae025c0c4419581be00540138097064e037c1c680270cc504b6024877c81171b4c3ce407784160ae40a381050052005404580770ffe178c16a82d7025a05540ae85850f8617742d187f8825b0ae403b87ff028e178c16b82bd0f2501de15c8147020a0c9c03b812d08f61fc422e85cd158a1fe425084b9096104b61938105028e01dc20482cd0a1a0ae413d81450fe208743b8812f025a065210ec4d109b21fd435287e4832b1e4c16887ba80ef04142e382b9093a04140a382cd064e14342e382b9063a0cac3fc83ef0fda0a74168821d057e086c203879307aa1f4c20187150a021fa453087e5158227941a583470856109403b8194853b0ae43fc8147064e00a400a829d120206dc21a815c853b04140148015053a17ec3f284d902b50a7601480150dba0d240ad84d10fe9022e1058147020a0c9c045850d053a0b4413d83f5036e29521fac327020a051c20482cd0c0e0cb4194814510761f141f7882d025e1df420183fd101a044c1fa44099476173451c43fd8806134440683f58692211a166c32706522abc2e68aa8853b04143038147059a0c9c08281470a1a181c2e382b90052005414e88ef0cf617b424e877d080e142a14ec327020a051c3038029002a09ec3e1815d1676060448c879a84f704142e3827385721272045c20b0572051c0828029002a022c13985e305aa0b5c13d815d0b0a15b42ee427b828e178c16b8105064e1b4c3ce86090f3509ce04582238572088624e81048117082c111827b0116088416886748443022c1938015004e0ca43e5829d04e6186426884d91096204c20383f907de1c9c1108827106601fc1a489dc84e7051c0a28841064e00540138581104e0fd43938273044201fc4f284550b52278a1fac32d064e0ca42d4840907ea044c4098833109612942d3429d8f96051c0a288410f0a04bc203827307fa12aa139c727064e0054013882704420a720a2c32d064e10ca045c147065a0c9c04587c30afe1e1423b84d5080e12aa045c1291082022c3e5857907f2209c20387270426199c35483ef04e620ca045c2d1028a022c3c284c5880612aa13dc223028e0c9c01480150f3e09ec262884102ba056459d818110aa13fc53e44c582520414196832b065210d43e184cb0afe127c3c2884b0a22094c0b285930ee605e43ee864f03fa0b9420383ef0efe1c9c04e8832886715fc23f427b84461e7c0a382bc8447082c0a381050bc6088c30082d505ae00a400a857d04f60574166c79b057b0c9c36942238416051c2f182d505ae00a400a857d04f605742ee85b5064e1e8c3e78223108a13fc3f7427b865a0c9c23b847f09ae2fb2111c57d028e17742da885a84170ae439c8105041613143a7420b84161cc415e874d0b060ae439c8147020a2d643aa86010e91082e15e874d05721ce40a38105071e0e1419380150656009c105824b059a1c1c04787090e9e178c2be828d07aa17745ac87410cde16ec3aa857b00fe0a2416c87350c0227944f089c50cc206841d08413044610cc13d86bb09d21aaa384c2b90e720414262c6070e910b3615e84070e990af615c8739020a18243a442b9857a046c15c8147020a0c9c2f1850d0e9d0af615c81150236009c1c680d7057a0bcc00a811d064e0b3418d825d011e0622166c11b004e0e3408a80d70572))))) (q (q (q (ReplayFast.packedGroup 6 0x4140b58022828b0cb4195814506d2166c04585851661008e023807705a60aec019810514860ed418588630046022c2d58529151e01dc2e2804082d705d4260857114860ed4185808b0d6216aa045c32d0652008c24a407d808e0e3c082807d011620040b581e9161a15020b5c16b0b8a15da0b5c0471002099418d82cf071e2df419683290a8214fc2da816b0226133416281868117011c0f0827b011605e40b780c1033e022c0bc801d038e0b220bcc59f04f6011c0f0801d03d607a42ae8b2918ce03040cf89a903261f5c2fe87e0818315143d7408b808e007406081eb03d22ca40458c6703d209ec0f0831702f21ebc3d887b70f5612dc2948181145505e613d81e102f2067e0cf81e710b5067e296852f108d022e03b879d096e136426b808a82f328ac0c082bb0fb6064c4d440c1818205be17881dc81830074158408b8f2e0cc43ca407d808e01f41d7878880fb04143be85fd0f02101c3868403008a1dd2024ca8715021214545404781160e141c7804700920b1c290819f04410126023819f04ba19a40244047808e03040b74047808e041424e807d023a206a0b7c07d0f0905161438779108e1304424407f85de0a12023c19f008e0a3403f857f0b2e0cb41958327057215a4133808a80ff011c14680c1033e0e3c1c28029002a146c0ad81c5059a01fc5184047818205145f68046828b0c340234023871e0054011801d004e0ca440f816f0a79011e060838f070a011c28d817909aa01f410e40478182067c1938329028a011c1b784af033a0c24107880c808f051403e8046841f201c3de812f09fa28c2023c0c10f0a1f2c420824d0af204bc1078046861b067c03a81bd04410b4608982d0818301f406041fd83fa214c168c1fd108e128c41d42c5865a00a400a832b02ba306c28e41fd894e1284254883e81830b140608169033e0e3c193832905a214f40fe881305cb2a041b08a7685a3030417e819f064e0ae41c782c516fa05a404582650c1a076a0fec32d065207f2162c19f01820cb419487a910962154162852909362192162c19f15150306060819f071e150413d801d16520b143d787b70f5614a44d642c5871e150413d801d16520b14423885b0a5e0074164cb2913590b1613d82c5109e14b44d642c58a5626b2060c0c105e6022a13dc32d06520f4a111c16b03fb134c24c40c180fa022c00e8b29033e0e3c060885f044614fc2fa40c1820a21542f4859f0236045423c827b0eca07f43ee80c11331090e11a8243031d088645a8076809301f40248864833f067c19683290442127c08982c9058a0b44254807d10bd0b4e1948c1e858b0b24194832d033e088424f8113058a0b44250807d10810b4603e884a859301f442a42c5871e0e14196832702f215fc0a4852108ed08860cf82c504420b340f5808b80fa022c3ff4221833e0b240c0838f070a0b1428d8077044207ac18b807d00ea22ac3cf4221871e0e14162851b0442022c1684221833e0b2426c822085a30ca461387e485930b14164819e859b0b343cf87c10f350b36281850109fe2102164c329065a044c1c783850a36022c03e88550ffe210442581eb03d21e7c3d9853f09fe14ac57942c5833e0e3c1c2832d064e0ca4045807d00921ffc43281eb03d20bcc29082c5022611dc29f85530be10b161c783270302133425e88b683cf14ac427419f80fa079a0cec327065212bc0ce4179865a0c9c0cf4047893e05e40b280471096133c40941e78116079c02487ff17262192160c3210ce10aae1d088ec85470aac15142bf8c0222ba15ec3a716450aee2be833483c30bcc0f042b98066253a03ec5c700f904de0d78136854b0e6c5b141118746105201cc03902210a86152875a853b0e8c481429b81ce1942144c1a909c909ce0d9859084a70c841e0422d8176311a0f3c07d0f0a007437e808b0ffe01dc42a838f070a0ca411685210a36079c29f84cb10be13040238040845b007437e833900ed087610e878484470cb4194830c843b011c409420b825e21120c4c043008e1c6204ec403031101fe36787770ed604c43b4407d811601fc04e807d02321c54201812d808a1f9203ec07f011602741fc87e900ee1ce421684070e721fa400a802706521c54048807d13d6100c33e407f813a01241fc807f062e15ba03fc11b004e005408e8091071a045406b85c50b4a081c3aa87310e821c1c3a5807f0e6a0a6c4c7409d820a082c110809d0c060454013838d0236035c00e8057062e0aec3b0858b0e9604b43eb420b820a15bc24e41fd81be009c1c680d705de07f414585bf00a21e8a0fec2ef14a5065639580430f110276024808b0ffa218c179809d04ba0654411831b0f3a0b24028874c832b022c3fe811b01161ff418b804910c61d3408a85c504f61d8c3a587db025b0304150899a813b022c3fe809d062e046c3a6804910c6022c3fe86d904f6169204ec08b0ade1ff2024c1050bd2012415d85fd0bf2217a024c10507f2027409680770806101c4098727066221043e18048825b04142fc808187f201dc2018407101a1c7c04087c30259027641385f91041022e1808105093a022c04e87c30f0a101c262409d811601dc420840310260cc41fc88268117022c1fc809d020a181c03b808107f50276082860706020cb419583290f8615fc26584070a2220843be871f108e) (ReplayFast.packedGroup 6 0x86401c815b00ae00945bc810d060906561b08a8300ea07ec0a3c1a918d904de0de8bea813f004c4d58277028d004e27881370402088c24f8321134a249c04f8035101622cc4d381bb0b8e01d40ca8013133d065623480e702c6264c39483bd05ce26da09bc13709e226ac4a98b5b00b22df405a860d032a085c18a80f7012601ec1de8a2f140a2a0c52883a3082603a45c4420f8746104c0748b70832b26ac5ad8137041e06541428212841f06fc15e89ab00ea28bc5028a8314a2239424b86e501d703ac3114137841e13c44d5895316b601645be860d04a213c44d5820f020206fc4a98b5b16fa015c00c82570cee14841cc824d089601d451789d714a2048409b425781aa037407a8421083e06fc230824c84a30c5405e807a849b0e245a68b08847717fc44f420f864228bc50289d71506294401a876f00c20e8c5934163824209c40d1816100c2058a07fc76f07e1004e27888b308d20db400980ff02062bd4271820f0fcd051e24f809f813e26c2009c469074e1e2c1b6833f0022004c0a38587107a16ec61d422396fa232204cc639164a1a3404c839c84431dbc329421d850615020e2c1bd038a009446f4213820201da107c48d1895082e0208ab683970bb40e541fd86de21fa0fdca5d14060b0c4e941eb8176064a0f4c04f00d200aa03fc12b00fe17820f3c04f1426041204cc379038e02620f2c87510e212d443b4127877201ca03ec04d09e2265441783b3006211d41d3852300fa04ac1218451024e20f20f0ca8702ee28ba0eec22f0476063c1344127824e112424882af02b9067605d819c838b086c07b8b78833f1d441fb882e833b0f446274195884225620c9c21b01ee2de40498025077a0ccc343418981ea0a0406c41878022288a0bcc4f3187d05d63478b8e82df0db43a8416d88e20cea0b5c65d0d39021603080e3010905a60dd8b668103075404088c882cf03c42434165907a1e2a0b1c61307022e6a0b0c0e300c20484138860f0c7a1f620acc2ff1561021e1068086828f12243214145837617645a7413b8256108a00ac0150da102ae00a80aa826300542e0412f802a0ad2096c015135d04ae00a8b5e823700540b64089802a0222089c01515fd041600a839681a3005409d402b802a00aa03ec0150a462d7c03e40c1835210e2050c00906fe193409a409d878610c2045c27100c230da040c59b190901fe2ab842280fb05640ab81270b1a15a203bc0f31781011e5e0854f084201fa019c25f02962fa2014c76f00a9009e04b83ff011d008e0b4853e803b0d8456540158046009c3fc8047002a00740138853005201dc08285ff10b600cc1854029893e0cb419485590b0a0b440a24027803a005424f8077020a008c023832d0652130c019830b028a161408981fc803b005424f8077008e15f420186790c320c2c169819d011620342568808802b01dc0118027002a1fc400e83f90fd20cc42b3401d804601f400a87bb03f6009c3f8808100ee0414023838f09861ff42da8b0f0b1e0944060875d0fd20cc43f283ed0fda02845ab87a5160a1bbc17182fd04ae20e43bf87a709a6058c3b84015804e020403e8077020a011c3048033013a16d4587830b018215ac2be88250f9220fc3b1833103f6092c174881107da20c42ca80a1023604ac424812f0f620bf400a812d02621e745e187db051e034403a82d70e9900560b48029002a05740f2801d0d1504b6023807700660c2c2be883f066200745878057008204b2097c1670a56072a096c047161e007402b89a282570cb41948222823702040828609008e01f4013809d161e01dc019830b0afa20fc3e4801d00ae008c1968329076a1e040978a4309ba2bec0fa89a2813b041430080770046130c1fc809c804f020403b81050046011c2c280330616130c20387c3004e18040ca408180461fe402381050102214c2ff885b161e1d84174807d0f8a092c5ab86fb04c218743eb828f06050306023838f070a0c9c195858707aa22f42f0884d0f7101f60828023008e080c2c4830b00fa1fe442d85ff0102214a03ec0470b12080c18581050046130c203840300fa18040a3407d880e008c0968714808716242b440278dd61dc2011c56f0046011c0138043075e20aa021c02700ee00cc08d8047071e0e14193832b0b0e0f5418587b907ee0b2c5de8043102d009e082807d0bfa0c5c02385e3002a046c0118047071a009c06088250e82101c283809101b61692060c0770236011c1c78385064e0cac1fc858707aa0fdc3dc8811177a2074169407d80ee046c0118047071e0e14193832b1042161c1ea83f70f7220341658bbd00870b4c40e85e28047008c202807c804701f4011840708060622011c07d0046010c08e87228047011c03e80770066008c24f812b020a0ef42b885fd02d605bc2c48787177a097418582590d0a03040b0816505e216ac08d859b0c8905be1d787ce82d7011c08285fd00fa01dc01980230256127c1d78b570de21c04109811d0e5504ae082832d064e04a45de816b02de161423f830b0a2a1bd4095855c82d704a419683270f9204bc095883f0f3a1614456402380fa011c03b8033020a0aec0118129177a05ac2c2816f0f9204bc41f416f82522ef408285fd075e082c37a416b82520cb4193830b08fa1bd4097871b1089008e023807d02ea01dc01982bb028a)) (q (ReplayFast.packedGroup 6 0x1ccc2da85550e8901c610084f116fa00bc10c803d037205cc01682770ac20e2c12687f70056056409e835d03ca082a025c02f0372051c01781b909e22df410082810206012c07c804f00e2073c08b404b805e06e405380750402034c02580d681a706e405380d3009719dc025828481a706e4278871d0722034c12d827b0b49034e5be895f1622034c40f81cf17be13da06bc1b907220a0c06b85a4850b06e4010428383720e4412d8b1101af01c406b4103850200bc0dc80a700ea08041c4810302ae19dc07c804b853215dc0254281805e06e42788b7d040205cc04780bb050605fc1e2803d05010a0e016820102aa07dc0f8801b063204341334281821e20a213dc07101b509a61e58b9684cf20a40f6425d829607da010c513001e2d24095802102a9096e14f88830faa21ea047c02d040205cc0478027007e02d212cc589168e08940bf826284af074c5a18ab083cb079412b84c11131095e44e84b91135088e0168c3d044505ce0168019004a019c1e281550432091c0f68172849b00b43fb824c837f00bc0dc81be849b091c01e83e1016a02b2111c02d16f22d7404b83eb004e0d5a081c4f116fa040c126822283cf079c28782a311ae0a5c46e4255809e01a401687f7032e02d40474251911a1bcc29c82bf0c0623d2126c1b90462072c112824982960e22111c1b907122d343c3821f03ed073e0bf803d0225045e0fb81f10632043408b81cf007a20a4123410380e213c45be81b907122d340ab821f03a6040c4c88ab0843f0f1433b822a80e313c45be81b900220094036807102aa05745cb817f078a07b412d41fb837211cc0a58b4703ed072e0e981ca83cf0c04148850e83972ac417981ee837f074c55882f303e505662788b7d0152074c0ac40a9815200f41ab419780d2013c10f821910a20bac17b803d025a0e220cac365058506362ed8522830700ec12a88d88003192c3188000824707543738b0f156100be0178a2f005e2694017800b175228f2017c02f00162a04005802f136a00bc0058417001600bc540800b005e2b2400589b50016299409180750376029a091c1a502420e8c566817701e20154315864b160204cc1e3844b041a2a9c43489e8805f00bc00bcbcb13562f2c00b404190a2205200bc20109e2122c41c888116fa1a9c24f89b100820d7436a8b7b002e00f439f8af5180a2e0c28b84de80972c34558402f830626ac0c1802f034a2942017c1831506012c1d38131081a300c01d818307462e2c4a98b5500b219fc2d9860d140a071c07d8a5101d2117c0cc805513ae01d4311802f01ee02d410b81228097060c0258a768307012c0c18177175226c44db835513720e8c278840f031a267c07480550c5618a43258b1d1756112c1b38194831b08041b3818c832b0e9c28d8543067506361d384f116fa013c0f389950a360cfc19d800d0b0e0d642478850809706340f0832f150e0d94025418d873e2ea40c1817706ca158c4d34183975226ea097c0f718b5048e31c8429011d02761cd87eb0d72027205cca8d150613845424099834a1fca03ec0ef013d004e533839d1429002e04c800b0246254c02c8b5b12ae183411a8013068a02e40de8315042a01f4257812f01d72a0c4eb8a7701de027c542407d80160264091895712a6004c03e40b98132002c091895300b22d6c4ab860d046a004c1a2807501d612bc24b80b9056e2a0c5288a0517e206a401c40b9950602e453b40eb833e002a04cc00b135609dc4d881b9028e004c1a284af0402026403a894d02d2073c49389b703da060c0758992830703bc04f89b88133002c4d58013068a09dc25789b1092e0dbc0dc84f10182269c4db81a901e2015443f862301e6267c13880988183269c4db80c11325051e0e9831103e504be07b8531056e241a091c1b9014d03ae016821b01ee02d45bb409f881e027a058c1a914a1027e1e182a48017004c1a280eb001612bc0f0804b94ee28bc543871314a1002e075809f00b22d6c009812f001603dc0c5895312ae183405a8315042e09b41fc80928017027c09784f1009a265420680eb00b22d6c009852712a6255c3068147049207841908a2f12a2255454389d714a2281401a876f034a0d8c09080610c26182c30b800b164e196431086970c7e0dc41bb804b171e17cc3fd81230162072a0a3c10100ae00341d3860d03ce0c5419f834307fe01ea097c3a701d6027c5ad8013028e04bc588818b03c201d40df8a2f14a228144728271114904be079812f0425051e0758a2f00260784541807513ae2944472820d0242065c3f940eb813e01645ad8013068a075443e8ab10932157c582409f935603ac00989a5137605dc04f413797ce303a075c20100260e9c075886108c604dc0dd831702d203dc0a28263039e06345b4823704be0f34049413780260e9c0758861089600bc03a83d101761b84299899f134a269c4dd89b702720e8c325862b0dc903ae1d3801301d606ec356844b134a269c4c989b7034a1fcc3138649027226ea075c01300ea14cc4d389bb134a264c0bb8121041a04cc325862b0fe626da04fc9a7136226ec4d2835f0e2500e607580548027004c04f8a5b02de29dc009809f14b6254c2788b7d16b601640b78a8308d618340c1813700ea08d41b08039056e02e60a38a508073296c235860d030604dc0ca802d0172) (q (ReplayFast.packedGroup 6 0x52027c3a302cd012e232817880830c84348402f87460d3a015c36511a9008e074876f138d003e03583cb025a0252005c00b001e2a0401781b9014e002c00789b4802b0edc00a402186ba1d442574017866a008a00ac0ab07c9003e00b80150042254c007802b18060c5449b402b9356008600783170029003e0178015037a0084278851f001e2a340178473002a003c0de802112a601043e684f1005617640858b7d102a15a41dc89ab00762e540cb812d0f1d01060178015037a1f34278804f102a043c20f842112a621445cb818c805700840178015037a2d3a007c02f002a00843e684f104ee05142b088c5024608045be8b9708e601041ef800f003e0e4c085845b0037012c021400f8f9a13c45be856108e601040a28b97118a06f440a892107720ecc0078353022607da007c4f116fa2e5c1ef800f037a0d5c00d807100de15040e9802b0516085416c407185aa04640aa84b7081501be0de8b0d04c208440e5404395ba26c44fc8083143d008e3e181f6804300842788023161a065c0df89aa804713c40108b7d002a144c2ec85db070e00bc0de87cd103e010c4a9856907be008c1218451055e2d741ab83f701aa0eea011c3870ef61d0c011404b95d60d9455e404389e200842a0881f16fa005428985d90bb60e1c01787cd085e074c100803d048e15a41f1806f00470d5c1fb83ba804300bc00a84f116fa0084101821500460c1c18b81028047005401781bd0042008c0218261024e0b72021cb3b00e1008e0178015037a0e2412e80218042008c1d380eb185629da011c02f004605fc00a81bd071204fc0a68201089613c45be8021074e0e2c18b8c0f01be03d401f85410056100c1288add17ee27e404e8abc807f0c5c16d82f90b7e009a015c1d303da00f40558356804f0c5c09b4023805e309400a4021802a03dc0108015005e086c0de8513044500862788b7d002a00bc10d81bd17ea0b8401380230041009e00a802f037a086c17082df05de023a010c07f005a025c0138b79007e2cac0aa801b0f8d005609584f1005e010c239804b005601cc4a98015168e008c010802f005601cc0218473002a2d1c278804b12a6008c03f83910146036c2d2825b00e901fe0088c2e802b012c599802f12a613c45be804308e61f340448513002a010403f408980e60224103804b13562d5454681730305022602584f10112028e4d5803b00ae0404098408980560222039c02f00e60864015804b005a07742788b7d028d01ce015804b005e00b40ee84f100e6008c0aa80250036320401387c716f1008e22882650045022614c807480e700bc021802b009600b40ee807309e201d4098829880e713c45be84730f9a2144175825480e30944546402b89e22df4017804308e611d402587cd0282054428b81f9008201c4599881500e604f4015407389e22df41dc80a500e62e5c3448235047e16f449b80ec80e3010c2788517009601c41198b33102a022410e803b05e2076a044c04300e2012c11984f10a2e205410e82f1022a1a2a038c04b027a010c0178149029e11d40fc84f116fa02ec08f809307ee02240544041809e0102021c0a30096010c228865f048600bc038895309e2008c12f89ab00ea00ec02b8677020203e40688298821b034c03a40a38096010c228865f00e2254c278802304be26ac03a803b00ae040407c85a502620562021c04b021a010c025895309e2028c05e815a8087010c02581150219056e5be8089048e061c1f986888087010c095c04b024d010e02584f1023e02240958b0f103e15040ef804b00e213c45be802f00862d340ab877b040e2d142dd80db0b4a079454340438f9a14645e181db00862052095c04b00e204ac103819504a226ac5aa853b030504ae03884f10a360e9c1c3815b005e012c08f808916fa217409580a9080605c2054c12b09260d5c05483ef04d9040e08189aa830f00fc054415b97e6056a093cb95135503560088c3c81a3013428c812701a1010e03f810117b2035420f85b90412010c0c34197811230b2098c95f176a2c42093c1270261065655289fb03ca2baa0c7c0b914ed05ce29d825082b7258c4bd8931125601d40ca897282b30a9c442888b052a221a0a3c937135504f601d89aa82570d6c1f68358822f16745fe410f98060912038c04b00e2043633f89aa80e3043c038410380b21832076c1db0a8101c627880710112012c61689aa81af10f403a4071809601c4101802f043226ac2788b7d005e035c033824703ae124c29f40d7809a00b43fb86a30499008e1218023031d01c6278802f009601c404480d680e300bc2788b7d01da01d401687cd09f6233c05d844f10f22de4049843d0032009403583e91622057447580710a32161c095856881db00bc01688e902b5035e118823d031e21740ec89aa81130bfc17d854080472c0c0114071854e2224443888b05662212025c02f0372012c04480710396095c1244089809600bc0dc80a703f60222069c0f101da27ba044c1b904b20e22038c04b005e13c45be8201037205cc05d8219007a01c4044814b01a6099c0f84089840213c45be802f043200f405d81b902e600b42b0838b01121fdc09e82471052034e08681f680e308042788b7d005e012c10c803d017606e40b9802d014e01d43e6819701222c441f4843d00e204b4134871d0e8e) (ReplayFast.packedGroup 6 0x2a61828246814b029437240a787ce2e02052cb130e79028e20c8040813f246c2fa409d8a46045c37f4097874e13d4421816c812b04044ac84110425023e074841309de06a413884bf019d022649a80bd025d020e1d3878b0f6a0cea034c069005901fe18b810100f601745a58c0b00322f42039c4ef162a1fea037c3671701014613f80b4808f1a6c3118bb2808703bc2e687f318c618a41c08c8a807b0c5418782468067151c390402d81ee119a012ca3f041a27ba00ac025002900ae1d18032804f13cc27a8164803b081423483c906da006e2cd859709b5004e0d480c8801f004c007801b156a2b54013807502022e2c534801d035210e44f880bb0079009e4bc8977150a040418b816900ba2e9403d401b8026003c55a8a1715aa006c03a800b15c60a6c534401b95aa0e6c0748a8500162b8c4bc897702d2010c53481c70c3e290200bc121034a2a440cd4013804e006c5418013002e003c528840f14ee0e6c54083ad0bd613bc2e486c10dae10fc5c885348037003c00b8201004e00ac24b802d00ea011c5338a65009e006c3598a270d1a296c3d08a6a808f0c7c1d6811103522b2401a876715ae296c51f8289142a0404023840d12b2034c02a8b270c56017c32c826e808f040458a86de805b125c00780170402009c01580130bd6002c0b48073176e0dbc257891080572a9c0238a5d0ece2ada013c0130402005c2f5800f0076009c541840f0db613bc5284027807617ac0058935181617d4013802b00e9009e18c81bb062623341358051172a009a009c06f00ea004c0168017001e01fc05880b880ff0c7c03a807f073e0eb452d853309c22b245338a3f06c200d40908289142a020c206895901a6015431586230cb21a343d68804810713bc33585c90a5605d2037c00f092e004c016831f0402005c037807314a22a0c24b8a810e2e1a0420785c90d1e0c7c1d682e5006a201403e852b13ae1b7c05d8193145d01ce0dd8169180a07340e8807312ea1832039c16903a207340e381bb180a296c03989490c1901ce207831f075a1b7c49e860c80df152c4be806e802701cc03a800f005a0c7c00b807f002602c40c74013873e01d45c58a5b0a662d5406b805509c2071c009862280ff152c56b811114d501ce016800f002e125c601803b063e08042f5806f00e62944541840f063e0eb427786990d8210ec1b58a9c80e724d40dd8c0480df152c1d6800b00222b5c53581690086103c0e386df148500b61008017001e002c53b802d008f296c51b8a5d075a2acc2078047154e0c840378071822201d2037ca5d00d705a424b81c70dbd011e52e893517162d540c28a0d038e0c4c03a8497033100ae5ca8b550cfe227c08a88f105520ab414988cd123e2f0c471401780160804545802b00ea002c55d8a6f0352005a015c00b001e29bc55d8985037605a424b81cd03a2010c52386f7024200ac6038ae8808705a40e881cd129a1832000c20d034610640b0827101c61f6432080010c7900f60798047023d003e00789aa806706bc264400f937226dc20789b1063e125c100800f0016269400d89bf00ea0eb40b481c70dbe269a00bc01715b5006e0d784e08023006c543400f9356002c0078011037211ac0c08c05165a2aac61281f1024a1c12008c1b9001e002c008882f1032161c2db84f30bc230940b4817b03c6090441e4011807a003c008800b00660c5c03a89b1063e269c4dc89b7022226fa019c1b9092e2d340f981c7006601d442b8042802306e401e8b4d001e004418b831906221e1c0ab817b18ce01ac115821f0ab615442f04011801e002c0dc803d169a07cc0fb817b02fe078c17a82fb00d603740378011004a08940ae406f81ea0362035c9b11376267c03580e9177101ae1b289b91326027c4db404389f2267c0cc89a6807b11d4225800b092e26c44dd8365063e0cdc34089a7137226dc4ec89be806702ec0e2402d956e152c55d4027913a08ec448401789c22b8a007c00f129626aa007c9ab1382003c00b81b9071211d40058473066a2e4c01380210415009e0dc838908ea0dbc0058021004e152c4df4027921a24442fb890e802f00cc00b401b8a962a2a00bc9ab002e002c0f98bb704a2270200bc38908e6005c4d5400f8066249c1c48465004e006c005800f0cbe1c74188806a801f26ac0138319062200f438e838908e611941c8800b1726006c016815302862d1c08e81e9001e1bfc39d402d804e0c64188803d0e3a0e24232800b003601fc0f886c911260d641f0835d023600b41c4847500ea03044d84027804e00fe2cb859904a22622013c027006706e44d5402793560e2423984650036002c38e81f702fe1864019806b047e009c1288b3703e5009e55281e705ea07ca00dc027135606f41c4800b08e611d46088317095e006c2fa803f0c32052c12882e101ea010a01fc31704c5009e01389ab0b32165c18b82511251009e4d5803f09ea06f41c484730dfe0e5423284750016304418b801b00d6009c3818153042a1b240f1803d06b60edc3fb403f935606f4290838b071211cc23284750016304418b801b00d6098a00dc317071208c42d7806f03de089c01f82db04a209fc00d406f846208fc18b82f5166e0b7412880f5003501ae09f817f0e1e0f140a680ab1125008e011876f13d5011e079804680830eac02040158022)))) (q (q (ReplayFast.packedGroup 6 0x1a41b683a50402006c4ae862300aa040c06b80e9005a0f4405d89750032019c00a81ab081500fe01f8a6915c22b940d6801b142e2b54074841300b7173422c404b803603fa01fcacb006a0c8401f800f15c900fe0348a5b148229a400d8a170902007406a89f0806308040dc8031105e05bc0c8804b1079009600d8a0313fa009450d402795f201a2012c0d11431006e00d823900d1006e012801b00e6009c034802500e600fc086849700362e2c257810100ea016c03f8ab714ba2aec5538abd0ece2ad202dc9f913a606a402d407f80fe31dc0d48a6700fa29a203fc6230c4e1a3433680c700da2b6a03dc10100d101ce03d8068807f24fc0348101007e1ba45c58025021a01cc0988adc80e701a408086e91716009403a801b00ae01cc02d83a30dc6299c56a8767159101ce012819f0a65016e02b80550c461a3403685d100d218a458e862b0cb22c2c02d807314d101b656b87a11591016e3148b1d0c461a343168725025e2c2c0108acb15be12145c7405795b629bc57185d10352103c078403f80d2040437480250036009e09f810d00ea030402a862b0c521a0c58e805700b601b40138273007e29ba036cadd15d600cc578405d8cfe01a2012c0690472009202dc9f913e20aac4f7405180d20fdc0534045834a29aa012c069004a25e403f4027884e2bb42a58ae6804b01a400d807f00d204ac4c4897d130a1d9c4a4401b80d208040808b8b01021c9400d802500fe2524095897512f2261449e84ef034a01cc19083a3081e174a012c06900a2006c100808117161c9403a810d004a02bc0138add15ca27e452483a3081e021c0d7813d077a04643c58aee804f01a4012807500360804080805d00da016a012c06900ea08040408b8b004a2b745788ad315ca0c840888a70804b01a403a805100360804040806d015202b456a8adb13de009413985eb15b2003c3c5880f004e0db445983f904520f3c31b808d008a219a056c069003601d4028810d0402020408085d100d20e8c03a853301e201541be840f0c56188c09b8a6915c6196403940a980d2006c03a806d0402040402e831906221832036c97512f200ac49e405180d2006c100810100a202ec079898912ea25e449e811f0056175a02bcaef15b2121c570403f81c62cba00dc0690302006c0e8831103e9006e034818114b6040402e8201010217d400d8c0503e2071c02b82470b3a04ac4c4898112f2044c4c2401b80d206041008081020201745c5801b006e02dc03680ad07de0fb4150401b80d20604612807514b6178c10080810202017400d846f029e02e401f8319048e04ac4ba8979130a0c84088403f807e02a200dc069040202042fa8a5b030230942f1810100ba2ce400d824706da0c642d6825102822af2089c5eb0a920e9408988a3122e1b5c21b8252828301e457741379482291c4ec8a2680b7016c5a54107808229b200dc01b020d04260fa81f3078a070a02bc069006e042402b40f181e21162023c3a5008d03060608074802701a40d48012809b0134034c9b7138204dc4cf8069001626f42e680e9088e1af43168146826f04dc4d88141127e264a0a0c9b9081e01a400589bd0b9a31f414e413780d2002c09b89bc813f06b40a04069937e027c09b81451362051c07780f101d2264c03a8069133d051e5d989a6828b18ac34189c10b9a152459789a6813f26e41d189c1013e01d4078804f0d7a18b42298054813f27040a389bb137226f44df8145013e1d441b389a70ece26d204fc9bf137a26e40a38145137627044d2809f06ba256c4c989a70a9606943f9862b0c961b1409c84a51175027e4de89bf1372051c4dd8145134a26ac0dd8177138217ac4d38767034a26d41b388c7013e229a0a4c3a7037a11d441788430a45051e4dc89bd028e05bc4d289c1005601d400e89aa828f26f40a2c00f1381050e0d684550b622eca009c39f00aa06643158623038e196431c801280232a245468011028313a463041038ede040c4f7413f87460e9456c4013975a004a09ecaf115a604ee2738321123904de03c89aa82632bc45728a7115a6103c19083a300820444575801d154904be5208a27147a291c20782c0818306a4060412d98d62a22095cc0312e1049e25781fc824b104c5594007800e0df4065412395ce2b341ed8ae8802300440058a87023b1534544411b8c7e18a45d84119957a0f0c4fc411389ce044a048c0910126019c6414117881e2db208ac3bd18a1044e2a48798821f05bc299410b951205bc51740c180ea06cc536408780ea03043968086812b104c07783a30c5e18cc31886390c521adc3ef817d0fe50146080805d012a03cc18b8051023d041620c827109de06a45b580cc820703bc07489c881f32b3c1608a6c81db0e8c5a0403d807a047a06cca6515a627a456480d91599033e0678a8c81d729c435982aa81b313a40d680d881c7173c2ea8adc81bb15341df40db81ee149206cc54d18c503560b1807481a704ec08240d188aa069c09c40cf8a9a2a1a050c237019d023e1d1808e80ff230c03f401381ce004a00fc3730141005600f8014819f08bc18240c988420622021c549008503061d188f2810f04340438074817329b403c8a5c816b2adc03c8ae680ef17ac42c405180a201da044c935045a029c04440ab8d6a104c5518af680f7025405d831700f5) (ReplayFast.packedGroup 6 0x24d200ac1ad176618ac31186590c722a62009c069000e000433f80fb16aa071c00d8075002a0884009802909de06a4045801f00360e8c50a402980d200045aa81c70cfe03ec0038075002a004c00d8221040224d45018a6900c2265c31f862900520e8c5334029863209e463b8a2703421f4200ac06900ea001c0008b55038e006c06b8015003e299c53480290d66121c538402980d2001c0008a69075a19fc07d86a10047045c538401f803613bc0d4819900aa285c50a862b022219643c140158732282424b4013803627c44e48221020a274a003c069000219fc07d8b55038e006c50e8a6f000e01d407381a90332004c1bb83991576022c50489f6800f01a457180010cfe03ec1008935017a2b6c00389f701ee085c0288092800f0e8c00d8a1d083229bc37685f30dee06b431e842f15da19b422584750fd62aea000c01b002a001c50e8ad1064200d456d83a30002016c4fb4001804601d407b801f0376006c0038a1d15b603a41d18ad1006a0c8400a8129000229bc37b8b27024e017c0164023800e2b6c571801500562bc2003c01b000e00540008023142200fc50a83a30082280a003c001002a008c392801b000e037c07480e700ea0c5c56487a1083a1a4c05786c3023e03ec01f8ad516da2b72003c0150002007c01187250052001c1d18ac8800f2b2c20c896f02ee29940d2812109de029402a80750c56188c18b81bb0c96196431c8611027204cc3fd86cb000e0c94191879108ae072407e824b02bd00a600a8001003e008c0bb8725064200d41a883630f42121434786950c4a18540148055034a189402a81a114ba0e9c5338a710a96131c22580aa805300d41908001002a008c3d0869703fe1a3c32a86470c7610741ba83a300a600a453381210d96031430b402980c605dc2f980cb019a00140328133026a15e4127844d016618d430d8701160e09c413a89470d3d008e56683210dc6008456f8ad70046188c0228054804727645354021803628640748ad6803f005400087250036008400f8ae714322b7c56683a503621064129813b0d1e03a4036401f80420054392801f159e04fc00d8a1b005e2b8200fc17700360e94332854709ce06c422a8acb1422142400f8419153d008600a8001003628745718aed15d206c422a8adb01d2037457840158e4a006c00a8021143a2b8c5688aed08320c84537804701d22b6a010c021002a000400d8029148a27f45208a3d0046290a014c021002a000400d803f0052048c5738a1915ae188c0748bb314d500a600d803f005200c439b8ac9006601d40ce80d8807f2fdc56a8419142900c600d8ae114362b3c017c419020d00a600d8029016a00bc5708a1b0832010405c402f803601e439b8125141900a65678079154d008e20c8736804304fc00ac01507462b6c00a83a300022b545648a670dc61d9c56e40158002006c00a80230042285c56f8ae3159601042098ad480431c9400d802f005228440108075011e2b22010c069005e00a40958001004200c45648aa70e2e01f434081eb13d100be00080210036261450e8adb15e2015c03a8031157601f4017811513ed00c610080310bb20522014c4ef00020084392801b00521d9c50c8ad712ba023c359807501da0ef44178c51156e01f44f940298036287c0518aea804713ec0008725003629a45358a6514de280c4a1894706421e8420c868f0d26189435a86990d8613b42758a6701d2015453885eb009e2c2c21d81b50b960f640b540158002006c52389fd148228f452184190082289a000c069007e000400a8a5b144e291c51e84ef0642008c0078a48804701a452d8023003627f4240801d139e043c20d4023874628fa00ac001002a00fc5768acf148a0c840c08c2514da01d40888ad8800300540148001004629b4240801d0f16274c03a83bd14ce083404a80848047006c5014001807e005401183210052000400d804b14360074021404b834a00fc00a8023064200a400080350832019c03589f5027e012a035c33d07322b644f680f880cf120400e80750d7e04444f74001803628745768481003a29bc4fb800100e900a600a802915da003c5784029802a006c0148a1b001e287a021c071142900a601180350642005401f8725083200a403a8043092e0292014c029008702e40078a7080530694090806b15720e7c07c862d0cb6185c02a80c30d95008e00a803f159e2b44011800f15a5008e532801b1422120400e89e90d7e01d200ac01506422b440118a3d0362006c50883a5159203a402a862b0d0609f4569402380f22a9c1d2846f06f629941a083bd15922b4c0d6804313d1005603c83a5007e1c9400d8015004600a450e8a0d13fa11bc1bd8a0306820ef450a8a1f035a010c4e4402980f213ec20c80290172011c0748ab2805310641d2802907a20d041bd844b1492291c51f89870a0900a620c801b0206011c1d28a6f14ce0f6c075402380f2006c51e8a11154e11bc20c8a650682008c0234015874a00fc00d81b1002a284456884e713ce188c2e18ac8802b06c41d2803f00360054014862300ce139c20d8c431429019e00d8035143a016e0258a6e802b06c401f801b002a287420c8adb15e203a402d4015836201e41d2801b09ce0054506895d1566188c2e1401589ce0e9400d801513920d042258a15143e2f243668504802b)) (q (ReplayFast.packedGroup 5 0x276400c40238072007c0058027081e0e6c011838309de0062011c039003e00ac03a800b004e1b0c08b80fb00460064207839b0dbe071c022402381ee008c100803d047e2dd4048401587521d7c1a64011868a004400a804d00360094009801f06c60e8c1d4805f005a002c1d3804910c224fc5c78443003a1a3c074862510e6015407b804e80bf006c009804d127e0074074814300310046008848100590046012801303620044074893f0039004600f8bb10c522c74155804280030004008405b8002047202cc0010259015e00080b080a7000406740518002042a027c00111c9013600081e080930004024404b8d8e01a2022c98b00d1010e0008a8c807f2364034403b970201a201cc0690002070201bc44100d100ce5e5806880631b9c034402f809a2652016c001151100a60008a76804f0004545402580022a0a011c00112ad008600089d6803f0004542401d8002281200dc001150d00660008a50802f000454040158002062a009c001145d00365948068800f00ec03440058a9201dc62140018002002c09f8069000e000437480fb0dfa0064005801b000a24cc4bc8981083201e40d6801308be259403a802d1259001603480010dd203ec37e800d00322d6c100808100b2002c00d8937169600540d08017003a036c0db803f0206015431586230c9618e401280cb0be600144f98b19139d00760348201000224dc18c86fd006e2d6c0ea800b0211005e034801503420804000893716b601645a580070dd203ec37e800d0032002c00d8ae114361bb44fa80db01ae2b6401c8074802b01a4100800103aa0164013808117c5004e073827102360332003c06900021ba407d86fd006e00645ad820103aa002c00d8949140629a453680b9126e10641d28319000e117c4e9802d0211001e1008001001629b44a481a1004e11b2000c0690036000433f80fb000e004c01f8021002e00544e98a0314d2299c2f983ad0c761b04011401780d20134000803b180608040098b5500360e6424b813f00de0d9c00e81bb07be236404b80830f6a034c1e7809c802b01a400384ef0036000410080130042040c5aa81c7126a005400b894d003d008603482010111007e0348201000224d411a803b1816300c18c801303762f3400d803f000e19fc07d8b55148629041d68a49176e17ac2a5885901350056034800709de006c000803f0cfe03ec5aa81c7003e00a401089fd147e03a400a402180d20004259803b181608040098b55038e24d418c801b1866195c32c86490c5603445d980210206061410b80a0805313bc00d8ae114362b6452283ad01d206943f1401f80d2004c1008001129a) (q (ReplayFast.packedGroup 4 0xaac63180750d66068407a8b850009001e004800700590026014802509f60024028878b077a002c1074009804a0e8c00f84190006009c00d8009002e010400c4009801200a41b387510026002e0d28018801300a400d80250746000c05f8027003e000401087f30dda188c07d868d0f42005c1b38031007e11143648565005d001e1d284fb00020084070801f0832000c01383ad003201640238bb30dda0024190862b01f6005c32c8031038e00d2001c0250052002c01680010042000c00e80e5000e005c02580150032027c021400780020084001801d01ca002c016801f081e001a001c01f081e002c0168001004203bc0018017000f0c841d480470031000e03d805c80030004008801680030004019800300020dac01d83d7006e0094021801f081e009c24180070bd6003429b4003801e0004001804b005a009c2a48042802b014c01c8ae6800300ac00a893f00b2009400e801901d20002006c1c7001900e602d8042806b00b454d8018805700440078895002d003e00780288023008c008802b10d600a2015c04300220164012802d0b9a007c014840f127e067406b845880470cbc007c039001e010a00ac03900510046008803506420094009801f00520e6c20783a900720d8400580270176010c2f5801507ae008c1de86730d02) (ReplayFast.packedGroup 2 0x4600940218001004203bc00f840f000601d42e8805708b1000e014801f0006009c2f58007003a000401080ef07460014016807b01ea032400c85ef0ea6067c4ec80130c460262002c007003a000c013801f0002008427383a5004a03bc021854904e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20830 : (runProg 6 (evenMask 217) (s20830,get4 s20830 0) p20830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h80 h85 h103 h108 h112 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u72 := (R u8 Z353 8)
  have u7 := (R u8 (R u6 (R u4 Z354 4) 6) 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s20830 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7321 u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2265 108),Z3273⟩,⟨⟨Z478,(R Z5098 u120 120),Z478,Z478⟩,⟨Z1483,(R (R (R Z7652 u24 24) u40 40) u104 104),Z1483,Z1483⟩,Z2593,Z3632⟩,⟨⟨(R u80 Z752 80),(R Z5775 u120 120),(R u80 Z752 80),(R u80 Z752 80)⟩,Z1606,Z2768,Z3875⟩,⟨⟨Z1028,(R (R Z6620 u40 40) u104 104),Z1028,Z1028⟩,(R u37 Z1885 37),(R u121 Z2975 121),Z4304⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4608 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1354,(R (R Z7489 u24 24) u85 85),Z1354,Z1354⟩,(R u101 Z2322 101),Z3351⟩,⟨⟨(R u27 Z531 27),Z5276,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1510,(R (R Z7709 u40 40) u104 104),Z1510,Z1510⟩,Z2648,Z3668⟩,⟨⟨(R u1 Z836 1),Z5872,(R u1 Z836 1),(R u1 Z836 1)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2803 u120 120),Z4110⟩,⟨⟨Z1095,(R (R Z7062 u7 7) u110 110),Z1095,Z1095⟩,(R u37 Z1913 37),Z3074,Z4366⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4688,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u91 Z1389 91),(R (R (R Z7541 u40 40) u104 104) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u57 Z2490 57),Z3447⟩,⟨⟨Z621,Z5443,Z621,Z621⟩,⟨Z1533,(R Z7756 u110 110),Z1533,Z1533⟩,Z2665,Z3752⟩,⟨⟨Z916,(R Z6412 u85 85),Z916,Z916⟩,Z1762,(R (R Z2856 u103 103) u120 120),Z4156⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R (R (R Z7151 u7 7) u40 40) u104 104) u128 128),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,Z2134,(R u121 Z3149 121),Z4450⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4726,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1423 91),(R Z7594 u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2568,Z3563⟩,⟨⟨(R u6 Z676 6),Z5671,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1552,(R (R (R Z7809 u40 40) u104 104) u111 111),Z1552,Z1552⟩,(R Z2698 u120 120),Z3830⟩,⟨⟨Z936,Z6536,Z936,Z936⟩,(R u4 Z1822 4),(R u121 Z2940 121),(R Z4240 u120 120)⟩,⟨⟨(R Z1198 u85 85),(R Z7251 u110 110),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u108 Z2205 108),(R (R Z3207 u110 110) u128 128),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7345 u40 40) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2269 108),Z3282⟩,⟨⟨Z491,Z5124,Z491,Z491⟩,⟨(R Z1498 u85 85),(R (R (R Z7664 u24 24) u40 40) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2621,Z3639⟩,⟨⟨Z761,Z5780,Z761,Z761⟩,(R (R Z1630 u16 16) u24 24),Z2776,Z4056⟩,⟨⟨Z1037,(R (R (R Z6628 u40 40) u104 104) u128 128),Z1037,Z1037⟩,(R u101 Z1892 101),(R u121 Z2979 121),Z4312⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4618,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1358,(R Z7498 u85 85),Z1358,Z1358⟩,Z2339,Z3376⟩,⟨⟨(R u91 Z557 91),Z5373,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1514,(R Z7735 u110 110),Z1514,Z1514⟩,Z2652,Z3713⟩,⟨⟨Z883,(R (R Z6168 u7 7) u128 128),Z883,Z883⟩,(R u101 (R u65 Z1698 65) 101),Z2811,Z4118⟩,⟨⟨(R u6 Z1103 6),(R (R Z7105 u7 7) u85 85),(R u6 Z1103 6),(R u6 Z1103 6)⟩,(R u37 Z1969 37),(R u108 Z3092 108),Z4402⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4700,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1394,(R (R (R Z7545 u40 40) u104 104) u128 128),Z1394,Z1394⟩,Z2537,Z3491⟩,⟨⟨(R Z639 u5 5),Z5476,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1538,(R (R (R Z7770 u40 40) u104 104) u110 110),Z1538,Z1538⟩,Z2673,Z3775⟩,⟨⟨Z922,(R (R (R Z6420 u40 40) u85 85) u104 104),Z922,Z922⟩,Z1773,Z2861,(R Z4176 u120 120)⟩,⟨⟨Z1161,(R (R Z7180 u40 40) u104 104),Z1161,Z1161⟩,(R u108 Z2145 108),Z3166,Z4460⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5009,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1428 91),(R (R (R (R Z7607 u40 40) u85 85) u104 104) u111 111),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2579,Z3572⟩,⟨⟨(R u6 Z680 6),(R Z5739 u120 120),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u27 Z1559 27),(R (R Z7813 u40 40) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 Z2710 37),Z3840⟩,⟨⟨(R u91 Z967 91),Z6556,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1847,(R u121 Z2945 121),Z4256⟩,⟨⟨Z1232,(R (R Z7257 u40 40) u104 104),Z1232,Z1232⟩,(R u108 Z2252 108),Z3211,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4580,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1330,(R (R Z7362 u40 40) u104 104),Z1330,Z1330⟩,(R u37 Z2281 37),Z3323⟩,⟨⟨Z507,(R Z5144 u120 120),Z507,Z507⟩,⟨Z1502,(R (R Z7689 u40 40) u104 104),Z1502,Z1502⟩,Z2633,Z3645⟩,⟨⟨(R u80 Z809 80),(R Z5785 u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,(R u80 Z1640 80),Z2784,Z4076⟩,⟨⟨(R Z1041 u68 68),(R Z7043 u7 7),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u101 Z1901 101),(R u57 (R u27 Z3012 27) 57),Z4327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4640,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1379 91),(R Z7509 u24 24),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2351 u48 48),Z3415⟩,⟨⟨(R u4 Z567 4),Z5381,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1518,Z7739,Z1518,Z1518⟩,Z2656,Z3724⟩,⟨⟨Z901,(R (R Z6262 u40 40) u104 104),Z901,Z901⟩,Z1726,Z2827,Z4140⟩,⟨⟨(R u6 Z1114 6),(R (R (R Z7129 u7 7) u40 40) u104 104),(R u6 Z1114 6),(R u6 Z1114 6)⟩,(R u57 Z2067 57),(R u57 Z3112 57),Z4412⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),(R Z4710 u120 120),(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨(R u27 Z1398 27),(R (R (R (R Z7570 u24 24) u40 40) u85 85) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2551,Z3512⟩,⟨⟨Z647,Z5550,Z647,Z647⟩,⟨Z1543,(R (R Z7774 u40 40) u104 104),Z1543,Z1543⟩,Z2682,Z3816⟩,⟨⟨Z928,(R (R (R Z6461 u24 24) u40 40) u104 104),Z928,Z928⟩,Z1789,(R u121 Z2930 121),Z4186⟩,⟨⟨Z1182,(R Z7217 u85 85),Z1182,Z1182⟩,(R u108 Z2158 108),Z3174,Z4470⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5082,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1455,(R (R (R (R Z7611 u40 40) u85 85) u104 104) u128 128),Z1455,Z1455⟩,Z2584,Z3589⟩,⟨⟨(R u6 Z691 6),(R Z5749 u120 120),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1584 91),(R (R (R Z7817 u40 40) u104 104) u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2729 101),Z3859⟩,⟨⟨(R u91 Z980 91),(R (R Z6572 u40 40) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1873 37),(R u57 Z2949 57),Z4272⟩,⟨⟨(R (R Z1250 u72 72) u120 120),(R (R (R Z7267 u40 40) u104 104) u111 111),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u112 (R u108 Z2256 108) 112),(R Z3259 u128 128),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4590,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1347,(R (R Z7373 u40 40) u104 104),Z1347,Z1347⟩,(R u37 Z2291 37),Z3331⟩,⟨⟨Z511,(R Z5179 u120 120),Z511,Z511⟩,⟨Z1506,(R (R Z7697 u40 40) u104 104),Z1506,Z1506⟩,Z2644,Z3661⟩,⟨⟨(R u112 (R u80 Z816 80) 112),(R Z5863 u120 120),(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,(R u80 Z1649 80),Z2799,Z4084⟩,⟨⟨(R Z1063 u5 5),(R (R Z7056 u7 7) u24 24),(R Z1063 u5 5),(R Z1063 u5 5)⟩,Z1905,(R u121 (R u91 Z3038 91) 121),(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4678 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1383 91),(R Z7525 u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2401,Z3441⟩,⟨⟨(R u80 Z603 80),(R Z5412 u120 120),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1527,(R (R Z7745 u40 40) u104 104),Z1527,Z1527⟩,Z2660,Z3746⟩,⟨⟨(R Z909 u2 2),Z6364,(R Z909 u2 2),(R Z909 u2 2)⟩,(R Z1737 u2 2),Z2845,Z4148⟩,⟨⟨Z1134,(R (R (R (R Z7147 u7 7) u40 40) u104 104) u111 111),Z1134,Z1134⟩,(R u121 Z2109 121),(R u121 Z3137 121),Z4426⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),(R Z4719 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1403 27),(R (R (R Z7580 u40 40) u85 85) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2557,Z3524⟩,⟨⟨Z668,Z5611,Z668,Z668⟩,⟨Z1547,(R (R (R Z7805 u40 40) u104 104) u110 110),Z1547,Z1547⟩,Z2693,Z3822⟩,⟨⟨Z932,(R (R Z6501 u40 40) u104 104),Z932,Z932⟩,(R Z1814 u103 103),(R u121 Z2934 121),Z4196⟩,⟨⟨Z1194,(R (R Z7240 u40 40) u104 104),Z1194,Z1194⟩,Z2181,Z3193,Z4502⟩⟩,⟨⟨⟨Z469,Z5089,Z469,Z469⟩,⟨Z1467,(R (R Z7646 u24 24) u110 110),Z1467,Z1467⟩,Z2589,Z3615⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5756,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,(R u91 Z1592 91),(R u101 Z2740 101),Z3863⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z6612 u40 40) u104 104) u111 111),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u37 Z1879 37),(R u57 Z2955 57),Z4296⟩,⟨⟨Z1254,(R (R (R Z7271 u40 40) u104 104) u128 128),Z1254,Z1254⟩,(R u112 (R u108 Z2261 108) 112),Z3266,(R Z4540 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4552,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7324 u40 40) u85 85) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u112 (R u108 Z2266 108) 112),Z3275⟩,⟨⟨(R Z480 u2 2),Z5100,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R Z1494 u85 85),(R (R (R (R Z7661 u24 24) u40 40) u104 104) u110 110),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2594,Z3633⟩,⟨⟨(R u80 Z753 80),Z5776,(R u80 Z753 80),(R u80 Z753 80)⟩,(R (R Z1627 u16 16) u24 24),Z2771,Z3879⟩,⟨⟨Z1030,(R (R Z6622 u40 40) u104 104),Z1030,Z1030⟩,(R u37 (R Z1888 u5 5) 37),(R u121 Z2976 121),Z4306⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4610,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1355,(R Z7490 u85 85),Z1355,Z1355⟩,(R (R Z2325 u110 110) u111 111),Z3372⟩,⟨⟨(R u91 Z544 91),(R Z5309 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1511,(R (R Z7710 u40 40) u104 104),Z1511,Z1511⟩,Z2649,Z3670⟩,⟨⟨(R u1 Z842 1),(R (R Z5923 u40 40) u104 104),(R u1 Z842 1),(R u1 Z842 1)⟩,(R u37 (R u1 Z1677 1) 37),Z2804,Z4112⟩,⟨⟨Z1100,(R (R Z7083 u7 7) u24 24),Z1100,Z1100⟩,(R u37 (R u6 Z1914 6) 37),(R Z3075 u44 44),Z4368⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4690,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u91 Z1390 91),(R (R Z7542 u40 40) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2516 121),Z3449⟩,⟨⟨Z624,Z5452,Z624,Z624⟩,⟨Z1534,(R Z7759 u111 111),Z1534,Z1534⟩,Z2666,Z3754⟩,⟨⟨Z918,(R (R (R Z6417 u40 40) u85 85) u104 104),Z918,Z918⟩,Z1763,(R (R Z2857 u103 103) u120 120),Z4158⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z7177,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,Z2135,(R u121 Z3150 121),(R Z4454 u120 120)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4728,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1424 91),(R Z7595 u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2573,Z3564⟩,⟨⟨Z677,(R Z5704 u120 120),Z677,Z677⟩,⟨Z1553,(R (R (R Z7810 u40 40) u104 104) u111 111),Z1553,Z1553⟩,(R Z2699 u120 120),Z3833⟩,⟨⟨(R u27 Z941 27),(R (R Z6538 u40 40) u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u4 Z1828 4),(R u121 Z2941 121),Z4244⟩,⟨⟨(R Z1200 u85 85),Z7253,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2211,(R (R Z3208 u110 110) u128 128),Z4514⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4574 u120 120),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z1307,(R Z7347 u110 110),Z1307,Z1307⟩,(R u108 Z2273 108),Z3317⟩,⟨⟨Z497,Z5125,Z497,Z497⟩,⟨(R Z1499 u85 85),(R (R (R Z7665 u24 24) u40 40) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2626,Z3641⟩,⟨⟨(R Z776 u111 111),Z5782,(R Z776 u111 111),(R Z776 u111 111)⟩,(R (R Z1631 u16 16) u24 24),Z2777,Z4058⟩,⟨⟨(R Z1038 u68 68),(R Z6698 u128 128),(R Z1038 u68 68),(R Z1038 u68 68)⟩,(R u101 Z1893 101),(R u121 Z2981 121),Z4320⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1363 27),(R Z7499 u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2346,Z3378⟩,⟨⟨(R u91 Z558 91),Z5377,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1515,(R Z7736 u111 111),Z1515,Z1515⟩,Z2653,Z3716⟩,⟨⟨Z894,(R (R Z6202 u40 40) u104 104),Z894,Z894⟩,(R u101 (R u65 Z1703 65) 101),Z2813,Z4120⟩,⟨⟨Z1104,(R (R (R (R Z7110 u7 7) u24 24) u40 40) u104 104),Z1104,Z1104⟩,(R u37 Z1970 37),(R u108 Z3094 108),Z4404⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z4704,(R u4 (R Z165 u2 2) 4),(R u4 (R Z165 u2 2) 4)⟩,⟨(R u27 Z1395 27),(R Z7563 u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2541,Z3495⟩,⟨⟨(R Z640 u5 5),(R Z5495 u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1539,(R (R (R Z7771 u40 40) u104 104) u111 111),Z1539,Z1539⟩,Z2675,Z3799⟩,⟨⟨Z924,(R (R Z6446 u85 85) u128 128),Z924,Z924⟩,Z1774,Z2864,Z4178⟩,⟨⟨(R (R Z1173 u7 7) u24 24),(R Z7182 u110 110),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,(R u108 Z2147 108),Z3170,Z4464⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5015,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1429 91),(R (R (R Z7608 u40 40) u85 85) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2580,Z3574⟩,⟨⟨Z681,Z5742,Z681,Z681⟩,⟨(R u27 Z1566 27),(R (R (R Z7814 u40 40) u104 104) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2712 37),Z3841⟩,⟨⟨(R u91 Z971 91),Z6564,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z1852 108),Z2946,Z4264⟩,⟨⟨Z1238,(R Z7259 u110 110),Z1238,Z1238⟩,(R u108 Z2253 108),Z3219,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4584,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1331,Z7368,Z1331,Z1331⟩,(R u37 Z2285 37),Z3325⟩,⟨⟨Z508,Z5146,Z508,Z508⟩,⟨Z1503,(R Z7691 u110 110),Z1503,Z1503⟩,Z2639,Z3647⟩,⟨⟨(R u112 (R u80 Z810 80) 112),Z5787,(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,Z1643,Z2796,Z4078⟩,⟨⟨Z1044,(R (R (R Z7045 u7 7) u40 40) u104 104),Z1044,Z1044⟩,(R u101 Z1902 101),(R u57 (R u27 Z3014 27) 57),Z4328⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4644,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u91 Z1380 91),(R (R Z7514 u40 40) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2353 u48 48),Z3417⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5404 u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1519,(R (R (R Z7742 u40 40) u104 104) u110 110),Z1519,Z1519⟩,Z2657,Z3742⟩,⟨⟨(R Z904 u2 2),(R (R Z6264 u40 40) u104 104),(R Z904 u2 2),(R Z904 u2 2)⟩,Z1733,Z2829,Z4142⟩,⟨⟨(R u6 Z1115 6),(R Z7133 u7 7),(R u6 Z1115 6),(R u6 Z1115 6)⟩,(R u121 Z2096 121),(R u57 Z3118 57),Z4416⟩⟩,⟨⟨⟨(R u8 (R u6 Z263 6) 8),(R Z4712 u120 120),(R u8 (R u6 Z263 6) 8),(R u8 (R u6 Z263 6) 8)⟩,⟨(R u27 Z1399 27),(R (R (R Z7572 u24 24) u85 85) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2553,Z3517⟩,⟨⟨Z656,Z5587,Z656,Z656⟩,⟨Z1544,(R (R (R Z7775 u40 40) u104 104) u128 128),Z1544,Z1544⟩,Z2683,Z3817⟩,⟨⟨Z929,(R (R (R Z6462 u24 24) u40 40) u104 104),Z929,Z929⟩,Z1801,(R u121 Z2931 121),Z4187⟩,⟨⟨Z1183,(R (R (R Z7219 u40 40) u85 85) u104 104),Z1183,Z1183⟩,Z2163,Z3175,Z4472⟩⟩,⟨⟨⟨Z455,Z5083,Z455,Z455⟩,⟨Z1456,(R (R Z7632 u85 85) u128 128),Z1456,Z1456⟩,Z2585,Z3596⟩,⟨⟨(R u80 Z698 80),Z5750,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1586 91),Z7849,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2732 101),Z3860⟩,⟨⟨Z985,(R (R (R Z6606 u40 40) u104 104) u110 110),Z985,Z985⟩,(R u37 Z1874 37),(R u57 Z2950 57),Z4274⟩,⟨⟨(R (R Z1251 u72 72) u120 120),(R (R Z7268 u40 40) u104 104),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u108 Z2258 108),(R (R Z3260 u111 111) u128 128),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4598,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1350,(R (R Z7374 u40 40) u104 104),Z1350,Z1350⟩,(R u37 Z2294 37),Z3337⟩,⟨⟨(R u27 Z518 27),Z5180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1507,(R (R (R Z7706 u40 40) u104 104) u110 110),Z1507,Z1507⟩,Z2645,Z3663⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z5869 u120 120),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,(R Z1654 u128 128),(R Z2800 u120 120),Z4102⟩,⟨⟨(R Z1065 u5 5),(R Z7057 u7 7),(R Z1065 u5 5),(R Z1065 u5 5)⟩,(R u37 Z1910 37),(R u121 (R u91 Z3040 91) 121),(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4680 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1384 91),Z7528,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2403 u48 48),Z3443⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z5431,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1528,(R (R Z7746 u40 40) u104 104),Z1528,Z1528⟩,Z2662,Z3747⟩,⟨⟨Z910,(R (R Z6370 u40 40) u104 104),Z910,Z910⟩,Z1759,Z2850,Z4150⟩,⟨⟨Z1136,(R (R (R Z7148 u7 7) u40 40) u104 104),Z1136,Z1136⟩,Z2112,(R u121 Z3138 121),Z4428⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),(R Z4720 u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1404 27),(R Z7586 u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2558,Z3525⟩,⟨⟨Z669,Z5616,Z669,Z669⟩,⟨Z1548,(R (R (R Z7806 u40 40) u104 104) u110 110),Z1548,Z1548⟩,(R Z2694 u120 120),Z3823⟩,⟨⟨Z933,(R (R Z6502 u40 40) u104 104),Z933,Z933⟩,(R Z1817 u103 103),(R u121 Z2935 121),Z4210⟩,⟨⟨(R Z1195 u85 85),(R Z7242 u110 110),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2193 u44 44),Z3202,Z4504⟩⟩,⟨⟨⟨Z471,Z5090,Z471,Z471⟩,⟨Z1469,(R Z7648 u24 24),Z1469,Z1469⟩,Z2590,Z3616⟩,⟨⟨Z724,(R Z5757 u120 120),Z724,Z724⟩,(R u91 Z1596 91),Z2753,Z3864⟩,⟨⟨Z1016,(R (R Z6614 u40 40) u104 104),Z1016,Z1016⟩,(R u37 Z1880 37),(R u57 Z2956 57),(R Z4298 u120 120)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7282 u110 110) u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u112 (R u108 Z2262 108) 112),Z3268,Z4542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4554,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7335 u24 24) u40 40) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u112 (R u108 Z2267 108) 112),Z3277⟩,⟨⟨(R Z484 u2 2),Z5115,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R Z1495 u85 85),(R (R (R (R Z7662 u24 24) u40 40) u104 104) u111 111),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2600,Z3635⟩,⟨⟨(R u80 Z755 80),Z5778,(R u80 Z755 80),(R u80 Z755 80)⟩,(R Z1628 u24 24),Z2774,Z3881⟩,⟨⟨Z1033,(R (R Z6624 u40 40) u104 104),Z1033,Z1033⟩,(R u101 Z1890 101),(R u121 Z2977 121),Z4308⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4612,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1356,(R Z7491 u85 85),Z1356,Z1356⟩,Z2335,Z3373⟩,⟨⟨(R u91 Z554 91),Z5315,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1512,(R (R (R Z7711 u40 40) u104 104) u128 128),Z1512,Z1512⟩,Z2650,Z3707⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6138 u7 7) u40 40) u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2805 u120 120),Z4114⟩,⟨⟨(R u6 Z1101 6),(R (R (R Z7087 u7 7) u40 40) u104 104),(R u6 Z1101 6),(R u6 Z1101 6)⟩,(R u37 (R u6 Z1915 6) 37),(R Z3076 u44 44),Z4378⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z4692,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u91 Z1391 91),(R (R Z7543 u40 40) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2525 121),Z3488⟩,⟨⟨Z630,Z5462,Z630,Z630⟩,⟨Z1535,Z7763,Z1535,Z1535⟩,Z2667,Z3756⟩,⟨⟨Z920,(R (R (R Z6418 u40 40) u85 85) u104 104),Z920,Z920⟩,Z1765,(R Z2858 u103 103),Z4166⟩,⟨⟨(R Z1147 u70 70),Z7178,(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R Z2140 u44 44),Z3155,(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4732,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1425 91),(R (R (R Z7597 u40 40) u85 85) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2574,Z3568⟩,⟨⟨Z678,Z5711,Z678,Z678⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7811 u40 40) u104 104) u111 111) u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2700,Z3835⟩,⟨⟨(R u27 Z945 27),(R (R Z6540 u40 40) u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u4 Z1834 4),(R u121 Z2942 121),Z4248⟩,⟨⟨Z1228,Z7254,Z1228,Z1228⟩,(R Z2222 u111 111),(R Z3209 u110 110),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4576 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1324,(R (R Z7354 u40 40) u104 104),Z1324,Z1324⟩,Z2276,Z3319⟩,⟨⟨Z504,Z5127,Z504,Z504⟩,⟨Z1500,(R (R (R (R Z7666 u24 24) u40 40) u104 104) u128 128),Z1500,Z1500⟩,Z2627,Z3642⟩,⟨⟨(R u80 Z806 80),(R Z5783 u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R Z1632 u16 16) u24 24),Z2778,Z4060⟩,⟨⟨(R Z1039 u68 68),(R Z6700 u128 128),(R Z1039 u68 68),(R Z1039 u68 68)⟩,(R u101 Z1898 101),(R u121 Z2982 121),Z4324⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4636 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1377 27),(R (R Z7500 u85 85) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2348,Z3380⟩,⟨⟨Z560,(R Z5378 u120 120),Z560,Z560⟩,⟨Z1516,Z7737,Z1516,Z1516⟩,Z2654,Z3718⟩,⟨⟨Z896,(R (R Z6204 u40 40) u104 104),Z896,Z896⟩,(R u101 (R u65 Z1704 65) 101),Z2815,Z4127⟩,⟨⟨(R u6 Z1105 6),(R (R Z7116 u7 7) u24 24),(R u6 Z1105 6),(R u6 Z1105 6)⟩,(R u37 Z1972 37),(R u108 Z3098 108),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4706,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1396 27),(R (R Z7567 u24 24) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2545,Z3496⟩,⟨⟨(R Z642 u5 5),(R Z5505 u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1540,(R (R Z7772 u40 40) u104 104),Z1540,Z1540⟩,Z2677,Z3810⟩,⟨⟨Z925,(R (R Z6448 u85 85) u128 128),Z925,Z925⟩,Z1787,Z2870,Z4180⟩,⟨⟨Z1180,Z7205,Z1180,Z1180⟩,Z2152,Z3172,Z4466⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5020,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1446,(R (R (R Z7609 u40 40) u85 85) u104 104),Z1446,Z1446⟩,Z2582,Z3575⟩,⟨⟨(R u6 Z688 6),(R Z5747 u120 120),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u27 Z1570 27),(R (R Z7815 u40 40) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2714 37),Z3854⟩,⟨⟨(R u91 Z973 91),(R (R Z6570 u40 40) u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z1858 108),(R u57 Z2947 57),Z4268⟩,⟨⟨(R Z1248 u72 72),Z7263,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u112 (R u108 Z2254 108) 112),Z3252,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1344,(R (R (R Z7371 u40 40) u104 104) u110 110),Z1344,Z1344⟩,(R u37 Z2287 37),Z3326⟩,⟨⟨Z509,Z5151,Z509,Z509⟩,⟨Z1504,Z7693,Z1504,Z1504⟩,Z2641,Z3649⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z5788,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,(R u80 Z1644 80),Z2797,Z4080⟩,⟨⟨Z1047,(R (R Z7047 u7 7) u110 110),Z1047,Z1047⟩,(R u101 Z1903 101),(R u57 (R u27 Z3015 27) 57),Z4332⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4646,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z1381 91),Z7520,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2354,Z3433⟩,⟨⟨(R u80 Z592 80),(R Z5408 u120 120),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1520,(R (R (R Z7743 u40 40) u104 104) u111 111),Z1520,Z1520⟩,Z2658,Z3743⟩,⟨⟨(R Z906 u2 2),(R Z6350 u85 85),(R Z906 u2 2),(R Z906 u2 2)⟩,(R Z1734 u2 2),Z2830,Z4144⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z7137 u7 7) u40 40) u104 104),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u121 Z2102 121),(R u121 Z3132 121),Z4418⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),(R Z4716 u120 120),(R u6 (R (R Z272 u2 2) u5 5) 6),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R u27 Z1400 27),(R (R Z7575 u24 24) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2554,Z3519⟩,⟨⟨Z665,Z5596,Z665,Z665⟩,⟨Z1545,(R (R (R (R Z7803 u40 40) u104 104) u110 110) u111 111),Z1545,Z1545⟩,Z2687,Z3818⟩,⟨⟨Z930,(R (R (R Z6463 u24 24) u40 40) u104 104),Z930,Z930⟩,(R Z1812 u103 103),(R u121 Z2932 121),Z4188⟩,⟨⟨Z1184,(R Z7228 u24 24),Z1184,Z1184⟩,(R Z2168 u110 110),Z3178,(R Z4498 u120 120)⟩⟩,⟨⟨⟨Z459,(R Z5084 u120 120),Z459,Z459⟩,⟨Z1457,(R (R (R Z7635 u24 24) u40 40) u104 104),Z1457,Z1457⟩,Z2586,Z3602⟩,⟨⟨(R u80 Z700 80),Z5751,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u91 Z1590 91),(R u101 Z2734 101),Z3861⟩,⟨⟨Z989,(R (R (R Z6608 u40 40) u104 104) u110 110),Z989,Z989⟩,(R u37 Z1875 37),(R u57 Z2952 57),Z4276⟩,⟨⟨(R (R Z1252 u72 72) u120 120),(R (R Z7269 u40 40) u104 104),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u108 Z2259 108),(R (R Z3262 u111 111) u128 128),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1351,(R (R Z7375 u40 40) u104 104),Z1351,Z1351⟩,(R u37 Z2296 37),Z3339⟩,⟨⟨(R u27 Z522 27),(R Z5187 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1508,(R (R (R Z7707 u40 40) u104 104) u111 111),Z1508,Z1508⟩,Z2646,Z3665⟩,⟨⟨(R u112 (R u80 Z822 80) 112),(R Z5870 u120 120),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,Z1659,(R Z2801 u120 120),(R Z4106 u120 120)⟩,⟨⟨(R Z1066 u5 5),(R Z7058 u7 7),(R Z1066 u5 5),(R Z1066 u5 5)⟩,(R u37 Z1911 37),(R u121 (R u91 Z3041 91) 121),Z4360⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4682,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1387 91),(R (R Z7531 u40 40) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2404 u48 48),Z3445⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5432,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1530,(R (R (R Z7747 u40 40) u104 104) u128 128),Z1530,Z1530⟩,Z2663,Z3749⟩,⟨⟨Z911,(R (R Z6372 u40 40) u104 104),Z911,Z911⟩,Z1760,(R (R Z2853 u103 103) u120 120),Z4151⟩,⟨⟨Z1139,(R (R (R Z7149 u7 7) u40 40) u104 104),Z1139,Z1139⟩,Z2117,(R u121 Z3143 121),Z4432⟩⟩,⟨⟨⟨(R Z352 u103 103),Z4722,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1421 91),(R (R (R Z7589 u40 40) u85 85) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2560,Z3531⟩,⟨⟨Z670,Z5661,Z670,Z670⟩,⟨Z1550,(R (R (R (R Z7807 u40 40) u104 104) u110 110) u128 128),Z1550,Z1550⟩,(R Z2695 u120 120),Z3824⟩,⟨⟨Z934,(R (R Z6503 u40 40) u104 104),Z934,Z934⟩,Z1818,(R u121 Z2938 121),Z4212⟩,⟨⟨(R Z1196 u85 85),Z7248,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2194 u44 44),(R (R Z3205 u110 110) u128 128),Z4508⟩⟩,⟨⟨⟨Z472,Z5091,Z472,Z472⟩,⟨Z1470,(R Z7649 u24 24),Z1470,Z1470⟩,Z2591,Z3619⟩,⟨⟨Z737,Z5760,Z737,Z737⟩,(R u91 Z1597 91),Z2764,Z3866⟩,⟨⟨Z1022,(R (R Z6616 u40 40) u104 104),Z1022,Z1022⟩,(R u37 Z1882 37),(R u121 Z2973 121),(R Z4300 u120 120)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7312 u40 40) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2263 108),Z3269,Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7343,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u112 (R u108 Z2268 108) 112),Z3279⟩,⟨⟨(R Z485 u2 2),Z5116,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1496,(R (R (R Z7663 u24 24) u40 40) u104 104),Z1496,Z1496⟩,Z2606,Z3637⟩,⟨⟨(R u80 Z758 80),(R Z5779 u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,(R Z1629 u16 16),Z2775,Z4052⟩,⟨⟨(R Z1036 u68 68),(R (R (R Z6626 u40 40) u104 104) u128 128),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u101 Z1891 101),(R u121 Z2978 121),Z4310⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1357,(R (R (R Z7493 u40 40) u85 85) u104 104),Z1357,Z1357⟩,Z2336,Z3375⟩,⟨⟨(R u91 Z555 91),Z5317,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1513,(R (R Z7733 u40 40) u104 104),Z1513,Z1513⟩,Z2651,Z3708⟩,⟨⟨(R u65 Z866 65),(R (R (R Z6140 u7 7) u40 40) u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2806,Z4116⟩,⟨⟨Z1102,(R (R (R (R Z7099 u7 7) u40 40) u85 85) u104 104),Z1102,Z1102⟩,(R u101 Z1937 101),(R Z3077 u44 44),Z4380⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),(R Z4696 u120 120),(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u91 Z1393 91),(R (R Z7544 u40 40) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2529 121),Z3489⟩,⟨⟨Z637,Z5472,Z637,Z637⟩,⟨Z1537,Z7764,Z1537,Z1537⟩,Z2670,Z3763⟩,⟨⟨Z921,(R (R (R Z6419 u40 40) u85 85) u104 104),Z921,Z921⟩,Z1770,Z2860,(R Z4174 u120 120)⟩,⟨⟨Z1148,Z7179,Z1148,Z1148⟩,(R Z2141 u44 44),Z3158,Z4458⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4990,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1427 91),(R (R (R (R Z7606 u40 40) u85 85) u104 104) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2578,Z3569⟩,⟨⟨(R u6 Z679 6),Z5716,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u27 Z1558 27),(R (R Z7812 u40 40) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 Z2703 37),Z3839⟩,⟨⟨(R u27 Z954 27),Z6554,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z1846 108),(R u121 Z2943 121),Z4250⟩,⟨⟨Z1229,Z7255,Z1229,Z1229⟩,(R u112 (R u108 Z2250 108) 112),(R (R Z3210 u110 110) u128 128),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4578,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1329,(R Z7356 u110 110),Z1329,Z1329⟩,(R u37 Z2278 37),Z3321⟩,⟨⟨Z506,Z5136,Z506,Z506⟩,⟨Z1501,(R Z7683 u24 24),Z1501,Z1501⟩,Z2632,Z3644⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R Z5784 u120 120),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,(R u80 Z1635 80),Z2779,Z4070⟩,⟨⟨(R Z1040 u68 68),(R Z7042 u7 7),(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u101 Z1899 101),(R u57 (R u27 Z3003 27) 57),Z4326⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4638,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z7504 u24 24) u40 40) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2350 u48 48),Z3412⟩,⟨⟨Z565,Z5379,Z565,Z565⟩,⟨Z1517,Z7738,Z1517,Z1517⟩,Z2655,Z3722⟩,⟨⟨Z898,Z6254,Z898,Z898⟩,Z1712,Z2824,Z4132⟩,⟨⟨(R u6 Z1112 6),(R (R (R Z7120 u7 7) u40 40) u104 104),(R u6 Z1112 6),(R u6 Z1112 6)⟩,Z2064,(R Z3100 u128 128),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4708,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1397 27),(R (R Z7568 u24 24) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2547,Z3508⟩,⟨⟨(R Z643 u5 5),Z5545,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1541,(R (R Z7773 u40 40) u104 104),Z1541,Z1541⟩,Z2681,Z3813⟩,⟨⟨Z927,(R Z6454 u24 24),Z927,Z927⟩,Z1788,(R u57 Z2929 57),Z4184⟩,⟨⟨Z1181,(R (R Z7207 u40 40) u104 104),Z1181,Z1181⟩,(R u108 Z2157 108),Z3173,Z4468⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5043 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R (R Z7610 u40 40) u85 85) u104 104),Z1447,Z1447⟩,Z2583,Z3578⟩,⟨⟨(R u6 Z689 6),(R Z5748 u120 120),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u91 Z1580 91),(R (R (R Z7816 u40 40) u104 104) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2716 37),Z3858⟩,⟨⟨(R u91 Z977 91),(R (R Z6571 u40 40) u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z1867 u68 68) u104 104),(R u57 Z2948 57),Z4270⟩,⟨⟨(R Z1249 u120 120),(R (R (R Z7266 u40 40) u104 104) u110 110),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u112 (R u108 Z2255 108) 112),(R (R Z3258 u111 111) u128 128),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4588,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1345,(R (R (R Z7372 u40 40) u104 104) u111 111),Z1345,Z1345⟩,(R u37 Z2290 37),Z3327⟩,⟨⟨Z510,Z5156,Z510,Z510⟩,⟨Z1505,Z7694,Z1505,Z1505⟩,Z2642,Z3651⟩,⟨⟨(R u80 Z815 80),(R Z5834 u120 120),(R u80 Z815 80),(R u80 Z815 80)⟩,(R u80 Z1646 80),Z2798,Z4082⟩,⟨⟨Z1051,(R Z7051 u7 7),Z1051,Z1051⟩,(R (R u101 Z1904 101) u103 103),(R u121 (R u91 Z3029 91) 121),Z4348⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4676,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1382 91),(R (R Z7523 u40 40) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2395,Z3437⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z5409,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1525,(R (R Z7744 u40 40) u104 104),Z1525,Z1525⟩,Z2659,Z3745⟩,⟨⟨(R Z908 u2 2),(R Z6352 u85 85),(R Z908 u2 2),(R Z908 u2 2)⟩,(R Z1735 u2 2),Z2831,Z4146⟩,⟨⟨Z1132,(R (R (R (R Z7146 u7 7) u40 40) u104 104) u110 110),Z1132,Z1132⟩,(R u121 Z2106 121),(R u121 Z3136 121),Z4420⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),(R Z4718 u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1401 27),(R Z7578 u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2556,Z3521⟩,⟨⟨Z666,Z5606,Z666,Z666⟩,⟨Z1546,(R (R (R Z7804 u40 40) u104 104) u110 110),Z1546,Z1546⟩,Z2688,Z3820⟩,⟨⟨Z931,(R (R (R Z6464 u24 24) u40 40) u104 104),Z931,Z931⟩,(R Z1813 u103 103),(R u121 Z2933 121),Z4192⟩,⟨⟨Z1193,(R (R (R Z7230 u24 24) u40 40) u104 104),Z1193,Z1193⟩,Z2170,Z3180,(R Z4500 u120 120)⟩⟩,⟨⟨⟨Z463,Z5085,Z463,Z463⟩,⟨Z1461,(R (R (R Z7644 u24 24) u40 40) u104 104),Z1461,Z1461⟩,Z2588,Z3613⟩,⟨⟨(R u80 Z709 80),Z5752,(R u80 Z709 80),(R u80 Z709 80)⟩,(R u91 Z1591 91),(R u101 Z2738 101),Z3862⟩,⟨⟨(R u4 Z1005 4),(R (R (R Z6610 u40 40) u104 104) u111 111),(R u4 Z1005 4),(R u4 Z1005 4)⟩,(R u37 Z1876 37),(R u57 Z2954 57),Z4292⟩,⟨⟨(R (R Z1253 u72 72) u120 120),(R (R Z7270 u40 40) u104 104),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u112 (R u108 Z2260 108) 112),Z3265,(R Z4538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4606 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1353,(R (R (R Z7376 u40 40) u104 104) u128 128),Z1353,Z1353⟩,(R u101 Z2320 101),Z3341⟩,⟨⟨(R u27 Z528 27),(R Z5189 u120 120),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1509,(R (R Z7708 u40 40) u104 104),Z1509,Z1509⟩,Z2647,Z3666⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z5871 u120 120),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2802 u120 120),(R Z4108 u120 120)⟩,⟨⟨(R Z1067 u5 5),(R (R (R Z7060 u7 7) u40 40) u104 104),(R Z1067 u5 5),(R Z1067 u5 5)⟩,(R u37 (R u6 Z1912 6) 37),Z3052,Z4364⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z7540 u40 40) u104 104) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2406 u48 48),Z3446⟩,⟨⟨Z618,Z5441,Z618,Z618⟩,⟨Z1532,(R Z7755 u110 110),Z1532,Z1532⟩,Z2664,Z3750⟩,⟨⟨Z913,(R Z6406 u85 85),Z913,Z913⟩,Z1761,(R (R Z2855 u103 103) u120 120),Z4154⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R (R (R Z7150 u7 7) u40 40) u104 104),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,Z2122,(R u121 Z3144 121),Z4448⟩⟩,⟨⟨⟨Z406,Z4724,Z406,Z406⟩,⟨(R u91 Z1422 91),(R Z7593 u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2562,Z3539⟩,⟨⟨Z671,Z5666,Z671,Z671⟩,⟨Z1551,(R (R (R Z7808 u40 40) u104 104) u111 111),Z1551,Z1551⟩,(R Z2696 u120 120),Z3825⟩,⟨⟨Z935,(R (R Z6504 u40 40) u104 104),Z935,Z935⟩,Z1821,(R u121 Z2939 121),(R Z4238 u120 120)⟩,⟨⟨(R Z1197 u85 85),(R (R Z7249 u40 40) u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2198 108),(R Z3206 u128 128),Z4510⟩⟩,⟨⟨⟨Z475,Z5092,Z475,Z475⟩,⟨Z1476,(R (R Z7651 u24 24) u128 128),Z1476,Z1476⟩,Z2592,Z3620⟩,⟨⟨(R u80 Z751 80),Z5767,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u91 Z1598 91),Z2766,Z3868⟩,⟨⟨Z1026,(R (R Z6618 u40 40) u104 104),Z1026,Z1026⟩,(R u37 Z1883 37),(R u121 Z2974 121),Z4302⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7320 u24 24) u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u108 Z2264 108),Z3271,Z4548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20830 ok20830)
