import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s39856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9335178535360133824700) (lf 891789697939456012) (lf 57349)) (node (lf 88255274414894044227608580) (lf 954870333990141982) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341855) (lf 7896107270340352737310) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 891790796242968590) (lf 15369789603) (lf 15369789603))) (node (node (lf 110511187370117) (lf 3260685) (lf 8117414147233648443406) (lf 110511187370117)) (node (lf 128655344124066) (lf 963877535526600768) (lf 128655344124066) (lf 128655344124066)) (node (lf 745549) (lf 9150485875051465343020) (lf 745549) (lf 745549)) (node (lf 66527500509225) (lf 1112519963132674118) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230218758660702340) (lf 3293509) (lf 8117459186528457113620) (lf 7822230218758660702340)) (node (lf 1466515) (lf 8264898033328603856920) (lf 1466515) (lf 1466515)) (node (lf 120960574963860) (lf 9150620998433449492552) (lf 120960574963860) (lf 120960574963860)) (node (lf 110621361578709332299202606) (lf 6936669400828223897608) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 51131384569869) (lf 3506547) (lf 1153024867290349628) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 8486276978811053899804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 98415418212360) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 9445804897225986129928) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 8781641047976964751372) (lf 1335431)) (node (lf 8412526040113757855876) (lf 1026927928699289640) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17248559295) (lf 1144001175227334686) (lf 17248559295) (lf 17248559295)) (node (lf 128108474425509) (lf 1152999578522771470) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10470137988) (lf 3244315) (lf 8191246159524894654478) (lf 10470137988)) (node (lf 15906218125) (lf 1026937269984591883) (lf 15906218125) (lf 15906218125)) (node (lf 5167947789) (lf 9150611975841031946284) (lf 5167947789) (lf 5167947789)) (node (lf 1049465172316979368) (lf 1071978769118249054) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48929945346057) (lf 3490133) (lf 846761396904886298) (lf 48929945346057)) (node (lf 9002857885867424759972) (lf 9371846792941266337816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 1135023662652325972) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1657395039200723048) (lf 8560027915313891016712) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1302559) (lf 3473789) (lf 1153030364848504900) (lf 1302559)) (node (lf 68723570860085) (lf 9150422815860589019164) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008927827197329564) (lf 1112470481216372748) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058410315284664) (lf 6936642381429482881036) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4630814725) (lf 70926889525313) (lf 7305577264003856629774) (lf 4630814725)) (node (lf 57728185999397) (lf 1144021519279570988) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 8412616109902717845544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61029808365639) (lf 98417297260580) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1204243) (lf 3440943) (lf 8560289127390813863950) (lf 1204243)) (node (lf 11142328850567594819598) (lf 1117015865977405536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714439) (lf 954865383100809274) (lf 16040714439) (lf 16040714439)) (node (lf 1925347) (lf 8117197971152999383048) (lf 1925347) (lf 1925347))) (node (node (lf 85232590831888008332066826) (lf 3211615) (lf 8560280126788628873242) (lf 85232590831888008332066826)) (node (lf 1466519) (lf 9150611964845915668504) (lf 1466519) (lf 1466519)) (node (lf 66526426767385) (lf 9298276029010826690656) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056403) (lf 999873890375729160) (lf 2056403) (lf 2056403))) (node (node (lf 999903581552459918) (lf 900827138058944536) (lf 990900775847395398) (lf 999903581552459918)) (node (lf 106115557187741) (lf 9298113862040845713436) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025195679) (lf 990890333708189708) (lf 123710025195679) (lf 123710025195679)) (node (lf 9372081034554964132026) (lf 8191048000041778364428) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13355786375) (lf 141304224555201) (lf 8707556835206096961550) (lf 13355786375)) (node (lf 101716168319113) (lf 1026927929504596020) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 1134999473396514856) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498665) (lf 122057803939908) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980840616371656237074) (lf 3440955) (lf 738671707312914452) (lf 83418980840616371656237074)) (node (lf 12953444521) (lf 1144050657881211000) (lf 12953444521) (lf 12953444521)) (node (lf 14698602707) (lf 9371954901322555981888) (lf 14698602707) (lf 14698602707)) (node (lf 139104127590573) (lf 8707502788712033533960) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6241361947) (lf 3260781) (lf 990882084149723172) (lf 6241361947)) (node (lf 3825541145) (lf 9150296715071022415900) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 135799215906830) (lf 16846135515) (lf 16846135515)) (node (lf 7852433461) (lf 1071931485487562760) (lf 7852433461) (lf 7852433461))) (node (node (lf 1335331) (lf 878300893853155356) (lf 1062977062656868440) (lf 1335331)) (node (lf 139100905971869) (lf 1116978477548830748) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329689) (lf 1153019920293822476) (lf 70925010329689) (lf 70925010329689)) (node (lf 139105067180221) (lf 7305757406889440149516) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 90119) (lf 70927023726687) (lf 8707754992490189996044) (lf 90119)) (node (lf 99517413531813) (lf 107212987826206) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 9371846796239801221150) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 990890333842407438) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3211535) (lf 8781496933888400261134) (lf 900803497552822404)) (node (lf 59926403915789) (lf 107215269527616) (lf 59926403915789) (lf 59926403915789)) (node (lf 745539) (lf 9150539918246993887276) (lf 745539) (lf 745539)) (node (lf 108807751488355205353373736) (lf 127555362160728) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5838675991) (lf 3227975) (lf 1062930883168370708) (lf 5838675991)) (node (lf 64324987297813) (lf 7895981166252251250712) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 8412679184486756958292) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983758) (lf 8117261021547782684680) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 103914386186381) (lf 3408249) (lf 990895278289256508) (lf 103914386186381)) (node (lf 16845873339) (lf 7379481341585722294300) (lf 16845873339) (lf 16845873339)) (node (lf 105181121531399715726917660) (lf 1112516660436992008) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 66528306077785) (lf 6936615359831718608908) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1597603) (lf 70927023841377) (lf 8781650055176219508748) (lf 1597603)) (node (lf 6912598055) (lf 1135014319756378152) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231151800) (lf 8412490009113151242280) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134705812644005) (lf 891811142442729492) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171471) (lf 3211553) (lf 9445624756539425865742) (lf 1171471)) (node (lf 12684992653) (lf 1117009268907638868) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1116987273641852972) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1071986465699643500) (lf 1925227) (lf 1925227))) (node (node (lf 5972893705) (lf 3178841) (lf 8781496940485470027802) (lf 5972893705)) (node (lf 516153) (lf 954846691403137048) (lf 516153) (lf 516153)) (node (lf 48934106603593) (lf 9150593984532266614870) (lf 48934106603593) (lf 48934106603593)) (node (lf 811091) (lf 846751501300236296) (lf 811091) (lf 811091))) (node (node (lf 6375596047) (lf 3408255) (lf 129749620555844) (lf 6375596047)) (node (lf 35738221977645) (lf 864776897878818844) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826911) (lf 1112479277309526028) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 8117234002149041668108) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10000375941) (lf 70926620958785) (lf 8559955861018387841038) (lf 10000375941)) (node (lf 89464347826474012186542088) (lf 1026927929101942830) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 98530627489893313900199942) (lf 8265096200508301541416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 1071955128611618852) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403094675) (lf 3424565) (lf 8707908115977032499214) (lf 10403094675)) (node (lf 1958063) (lf 125357412712548) (lf 1958063) (lf 1958063)) (node (lf 16040714383) (lf 1035930176393625658) (lf 16040714383) (lf 16040714383)) (node (lf 68726792478765) (lf 8781280757807751200776) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 102815008792731) (lf 3342687) (lf 9445732849527552720922) (lf 102815008792731)) (node (lf 1368215) (lf 1143997876692451352) (lf 1368215) (lf 1368215)) (node (lf 103972048137830297584074776) (lf 9298194966416557129828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1728691) (lf 1152996279988027400) (lf 1728691) (lf 1728691))) (node (node (lf 253977) (lf 963877532842246168) (lf 1071965570348023878) (lf 253977)) (node (lf 139100906021045) (lf 9371909845535072895004) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862815) (lf 999897532962947084) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 9445426597056309575692) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13355901063) (lf 1157563659344150720) (lf 738668408778031118) (lf 13355901063)) (node (lf 15637881001) (lf 1135014320561684532) (lf 15637881001) (lf 15637881001)) (node (lf 48933166964745) (lf 7084360466799689891884) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 129754385449028) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 99516071190675) (lf 3309885) (lf 8560027921910960783380) (lf 99516071190675)) (node (lf 11678351528) (lf 8412417942723020161048) (lf 11678351528) (lf 11678351528)) (node (lf 1744981) (lf 9298276011418640646208) (lf 1744981) (lf 1744981)) (node (lf 1135037413930598572) (lf 6051198663690790535176) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 33537051025421) (lf 3244399) (lf 8560280132286187012132) (lf 33537051025421)) (node (lf 12416622761) (lf 6862945485923151052828) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 1112466082901360648) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 8707854069482969071624) (lf 16712114357) (lf 16712114357))) (node (node (lf 1368227) (lf 963877533110681628) (lf 1153052355081388120) (lf 1368227)) (node (lf 9298023808194401632412) (lf 9372062967922403770396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510321753) (lf 666610818162524174) (lf 6510321753) (lf 6510321753)) (node (lf 141304224719037) (lf 8560136003903971360780) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 286739) (lf 141304358985967) (lf 999876089399148556) (lf 286739)) (node (lf 99517413499013) (lf 878296496611885096) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 1008893185466564638) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971973) (lf 1044913185855266830) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 900812294652502148) (lf 3195157) (lf 990869989521653774) (lf 900812294652502148)) (node (lf 1548461) (lf 954873077803057163) (lf 1548461) (lf 1548461)) (node (lf 1794255) (lf 9150548925446248644652) (lf 1794255) (lf 1794255)) (node (lf 136904835915977) (lf 135805658841176) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893319) (lf 3162443) (lf 8707854076080038838292) (lf 10268893319)) (node (lf 103916265447589) (lf 8412526029114077249560) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 1008922872280514644) (lf 52232775720983) (lf 52232775720983)) (node (lf 1144045712428351662) (lf 8781343808202534502408) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 121506572181645) (lf 3506553) (lf 9445723861019995635772) (lf 121506572181645)) (node (lf 9224227824150620029082) (lf 6862999529118679597084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 1112518859460280328) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 8117206980551277395980) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409359877) (lf 70927023808577) (lf 9445777877827245113356) (lf 1409359877)) (node (lf 15503532199) (lf 900827139401121836) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 9297933724652820332584) (lf 1630403) (lf 1630403)) (node (lf 1062977070778040484) (lf 1062947928283119636) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 113260302033030) (lf 3375401) (lf 1062927584633487374) (lf 113260302033030)) (node (lf 130304812884133) (lf 1026938375871692886) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 9372062976718496792620) (lf 7449862223) (lf 7449862223)) (node (lf 8255299691) (lf 5239505895649074839560) (lf 8255299691) (lf 8255299691))) (node (node (lf 828746454143238280) (lf 3490139) (lf 1071941381092048922) (lf 828746454143238280)) (node (lf 93696104730989123072213014) (lf 8265105198911463276568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287348761) (lf 1117010363386036310) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007267) (lf 8191201120230085984264) (lf 2007267) (lf 2007267))) (node (node (lf 105014032031887) (lf 3178881) (lf 1062970465587003460) (lf 105014032031887)) (node (lf 68723839311901) (lf 8486403079600620503068) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451415) (lf 135799081828364) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114833147) (lf 8781316788803793485836) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1006706695) (lf 141304359002361) (lf 6051225688587089690638) (lf 1006706695)) (node (lf 92919941079177) (lf 1135014320159031342) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007083520135) (lf 9150611973642008690728) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266394278) (lf 990895284127760444) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7748434236364146507923) (lf 3359031) (lf 9445795893325266255886) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 126456924340326) (lf 16040583343) (lf 16040583343)) (node (lf 1687752) (lf 954868681635692608) (lf 1687752) (lf 1687752)) (node (lf 68726792429613) (lf 6051171642093026263048) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 981871590655615122) (lf 3457381) (lf 8560136017098110894116) (lf 981871590655615122)) (node (lf 1515577) (lf 6862900449926877265948) (lf 1515577) (lf 1515577)) (node (lf 6241869907) (lf 9298276031209849946212) (lf 6241869907) (lf 6241869907)) (node (lf 8121131109) (lf 8560181037701221892104) (lf 8121131109) (lf 8121131109))) (node (node (lf 794655) (lf 107212585173016) (lf 8781695123058330501190) (lf 794655)) (node (lf 106115557138605) (lf 9371954881531346681884) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 1044933529236733964) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68726792364093) (lf 738667310608580620) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2751668233) (lf 3326211) (lf 8191093037137563779086) (lf 2751668233)) (node (lf 12550791341) (lf 1008913531397734458) (lf 12550791341) (lf 12550791341)) (node (lf 57729259970569) (lf 7896044227642150830124) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227529) (lf 135805658841156) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117108525703317) (lf 3408193) (lf 846758099712180244) (lf 117108525703317)) (node (lf 1466419) (lf 7379409281792660979736) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 954873079682203720) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826572574823) (lf 666607517547266056) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 4093878293) (lf 3375473) (lf 9445777891021384646692) (lf 4093878293)) (node (lf 12953526425) (lf 8412471988117571960860) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 806225706286743560) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 8707863076682223829000) (lf 16443547861) (lf 16443547861))) (node (node (lf 29140078338083) (lf 107212853608476) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362592315) (lf 9150341752166807830558) (lf 4362592315) (lf 4362592315)) (node (lf 17248821471) (lf 1112479277443743758) (lf 17248821471) (lf 17248821471)) (node (lf 139104664527069) (lf 891789696731480076) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106334) (lf 1152998479011446796) (lf 1204357)) (node (lf 8412526040113757855906) (lf 878307491728326696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8657575997) (lf 9298185920734395400222) (lf 8657575997) (lf 8657575997)) (node (lf 59930162274341) (lf 1062947927880466446) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 3020136461) (lf 3375385) (lf 1071934784022282254) (lf 3020136461)) (node (lf 11611185293) (lf 1117002671837872200) (lf 11611185293) (lf 11611185293)) (node (lf 1925339) (lf 9150593961442522431532) (lf 1925339) (lf 1925339)) (node (lf 136904835899561) (lf 1153042462899437660) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546503) (lf 3293515) (lf 738675007189975066) (lf 10671546503)) (node (lf 134702859460773) (lf 7822320290746845429784) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 9150611997831264501844) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084202601) (lf 7305649318299359805448) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 990878240020267148) (lf 3375485) (lf 999907975236206660) (lf 990878240020267148)) (node (lf 35738222026781) (lf 7379535384781250838556) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 639588116323221516) (lf 123709890928797) (lf 123709890928797)) (node (lf 136905641238713) (lf 8781289767206029213708) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483134469) (lf 70926889590897) (lf 5682263785514463297550) (lf 2483134469)) (node (lf 15503581351) (lf 1035935128222482476) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115943860034904130) (lf 8486340035802906968104) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1153019921233346586) (lf 1892455) (lf 1892455))) (node (node (lf 1006739465) (lf 3522857) (lf 8560280120191559106574) (lf 1006739465)) (node (lf 61027123585039) (lf 1135024766928781398) (lf 61027123585039) (lf 61027123585039)) (node (lf 1827023) (lf 8412580087702768582708) (lf 1827023) (lf 1827023)) (node (lf 1941739) (lf 6936606350433440595976) (lf 1941739) (lf 1941739))) (node (node (lf 101165338640520) (lf 3277149) (lf 1062934181703254042) (lf 101165338640520)) (node (lf 1515671) (lf 1008889886931681304) (lf 1515671) (lf 1515671)) (node (lf 66526426865737) (lf 1035951067114553440) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023651) (lf 9445579717244617195528) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592719) (lf 878297595049787416) (lf 1062977062656868420) (lf 122608365592719)) (node (lf 95509714830349899919622172) (lf 8265096193911231774748) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664121374) (lf 98415686647820) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 693631312992616460) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4765048839) (lf 141304358969537) (lf 693632413846421518) (lf 4765048839)) (node (lf 128104447402121) (lf 900827139937992756) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 9150620980841263448104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 135802974158916) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3506487) (lf 693635711039127572) (lf 46732801155093)) (node (lf 16040452239) (lf 136352529055856) (lf 16040452239) (lf 16040452239)) (node (lf 6107619411) (lf 9371909865326282195008) (lf 6107619411) (lf 6107619411)) (node (lf 110016824881924623630434348) (lf 639585919782993928) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1286173) (lf 3309929) (lf 1062939679261229092) (lf 1286173)) (node (lf 8120639541) (lf 7895918118056491204636) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 1135043453861691504) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 990866690986934280) (lf 8389566549) (lf 8389566549))) (node (node (lf 794653) (lf 878288799225069596) (lf 1062970465587003480) (lf 794653)) (node (lf 139101174472877) (lf 9298185919634883772444) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 1112518859728715788) (lf 1843297) (lf 1843297)) (node (lf 141304224768237) (lf 8707601870102859120652) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 92919001325703) (lf 3326217) (lf 9445471634152094990350) (lf 92919001325703)) (node (lf 102266259734690) (lf 1135014320964337722) (lf 102266259734690) (lf 102266259734690)) (node (lf 128106595147913) (lf 9371783753541599313964) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731139051561) (lf 135802974306374) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117110136348821) (lf 3178821) (lf 990873288056537108) (lf 117110136348821)) (node (lf 417811) (lf 9150296712871999160344) (lf 417811) (lf 417811)) (node (lf 102762974726248130400632852) (lf 8486529204579442917448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438291503) (lf 8707529810309797806088) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6241624093) (lf 3539313) (lf 990895278289092668) (lf 6241624093)) (node (lf 16711622809) (lf 9297915703657241051164) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 1112479277041090568) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040503) (lf 8781695088973470040072) (lf 1040503) (lf 1040503))) (node (node (lf 55528894341157) (lf 878294296917508126) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 9150359766565317345310) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 78069889392654) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513900345131228) (lf 1044912086343778316) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 90117) (lf 9445872510601273245884) (lf 8117459182130410602508) (lf 90117)) (node (lf 99517145063587) (lf 963877533244899358) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575611) (lf 8265042151815214858270) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 891811142040076302) (lf 15772475619) (lf 15772475619))) (node (node (lf 110512261111941) (lf 3293453) (lf 8191201123528620867598) (lf 110512261111941)) (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 876621) (lf 9298059827641410191404) (lf 876621) (lf 876621)) (node (lf 108807751488355205487820872) (lf 1153057307581481030) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7822230220957683957892) (lf 3342661) (lf 8781541973183208931348) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8412471985918548705304) (lf 1482805) (lf 1482805)) (node (lf 134154714497172) (lf 1117002666804641864) (lf 134154714497172) (lf 134154714497172)) (node (lf 131407411994799) (lf 693629113969360904) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86322065875085) (lf 3539315) (lf 8560181066288524214332) (lf 86322065875085)) (node (lf 12819341499) (lf 774704905331245084) (lf 12819341499) (lf 12819341499)) (node (lf 105181121531399715726983244) (lf 990890333439754248) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023655) (lf 5460875833932270125068) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597575) (lf 2105473) (lf 9445723834631716569100) (lf 1597575)) (node (lf 1368103) (lf 1035935127954047016) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 9372080983420424912926) (lf 12953559225) (lf 12953559225)) (node (lf 130307497681061) (lf 1153019920428040206) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 11543879812) (lf 3277083) (lf 8560181040999756775438) (lf 11543879812)) (node (lf 12684992677) (lf 1026937276360065108) (lf 12684992677) (lf 12684992677)) (node (lf 7315628109) (lf 9298185928430976794668) (lf 7315628109) (lf 7315628109)) (node (lf 9150634525732254580904) (lf 1112519964743286878) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1677893641) (lf 3539285) (lf 846761398247063578) (lf 1677893641)) (node (lf 9002857885867424759956) (lf 7896161310237346398232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553853078) (lf 1144030862041284692) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1657395039200706664) (lf 8707601867903835865096) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 2080595983) (lf 3539325) (lf 120952453791812) (lf 2080595983)) (node (lf 33539064438813) (lf 9297996768450533867548) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520860) (lf 806229005090111500) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1121531563521933496) (lf 666609715228344332) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9463472261) (lf 70926889394241) (lf 666610816082149390) (lf 9463472261)) (node (lf 57727112224777) (lf 878300895061114926) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 8486403086197690269736) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1044933530847346724) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1543675923) (lf 3522863) (lf 8707863079980758712334) (lf 1543675923)) (node (lf 1433767) (lf 1135030264486920288) (lf 1433767) (lf 1433767)) (node (lf 13893165199) (lf 8486529196882861523002) (lf 13893165199) (lf 13893165199)) (node (lf 2056427) (lf 8190984947447971807240) (lf 2056427) (lf 2056427))) (node (node (lf 85232590957989897477251082) (lf 3244383) (lf 8781641055673546145818) (lf 85232590957989897477251082)) (node (lf 1564839) (lf 1035911484695953432) (lf 1564839) (lf 1564839)) (node (lf 103972048137830297584173128) (lf 9372063005305799114848) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056371) (lf 1044909887320522760) (lf 2056371) (lf 2056371))) (node (node (lf 999903581552427150) (lf 954846689523949592) (lf 999907975236354118) (lf 999903581552427150)) (node (lf 139101174472891) (lf 9371900838335818137628) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862871) (lf 990868891822161932) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072701) (lf 8559982881516640485388) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 141303956119745) (lf 8781343811501069385742) (lf 10134610055)) (node (lf 128105521160357) (lf 1035935128759353396) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 1144006672785473576) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 135804584968260) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83418980840616371454885892) (lf 3522875) (lf 738671708655091732) (lf 83418980840616371454885892)) (node (lf 12953428137) (lf 1144052856904466556) (lf 12953428137) (lf 12953428137)) (node (lf 14430134419) (lf 1116998268758130752) (lf 14430134419) (lf 14430134419)) (node (lf 138554371817700) (lf 8781289765007005958152) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 15944730714125) (lf 3309933) (lf 1044925280483475492) (lf 15944730714125)) (node (lf 8120639529) (lf 9297870667660967264284) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 630578718045208584) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 1152996279988191240) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 878304192388087836) (lf 1153049056546455640) (lf 11208532131)) (node (lf 139100905906333) (lf 1134992876326748188) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510338137) (lf 1153057303689166860) (lf 6510338137) (lf 6510338137)) (node (lf 139105067049149) (lf 846753701665669132) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 155655) (lf 70927023726655) (lf 8781541968785162420236) (lf 155655)) (node (lf 125905692598437) (lf 1116999920575774750) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 8412670147600688250910) (lf 12819325103) (lf 12819325103)) (node (lf 59930430972003) (lf 1112510063769780238) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 900812293645844612) (lf 3244303) (lf 9445579720543152078862) (lf 900812293645844612)) (node (lf 59927477723149) (lf 1116999922857476160) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 9298113870836938735660) (lf 876635) (lf 876635)) (node (lf 136904835916005) (lf 129754385449048) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5838725143) (lf 3260743) (lf 1071938082557329428) (lf 5838725143)) (node (lf 93091568025198314593337380) (lf 8412490000317058220056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721043) (lf 963886876006727764) (lf 52232775721043) (lf 52232775721043)) (node (lf 1144045712696983726) (lf 8191047997842755108872) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 121506572230797) (lf 3424633) (lf 1062952873400926268) (lf 121506572230797)) (node (lf 138001394393243) (lf 7822203199355556839452) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121517887267174711324) (lf 1062924286098300936) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 70926621024345) (lf 639588117464072204) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 873787397950718084) (lf 70927023841345) (lf 9445732841830971326476) (lf 873787397950718084)) (node (lf 11342766243) (lf 1144021519011135528) (lf 11342766243) (lf 11342766243)) (node (lf 565315) (lf 8486276985408123666472) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 98416223518740) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 2080497671) (lf 3277089) (lf 990869989521817614) (lf 2080497671)) (node (lf 15906349229) (lf 1135023667417153620) (lf 15906349229) (lf 15906349229)) (node (lf 6375989319) (lf 1135001672419770412) (lf 6375989319) (lf 6375989319)) (node (lf 7449976939) (lf 1112519965682810988) (lf 7449976939) (lf 7449976939))) (node (node (lf 84628054252196339615170568) (lf 3211609) (lf 84668301475866) (lf 84628054252196339615170568)) (node (lf 466983) (lf 9150539907251877609496) (lf 466983) (lf 466983)) (node (lf 66526426882133) (lf 9371954913417183887446) (lf 66526426882133) (lf 66526426882133)) (node (lf 111830139851395718072385586) (lf 7305757404690416893960) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915343) (lf 3441023) (lf 130849266401348) (lf 52228882915343)) (node (lf 35738221977629) (lf 7822320292945868685340) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 846775145632071692) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615707) (lf 8191020978444014092300) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11074117765) (lf 70926084087873) (lf 8707529813608332689422) (lf 11074117765)) (node (lf 10920940896786378440712) (lf 1035935128356700206) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 98531217785703672605851654) (lf 9150593959243499175976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 103366106054716) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161191059) (lf 3473717) (lf 8781695092272004923406) (lf 14161191059)) (node (lf 11745419407) (lf 1117018065000661092) (lf 11745419407) (lf 11745419407)) (node (lf 15101190345) (lf 9298194943326812946490) (lf 15101190345) (lf 15101190345)) (node (lf 68727060930661) (lf 9445363544462503018504) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 120409073885339) (lf 3514795) (lf 8781713113267584204826) (lf 120409073885339)) (node (lf 2023591) (lf 9372062965723380514840) (lf 2023591) (lf 2023591)) (node (lf 103972048137830297449857048) (lf 9371981942711529554020) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9224480056518695862450) (lf 891787498916200456) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4362330137) (lf 1008913529116033048) (lf 1153030364848652358) (lf 4362330137)) (node (lf 103916399599773) (lf 8412724189696705167388) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699612375) (lf 999876091076919308) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492541) (lf 6936714439023520940044) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 7305649321597894688782) (lf 13356032135)) (node (lf 15637749897) (lf 1144021519816441908) (lf 15637749897) (lf 15637749897)) (node (lf 57729259986953) (lf 810742498443296812) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500754985) (lf 135805524607044) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117108257235091) (lf 3326269) (lf 8707601874500905631764) (lf 117108257235091)) (node (lf 12886327468) (lf 6346391613663047041048) (lf 12886327468) (lf 12886327468)) (node (lf 51133264076883) (lf 9372062987713613070400) (lf 51133264076883) (lf 51133264076883)) (node (lf 138554371768492) (lf 6936642379230459625480) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 51129237069837) (lf 3260783) (lf 8560289139485441769508) (lf 51129237069837)) (node (lf 12416622745) (lf 7379454319987958022172) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 639585917299965960) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 8781641045777941495816) (lf 16980549861) (lf 16980549861))) (node (node (lf 15235080355) (lf 1008913529384468508) (lf 8781713156148537688168) (lf 15235080355)) (node (lf 9298010295745849426076) (lf 9372080982320913285148) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838173) (lf 1112470481350590478) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653533) (lf 8707709956493916209164) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 548883) (lf 141304358887647) (lf 1044912086343942156) (lf 548883)) (node (lf 125906229502117) (lf 878297596123529256) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 9150593953745941037086) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971941) (lf 1044933529370951694) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 106507) (lf 3227925) (lf 999877188910612494) (lf 106507)) (node (lf 1417357) (lf 1026930679290298440) (lf 1417357) (lf 1417357)) (node (lf 1925327) (lf 9298122878036193493036) (lf 1925327) (lf 1925327)) (node (lf 136904835915945) (lf 140754065293400) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429659287) (lf 3195211) (lf 8781641052375011262484) (lf 14429659287)) (node (lf 103916265447573) (lf 810731503327019032) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 9150593983432754987092) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372022478413690945710) (lf 9445426594857286320136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121508719730837) (lf 3539321) (lf 9445732868219250393148) (lf 121508719730837)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 1071931485487259656) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955258445950812216) (lf 8190993956846249820172) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2483101701) (lf 70927023743073) (lf 8781713105571002810380) (lf 2483101701)) (node (lf 11745419427) (lf 963877534184423468) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 9371720700947792756776) (lf 1728707) (lf 1728707)) (node (lf 1099005867797004452) (lf 1071938082557026324) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 113261375774854) (lf 3408169) (lf 1071934784022446094) (lf 113261375774854)) (node (lf 130303739076749) (lf 1035945575126450262) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 9372080991117006307372) (lf 6375989263) (lf 6375989263)) (node (lf 16040960235) (lf 5460866824533992112136) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122707067016) (lf 3178845) (lf 8191246166121964421146) (lf 84122707067016)) (node (lf 1515699) (lf 963853890657894424) (lf 1515699) (lf 1515699)) (node (lf 66526426882073) (lf 1144031961552912470) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007251) (lf 8560136001704948105224) (lf 2007251) (lf 2007251))) (node (node (lf 122606218076303) (lf 3211649) (lf 1071977664975962180) (lf 122606218076303)) (node (lf 33538661785629) (lf 900805694897848348) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 891811141905858572) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 9445399575458545303564) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764803079) (lf 141304359002337) (lf 6936669404126758780942) (lf 4764803079)) (node (lf 128104447402149) (lf 1144021519413788718) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023044231) (lf 9298185926231953539112) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076843046387410583718) (lf 1112510066856788028) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1220629) (lf 3408183) (lf 9445804900524521013262) (lf 1220629)) (node (lf 16040452239) (lf 1117019164512288870) (lf 16040452239) (lf 16040452239)) (node (lf 1835214) (lf 9150539929242110165056) (lf 1835214) (lf 1835214)) (node (lf 110016824881924623630630988) (lf 6936615357632695353352) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 981886983952629915) (lf 3359079) (lf 90165859614756) (lf 981886983952629915)) (node (lf 4362543157) (lf 7084261378811794538524) (lf 4362543157) (lf 4362543157)) (node (lf 8255152219) (lf 9372063007504822370404) (lf 8255152219) (lf 8255152219)) (node (lf 8121131093) (lf 8707754990291166740488) (lf 8121131093) (lf 8121131093))) (node (node (lf 237593) (lf 1116999920173121560) (lf 9445777909713082318918) (lf 237593)) (node (lf 106115557138589) (lf 8486529180390187106332) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 1044912087350706188) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658419772) (lf 8117306059743079727116) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4899282953) (lf 3514795) (lf 8560027918612425900046) (lf 4899282953)) (node (lf 15772115117) (lf 1035935129162006586) (lf 15772115117) (lf 15772115117)) (node (lf 57730333745161) (lf 837764096207568940) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227497) (lf 140749501890628) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516071190661) (lf 3440961) (lf 8117414150532183326740) (lf 99516071190661)) (node (lf 434227) (lf 7822131139562495524888) (lf 434227) (lf 434227)) (node (lf 48933972254741) (lf 8486466154184659615816) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856897071) (lf 8117233999950018412552) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6241361941) (lf 3441009) (lf 8781713118765142343716) (lf 6241361941)) (node (lf 16711688377) (lf 8486258964412544385052) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 806229004821676040) (lf 53332555817045) (lf 53332555817045)) (node (lf 16443547829) (lf 8781650052977196253192) (lf 16443547829) (lf 16443547829))) (node (node (lf 29140078370853) (lf 1116999920441557020) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 7822194193255813709854) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 846754799298174990) (lf 17248821469) (lf 17248821469)) (node (lf 139104664527037) (lf 76971720081420) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335429) (lf 9445881521099734106302) (lf 8191345237617185357836) (lf 1335429)) (node (lf 8412490009117514285188) (lf 954870334661230632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806492703664705601592) (lf 9298194927933650157598) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 107598678076773038304280612) (lf 1112518859862933518) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017453136196747268) (lf 3490073) (lf 1152999578522910734) (lf 81000834017453136196747268)) (node (lf 15906218149) (lf 1135017070347386952) (lf 15906218149) (lf 15906218149)) (node (lf 128657491869890) (lf 9371954890327439704108) (lf 128657491869890) (lf 128657491869890)) (node (lf 128108474212521) (lf 1153057309057876060) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429708439) (lf 3342667) (lf 8191093043734633545754) (lf 14429708439)) (node (lf 134702859460757) (lf 8412616101106624823320) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976533143) (lf 9298185950421209350228) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084186217) (lf 738665111585325064) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 990895282651873428) (lf 3391869) (lf 1044943972181000260) (lf 990895282651873428)) (node (lf 68723839311931) (lf 7822257242551085383708) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 806222408020246540) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956185273) (lf 9445372553860781031436) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630618117) (lf 70926889590881) (lf 6051198666989325418510) (lf 4630618117)) (node (lf 15503515783) (lf 107213927350316) (lf 15503515783) (lf 15503515783)) (node (lf 97926090784102505085681668) (lf 837761897184313384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616163) (lf 98417297096740) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 122893) (lf 3522861) (lf 8707854072781503954958) (lf 122893)) (node (lf 1360121175480778766) (lf 1144031966183538774) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1958095) (lf 9371900851529957670964) (lf 1958095) (lf 1958095)) (node (lf 16040943843) (lf 630578719186059272) (lf 16040943843) (lf 16040943843))) (node (node (lf 101165338624136) (lf 3293533) (lf 1071941381092212762) (lf 101165338624136)) (node (lf 2023609) (lf 9150593950447406153752) (lf 2023609) (lf 2023609)) (node (lf 48933972287513) (lf 1117015860944175200) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023635) (lf 891787497708224520) (lf 2023635) (lf 2023635))) (node (node (lf 855771350710796430) (lf 878300893584719896) (lf 1071984262045827140) (lf 855771350710796430)) (node (lf 95509714830349899516968988) (lf 8412670146501176623132) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424395685918) (lf 76973800620044) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816731) (lf 7305604284502109274124) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 9597689991) (lf 141304358772929) (lf 8117261024846317568014) (lf 9597689991)) (node (lf 12416524453) (lf 954870335466537012) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 9298194933431208296488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 12013207620) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801187861) (lf 3522871) (lf 693635712381304852) (lf 46732801187861)) (node (lf 131403384938639) (lf 138551552344176) (lf 131403384938639) (lf 131403384938639)) (node (lf 102157552558725185994768402) (lf 1008911877164236864) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 110016824868412175078228012) (lf 8117206978352254140424) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1946378261) (lf 3178861) (lf 891802892078989348) (lf 1946378261)) (node (lf 4362543145) (lf 8264852999531353325596) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357961242) (lf 1144050653250650224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566517) (lf 999873890375893000) (lf 8389566517) (lf 8389566517))) (node (node (lf 532505) (lf 878294296783290396) (lf 1071977664975962200) (lf 532505)) (node (lf 139101174472861) (lf 1035913683719208988) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051161) (lf 1071933684510515212) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304224768221) (lf 8781388846397831544844) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 110511187370119) (lf 3178765) (lf 846754799835119630) (lf 110511187370119)) (node (lf 128654538801314) (lf 1144021520219095098) (lf 128654538801314) (lf 128654538801314)) (node (lf 15638012041) (lf 8412580083304722071596) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642313) (lf 999907980940656710) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6641530511650192507012) (lf 3195205) (lf 1044916484390289428) (lf 6641530511650192507012)) (node (lf 1482931) (lf 9297870665461944008728) (lf 1482931) (lf 1482931)) (node (lf 121510330785941) (lf 1026930673720262728) (lf 121510330785941) (lf 121510330785941)) (node (lf 110621361578709332567834702) (lf 8781316786604770230280) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 33537050976269) (lf 3359091) (lf 1044938474622844988) (lf 33537050976269)) (node (lf 9150449853405299277976) (lf 6641602571436743295004) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057749) (lf 98415418048520) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 9445777875628221857800) (lf 974951) (lf 974951))) (node (node (lf 88255274414894044227608610) (lf 878296495940796446) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 9297942726354516951070) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 98415820701710) (lf 7181492323) (lf 7181492323)) (node (lf 9445872513900345131196) (lf 1062926485121695756) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 8191246158425383026700) (lf 155653)) (node (lf 99517413499043) (lf 1026927928028200990) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 8412616104405159706654) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 98415820865550) (lf 15504007331) (lf 15504007331))) (node (node (lf 110512261243017) (lf 3326221) (lf 8560136005003482988558) (lf 110512261243017)) (node (lf 33538124849165) (lf 1026927930309902400) (lf 33538124849165) (lf 33538124849165)) (node (lf 647235) (lf 7896161321232462676012) (lf 647235) (lf 647235)) (node (lf 108807456308923179341512744) (lf 120958292295768) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7822230220957885309060) (lf 3162439) (lf 990873288056700948) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 9150341748868272947224) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 1144024264971518024) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203773485231) (lf 7305604282303086018568) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914386186389) (lf 3252619) (lf 8707755018878469062716) (lf 103914386186389)) (node (lf 105016045559963) (lf 9150359765465805717532) (lf 105016045559963) (lf 105016045559963)) (node (lf 105180088500219139439820828) (lf 1112510063367127048) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023639) (lf 5682236762817187397644) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335443) (lf 70927023841401) (lf 8560289126291302236172) (lf 1335443)) (node (lf 3154452519) (lf 107213658914856) (lf 3154452519) (lf 3154452519)) (node (lf 17248559293) (lf 6862963506918730334248) (lf 17248559293) (lf 17248559293)) (node (lf 134706081112293) (lf 98416223354900) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11544002701) (lf 3326235) (lf 8707754993589701623822) (lf 11544002701)) (node (lf 11611185293) (lf 1035944475614822484) (lf 11611185293) (lf 11611185293)) (node (lf 6241755149) (lf 1035922479812231212) (lf 6241755149) (lf 6241755149)) (node (lf 1117020816129196200) (lf 1062977067421630568) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5972893717) (lf 3359063) (lf 8117414153830718210074) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 8265096191712208519192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 9372081013107238862932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007733) (lf 8781388844198808289288) (lf 1007733) (lf 1007733))) (node (node (lf 6375596059) (lf 3359103) (lf 122052099637316) (lf 6375596059)) (node (lf 68723570860077) (lf 9371783744745506291740) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703452) (lf 1112473779751305228) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410315186360) (lf 7305577262904345001996) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 10000343173) (lf 70926621089889) (lf 8117234003248553295886) (lf 10000343173)) (node (lf 10920940896786378440740) (lf 878307492130979886) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 56630687899719) (lf 900812291967615016) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 1112516662316040228) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 3375413) (lf 8781650056275731136526) (lf 1812111379)) (node (lf 1564847) (lf 1144037463741677664) (lf 1564847) (lf 1564847)) (node (lf 16040845519) (lf 9150611983537613340730) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 8559919828922833928200) (lf 1941613) (lf 1941613))) (node (node (lf 85232590957988797898440714) (lf 3277151) (lf 8707863086577828479002) (lf 85232590957988797898440714)) (node (lf 1564823) (lf 1116976278525575192) (lf 1564823) (lf 1564823)) (node (lf 103971162662587912732344344) (lf 1035953266137808996) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859795) (lf 1062924286098440200) (lf 1859795) (lf 1859795))) (node (node (lf 2080612377) (lf 954870333587488792) (lf 1044943972181147718) (lf 2080612377)) (node (lf 103916399665325) (lf 8265105201110486532124) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025162911) (lf 1112510063635562508) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889607277) (lf 8707556834106585333772) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 11208351879) (lf 1157564759124410592) (lf 9445426598155821203470) (lf 11208351879)) (node (lf 128104447385737) (lf 107214464221236) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 9150368781461153497132) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243913) (lf 127555362160708) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 83418980840616371656237060) (lf 3178813) (lf 8117306064141126238228) (lf 83418980840616371656237060)) (node (lf 105564794618024) (lf 5829873772398985314328) (lf 105564794618024) (lf 105564794618024)) (node (lf 14698569875) (lf 1135012667536048192) (lf 14698569875) (lf 14698569875)) (node (lf 130307833233580) (lf 9445372551661757775880) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 33537051025429) (lf 3342701) (lf 1062939679261392932) (lf 33537051025429)) (node (lf 8120639513) (lf 9371657643955939688476) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 806221308240166920) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 8191345235418162102280) (lf 16712114405) (lf 16712114405))) (node (node (lf 1351843) (lf 878307490923020316) (lf 1071986461069115480) (lf 1351843)) (node (lf 9298023808194401697964) (lf 1144000075715706908) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838175) (lf 666610813599121422) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719085) (lf 8117414146134136815628) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 286727) (lf 115457138711704186634747966) (lf 9445624755439914237964) (lf 286727)) (node (lf 125906229469349) (lf 1135014319085289502) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 8412679154799943008286) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520133) (lf 999897533097164814) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 7379454317793297612932) (lf 3326223) (lf 891790796243107854) (lf 7379454317793297612932)) (node (lf 11068532865973856010252) (lf 1135014321366990912) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99740291233317385855844362) (lf 9371900847131911159852) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 128108608659657) (lf 135805524607064) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893331) (lf 3293511) (lf 1153002877057957908) (lf 10268893331)) (node (lf 93091568025198314593337364) (lf 783709905562746904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 9150548947436481200212) (lf 48934106587207) (lf 48934106587207)) (node (lf 1076488969238724782) (lf 8559982879317617229832) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 121508719730843) (lf 3449251) (lf 1071960072789884988) (lf 121508719730843)) (node (lf 12819325083) (lf 9150368772665060474908) (lf 12819325083) (lf 12819325083)) (node (lf 105181121531399715324264476) (lf 1062947927477813256) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 66527500640313) (lf 7305550241306580729868) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1089541) (lf 70927023808625) (lf 8707908114877520871436) (lf 1089541)) (node (lf 11745435815) (lf 878300894926897196) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 774711502401011752) (lf 581699) (lf 581699)) (node (lf 1099008067021611234) (lf 990890334245060628) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 3154370575) (lf 3195173) (lf 999877188910776334) (lf 3154370575)) (node (lf 15906218125) (lf 1144030866671910996) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 1144008871808729132) (lf 7449731143) (lf 7449731143)) (node (lf 7315742819) (lf 1153051258992459884) (lf 7315742819) (lf 7315742819))) (node (node (lf 84122774184073) (lf 3227993) (lf 999883785980379162) (lf 84122774184073)) (node (lf 516135) (lf 9298113859841822457880) (lf 516135) (lf 516135)) (node (lf 48934106603545) (lf 1026938370301657174) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023669) (lf 846751502642413576) (lf 2023669) (lf 2023669))) (node (node (lf 87421577519247) (lf 3473791) (lf 140746079010884) (lf 87421577519247)) (node (lf 68723839311925) (lf 8265042150715703230492) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 1112492471449255948) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615675) (lf 8559955859918876213260) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074183301) (lf 116061638510494949099438144) (lf 8781316789903305113614) (lf 11074183301)) (node (lf 10920940896786378424328) (lf 107214061568046) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 98531217821735768159698950) (lf 8486529186987256873000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 135802303053884) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403111059) (lf 3506485) (lf 9445777878926756741134) (lf 10403111059)) (node (lf 16040452263) (lf 1135032463510175844) (lf 16040452263) (lf 16040452263)) (node (lf 15034073288) (lf 7822320312737077985344) (lf 15034073288) (lf 15034073288)) (node (lf 62129722662957) (lf 5460875831733246869512) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 120409073901723) (lf 3375461) (lf 846766894463025188) (lf 120409073901723)) (node (lf 2023575) (lf 9372080980121890029592) (lf 2023575) (lf 2023575)) (node (lf 1794139) (lf 1117018059967430756) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 8117459179931387346952) (lf 2007157) (lf 2007157))) (node (node (lf 6509813785) (lf 1026927927625547800) (lf 8560280150977884684358) (lf 6509813785)) (node (lf 139100906021037) (lf 1008892085954936860) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245099679) (lf 1112511163147206668) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889361469) (lf 738667309266403340) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 7305658333200028598407) (lf 3227907) (lf 738668410120208398) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 878307492936286266) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 7084387488397454164012) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273269289) (lf 130849266237491) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 86321931657349) (lf 3350935) (lf 8781388850795878055956) (lf 86321931657349)) (node (lf 12886327464) (lf 6641539518842936737816) (lf 12886327464) (lf 12886327464)) (node (lf 51133264076869) (lf 9372081002112122585152) (lf 51133264076869) (lf 51133264076869)) (node (lf 1957999) (lf 666607516205088776) (lf 1957999) (lf 1957999))) (node (node (lf 51131384569883) (lf 3285391) (lf 8707908128071660404772) (lf 51131384569883)) (node (lf 16711622837) (lf 7822176177757792567324) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 806222407751811080) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 9445723832432693313544) (lf 16980549845) (lf 16980549845))) (node (node (lf 1859747) (lf 1026927927893983260) (lf 1859747) (lf 1859747)) (node (lf 9298023808193998979228) (lf 6346436652957855711262) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8657838169) (lf 738668407637180430) (lf 8657838169) (lf 8657838169)) (node (lf 141304224653501) (lf 8781496932788888633356) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358887615) (lf 1062926485121859596) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 878300894658461736) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 1026907583976079390) (lf 17114325151) (lf 17114325151)) (node (lf 57731139018789) (lf 1044913186862333966) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 122891) (lf 3277077) (lf 1044913185855406094) (lf 122891)) (node (lf 1941677) (lf 1035937878545055816) (lf 1941677) (lf 1941677)) (node (lf 1794243) (lf 8412724198492798189612) (lf 1794243) (lf 1794243)) (node (lf 128108608430249) (lf 1044956071842349148) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546515) (lf 3244363) (lf 8781650059574266019860) (lf 10671546515)) (node (lf 101716973625493) (lf 7822257240352062128152) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 8486529211176512684116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946281) (lf 6936714436824497684488) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121508719730829) (lf 3187075) (lf 108857557303364) (lf 121508719730829)) (node (lf 35738222026805) (lf 810733702350274588) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766869) (lf 1153019920025387016) (lf 139103053766869) (lf 139103053766869)) (node (lf 113643491687329514818043960) (lf 8559928838321111941132) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630585349) (lf 70927023743041) (lf 9445795892225754628108) (lf 4630585349)) (node (lf 15503515811) (lf 1008913530458210348) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 8412499016312405999656) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260004) (lf 98416626008090) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 113261375897743) (lf 3424553) (lf 1152999578523074574) (lf 113261375897743)) (node (lf 130304812884109) (lf 117660831318102) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 9150611976940543574062) (lf 7449731087) (lf 7449731087)) (node (lf 15906726115) (lf 5682227753418909384712) (lf 15906726115) (lf 15906726115))) (node (node (lf 101165338640532) (lf 3195229) (lf 990876586591584282) (lf 101165338640532)) (node (lf 1564857) (lf 9150548914451132366872) (lf 1564857) (lf 1564857)) (node (lf 66526963769429) (lf 1026943867859796064) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007219) (lf 8707709954294892953608) (lf 2007219) (lf 2007219))) (node (node (lf 122608365592731) (lf 3309953) (lf 1044957166320730180) (lf 122608365592731)) (node (lf 68723570810925) (lf 9150485866255372320796) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664186958) (lf 1112497969007476748) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 6051225687487578062860) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4764852231) (lf 141304359002305) (lf 693632412504244238) (lf 4764852231)) (node (lf 11342766217) (lf 878304193998700596) (lf 11342766217) (lf 11342766217)) (node (lf 8486466157489772093634) (lf 9371972902526925963304) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 1112519962461585468) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 3424567) (lf 6051225691885624573972) (lf 29139004497941)) (node (lf 11745419407) (lf 1135033563021803622) (lf 11745419407) (lf 11745419407)) (node (lf 1835208) (lf 9298113881832055013440) (lf 1835208) (lf 1835208)) (node (lf 110016824881924623630630956) (lf 639585918440816648) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 981886983818403986) (lf 3408231) (lf 990882084149559332) (lf 981886983818403986)) (node (lf 3825639465) (lf 7379409283991684235292) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 1117019159479058534) (lf 6241869851) (lf 6241869851)) (node (lf 8121131061) (lf 8781541966586139164680) (lf 8121131061) (lf 8121131061))) (node (node (lf 4362313753) (lf 1135014318682636312) (lf 999920069864292440) (lf 4362313753)) (node (lf 139101174472885) (lf 1026906484464451612) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 1112516660705427468) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672658288700) (lf 8191093036038052151308) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 8707601871202370748430) (lf 40134926082057)) (node (lf 12550791331) (lf 107214866874426) (lf 12550791331) (lf 12550791331)) (node (lf 15638012103) (lf 9150422824656682041388) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 140754065293380) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117108257235077) (lf 3522881) (lf 9445579723841686962196) (lf 117108257235077)) (node (lf 483379) (lf 8264852997332330070040) (lf 483379) (lf 483379)) (node (lf 51132995510293) (lf 9150548940839411433544) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826572574767) (lf 8191020976244990836744) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 4093878285) (lf 3457393) (lf 891816085010546748) (lf 4093878285)) (node (lf 12416524441) (lf 756690506821730332) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 1112473779482869768) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443416757) (lf 9445732839631948070920) (lf 16443416757) (lf 16443416757))) (node (node (lf 55528357437477) (lf 1135014318951071772) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 8412490003615593103390) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 846775145766289422) (lf 140752589668572) (lf 140752589668572)) (node (lf 139104664395965) (lf 990868890010025996) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1597573) (lf 9445881521099733975230) (lf 8560280119092047478796) (lf 1597573)) (node (lf 8412526037914533249156) (lf 963877533915988008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575613) (lf 1116979577060458526) (lf 12953575613) (lf 12953575613)) (node (lf 107598678058756990325784612) (lf 1071934784022142990) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 95118293049477) (lf 3162395) (lf 891790797451083790) (lf 95118293049477)) (node (lf 12684992653) (lf 1144024269602144328) (lf 12684992653) (lf 12684992653)) (node (lf 6241755205) (lf 8486529189186280128556) (lf 6241755205) (lf 6241755205)) (node (lf 136904835670185) (lf 1112516666208354398) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642887) (lf 3162451) (lf 8560027925209495666714) (lf 14429642887)) (node (lf 134702322458773) (lf 8486403077401597247512) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 1035944470044786772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13577380161132323242088) (lf 8117306057544056471560) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 990895282651873420) (lf 3416479) (lf 1062958370958917700) (lf 990895282651873420)) (node (lf 33539064504365) (lf 8486340029205837201436) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 639588120886624268) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284712) (lf 5682263784414951669772) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2483200005) (lf 70926889590849) (lf 6936642382528994508814) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1116999921515298860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 9150422822457658785832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 90167939989540) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 122889) (lf 3359023) (lf 8781641049076476379150) (lf 122889)) (node (lf 1360147564766552102) (lf 1026943873429831776) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1695887) (lf 9298185932829023305780) (lf 1695887) (lf 1695887)) (node (lf 16846282987) (lf 7305541231908302716936) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269787) (lf 3342685) (lf 1153006175592841242) (lf 1269787)) (node (lf 1564851) (lf 9371954879332323426328) (lf 1564851) (lf 1564851)) (node (lf 66526426865689) (lf 1135030259722092640) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023603) (lf 74772696825864) (lf 2023603) (lf 2023603))) (node (node (lf 999886538786652302) (lf 878304192119652376) (lf 1153049056546455620) (lf 999886538786652302)) (node (lf 106115557187765) (lf 954848890426392604) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025195735) (lf 135799081992204) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816699) (lf 693631314334793740) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10134560903) (lf 141304224751841) (lf 8191048001141289992206) (lf 10134560903)) (node (lf 11342749833) (lf 963877534721294388) (lf 11342749833) (lf 11342749833)) (node (lf 8486466157489704943750) (lf 9371981909726180720680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 16576610372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83417800140907063963435012) (lf 3359035) (lf 8117261028144852451348) (lf 83417800140907063963435012)) (node (lf 11745468585) (lf 139651063988336) (lf 11745468585) (lf 11745468585)) (node (lf 14430150867) (lf 9150593972437638709312) (lf 14430150867) (lf 14430150867)) (node (lf 110016824881924623227781164) (lf 8190993954647226564616) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1946378253) (lf 3195245) (lf 8560181053094384680996) (lf 1946378253)) (node (lf 4362543129) (lf 8412426952121298173980) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 1144052852273938544) (lf 14967087323) (lf 14967087323)) (node (lf 7852564565) (lf 1044909887320686600) (lf 7852564565) (lf 7852564565))) (node (node (lf 794649) (lf 878296495806578716) (lf 1153042459476590680) (lf 794649)) (node (lf 103915996946589) (lf 9150620974244193681436) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329693) (lf 1071955127001006092) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768189) (lf 9445471633052583362572) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 110512261111943) (lf 3195149) (lf 7305757407988951777294) (lf 110512261111943)) (node (lf 128655344124076) (lf 900827140743299136) (lf 128655344124076) (lf 128655344124076)) (node (lf 127556839325832) (lf 8412616112101741101100) (lf 127556839325832) (lf 127556839325832)) (node (lf 66528037642281) (lf 1062958375723958342) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7822122132367603810436) (lf 3227973) (lf 1062930883168206868) (lf 7822122132367603810436)) (node (lf 1532083) (lf 7379454317788934766616) (lf 1532083) (lf 1532083)) (node (lf 134705007206549) (lf 9150611991234194735176) (lf 134705007206549) (lf 134705007206549)) (node (lf 110620845065368920025317422) (lf 9445399573259522048008) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 51129237020685) (lf 3391859) (lf 1062952873400762428) (lf 51129237020685)) (node (lf 1531963) (lf 6862963500321660567580) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 135798813392904) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 8781713103371979554824) (lf 974935) (lf 974935))) (node (node (lf 88255274378863047984037892) (lf 878300893987373086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 8265006123018195828766) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 78073312083982) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345000124) (lf 1071933684510654476) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 286725) (lf 70927023825007) (lf 8560181039900245147660) (lf 286725)) (node (lf 125906229436579) (lf 1035935127282958366) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 8486403080700132130846) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 135799216209934) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 756688309476966532) (lf 3162383) (lf 8707709957593427836942) (lf 756688309476966532)) (node (lf 59927477723173) (lf 1035935129564659776) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 954857686519414828) (lf 745551) (lf 745551)) (node (lf 108807751488355205487591464) (lf 135804584968280) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1237015) (lf 3211591) (lf 999880487445659668) (lf 1237015)) (node (lf 33538661720085) (lf 7822194189957278826520) (lf 33538661720085) (lf 33538661720085)) (node (lf 134155184283796) (lf 8265105231896812109908) (lf 134155184283796) (lf 134155184283796)) (node (lf 140203773452463) (lf 693629115311538184) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506572230805) (lf 3375481) (lf 9445624781828193304636) (lf 121506572230805)) (node (lf 12685107355) (lf 9297933718055750565916) (lf 12685107355) (lf 12685107355)) (node (lf 105181121531399715726983196) (lf 1044933528968298504) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2039929) (lf 6051171644292049518604) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 70927023841393) (lf 8707863078881247084556) (lf 1597587)) (node (lf 6912548903) (lf 1116999921246863400) (lf 6912548903) (lf 6912548903)) (node (lf 17248559289) (lf 7822194198753371848744) (lf 17248559289) (lf 17248559289)) (node (lf 130307766132901) (lf 135799618699284) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 94568470126724) (lf 3178785) (lf 8781541969884674048014) (lf 94568470126724)) (node (lf 15906218149) (lf 116561319690324) (lf 15906218149) (lf 15906218149)) (node (lf 7315496973) (lf 9150620983040286703660) (lf 7315496973) (lf 7315496973)) (node (lf 1117020815994978472) (lf 1112519965414375528) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 48929945329673) (lf 3490135) (lf 8560136011600552755226) (lf 48929945329673)) (node (lf 9002857884217955877012) (lf 8412670144302153367576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 8486511197877514797142) (lf 53332287348821) (lf 53332287348821)) (node (lf 958563) (lf 9445471630853560107016) (lf 958563) (lf 958563))) (node (node (lf 4228112399) (lf 3383707) (lf 127550328864836) (lf 4228112399)) (node (lf 68723570860061) (lf 7822284264148849655836) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 806234502648332300) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056315) (lf 666609716570521612) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 70926621089857) (lf 8191020979543525720078) (lf 11074084997)) (node (lf 10920940888539839889416) (lf 963877534318641198) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 98531217821735768226848834) (lf 9150485872852442087464) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131407277777095) (lf 1062947929356861476) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10134659219) (lf 3391797) (lf 9445732842930482954254) (lf 10134659219)) (node (lf 1433743) (lf 1035953271707844708) (lf 1433743) (lf 1433743)) (node (lf 14966972559) (lf 9298185936127558189114) (lf 14966972559) (lf 14966972559)) (node (lf 62129722712165) (lf 8707493781512778776584) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 85232590957989897410068490) (lf 3318163) (lf 8781650062872800903194) (lf 85232590957989897410068490)) (node (lf 2023615) (lf 1134990677303492632) (lf 2023615) (lf 2023615)) (node (lf 103972048137830297584173080) (lf 9150621013826612281444) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1859763) (lf 1071931485487398920) (lf 1859763) (lf 1859763))) (node (node (lf 253981) (lf 963853888912556043) (lf 1062958370959065158) (lf 253981)) (node (lf 103916399665309) (lf 9298122869240100470812) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862863) (lf 999876089398845452) (lf 140202833862863) (lf 140202833862863)) (node (lf 68727732019261) (lf 8781343810401557757964) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13355835527) (lf 1157564759124410560) (lf 6936714440123032567822) (lf 13355835527)) (node (lf 12416524425) (lf 1116999922052169780) (lf 12416524425) (lf 12416524425)) (node (lf 57730333745223) (lf 6862999537914772619308) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243881) (lf 135805256138820) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 86321931657363) (lf 3195197) (lf 8191093040436098662420) (lf 86321931657363)) (node (lf 105564794618024) (lf 7822122132363240767512) (lf 105564794618024) (lf 105564794618024)) (node (lf 8043744303020015894674) (lf 1144019866925006912) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138554371817644) (lf 5682263782215928414216) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 51129237069845) (lf 3211631) (lf 1071946878650351652) (lf 51129237069845)) (node (lf 12953526453) (lf 6346436651858344083484) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 630578722608611336) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 8560280116893024223240) (lf 16712114389) (lf 16712114389))) (node (node (lf 15235063971) (lf 954870333855924252) (lf 1153051255569743960) (lf 15235063971)) (node (lf 9298023808194401697948) (lf 9298275991627431346204) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313305) (lf 806225706689396750) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304224719069) (lf 8191201122429109239820) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 155659) (lf 115457138711704186634616894) (lf 990868890010189836) (lf 155659)) (node (lf 125905424130181) (lf 1144021518340046878) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325179) (lf 9371909846634584522782) (lf 17114325179) (lf 17114325179)) (node (lf 64328745951333) (lf 1112511163281424398) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 900812294652502150) (lf 3178773) (lf 78071231709198) (lf 900812294652502150)) (node (lf 1417381) (lf 1144021520621748288) (lf 1417381) (lf 1417381)) (node (lf 1695939) (lf 963864885774172204) (lf 1695939) (lf 1695939)) (node (lf 128108608659625) (lf 130853897093208) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10671562903) (lf 3342663) (lf 8560280123490093989908) (lf 10671562903)) (node (lf 93091568007182266614972436) (lf 7822230218754297856024) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775721031) (lf 8412724220483030745172) (lf 52232775721031) (lf 52232775721031)) (node (lf 1144045712696787118) (lf 8707556831907562078216) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 103914386137229) (lf 3473785) (lf 1153024867290513468) (lf 103914386137229)) (node (lf 16845856923) (lf 9297942725255005323292) (lf 16845856923) (lf 16845856923)) (node (lf 123709890978005) (lf 1062924286836965384) (lf 123709890978005) (lf 123709890978005)) (node (lf 113643749955258445950943320) (lf 639588118806249484) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 872488965) (lf 70927023808609) (lf 8781695091172493295628) (lf 872488965)) (node (lf 11342766215) (lf 878307491996762156) (lf 11342766215) (lf 11342766215)) (node (lf 680003) (lf 9150359772062875484200) (lf 680003) (lf 680003)) (node (lf 9003074085041039229092) (lf 1044933529773604884) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81605370723245044522893318) (lf 3309861) (lf 1044913185855569934) (lf 81605370723245044522893318)) (node (lf 103915460010125) (lf 1008923977362178134) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 9298276000423524368428) (lf 5302181903) (lf 5302181903)) (node (lf 8255283307) (lf 1153057310131617900) (lf 8255283307) (lf 8255283307))) (node (node (lf 101715094446217) (lf 3277145) (lf 1044919782925172762) (lf 101715094446217)) (node (lf 319511) (lf 9371900836136794882072) (lf 319511) (lf 319511)) (node (lf 66526963769431) (lf 9371972927815693402198) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056437) (lf 8117414143935113560072) (lf 2056437) (lf 2056437))) (node (node (lf 122606218076311) (lf 3539327) (lf 1044956066809086020) (lf 122606218076311)) (node (lf 35738221912093) (lf 8412616103305648078876) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 98415686483980) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 8707529812508821061644) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1105927) (lf 116061638501487749844697152) (lf 9445399576558056931342) (lf 1105927)) (node (lf 11342766245) (lf 1116999921649516590) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 1026913081534218280) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 103366106218556) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161240211) (lf 3522869) (lf 8781713106670514438158) (lf 14161240211)) (node (lf 12819226767) (lf 1144039662764933220) (lf 12819226767) (lf 12819226767)) (node (lf 15034073288) (lf 9371846814931498893376) (lf 15034073288) (lf 15034073288)) (node (lf 68727060930605) (lf 5682236760618164142088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 837756402579759250) (lf 3391845) (lf 846766895805202468) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 6346391615862070296604) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376104027) (lf 1135032458745348196) (lf 6376104027) (lf 6376104027)) (node (lf 8389599349) (lf 8191246156226359771144) (lf 8389599349) (lf 8389599349))) (node (node (lf 532511) (lf 1035935126880305176) (lf 8707863110767084290118) (lf 532511)) (node (lf 139100906021021) (lf 9150593952646429409308) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 1044912086343639052) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727329366077) (lf 7305649320498383061004) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8117306060842591354894) (lf 1122313)) (node (lf 8560118005452542083208) (lf 954870335869190202) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 7822257251347178405932) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642341) (lf 130853897093188) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516339658901) (lf 3375425) (lf 846758098370002964) (lf 99516339658901)) (node (lf 12886311080) (lf 7084261376612771282968) (lf 12886311080) (lf 12886311080)) (node (lf 64327672078421) (lf 8412670170690432434248) (lf 64327672078421) (lf 64327672078421)) (node (lf 69826572574827) (lf 7305577260705321746440) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1946329101) (lf 3309935) (lf 8781695104366632828964) (lf 1946329101)) (node (lf 12953526441) (lf 7895963154052764991516) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675162) (lf 1112467182413004808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549813) (lf 8560289124092278980616) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 1035935127148740636) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 8412471989217083588638) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 806234502782550030) (lf 15101321437) (lf 15101321437)) (node (lf 141304224522429) (lf 9445579719443640451084) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1106053) (lf 140204578824415) (lf 1071933684510818316) (lf 1106053)) (node (lf 6641602578041397330052) (lf 878304193193394216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 9150611968144450551838) (lf 1581121) (lf 1581121)) (node (lf 64328745918533) (lf 1112516660839645198) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 221195) (lf 3326229) (lf 1062927584633323534) (lf 221195)) (node (lf 12684992677) (lf 109964249923656) (lf 12684992677) (lf 12684992677)) (node (lf 1925315) (lf 1008900882047959084) (lf 1925315) (lf 1925315)) (node (lf 136904835899593) (lf 1112519964609069148) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429642899) (lf 3260747) (lf 8781713109969049321492) (lf 14429642899)) (node (lf 103915996881045) (lf 7822284261949826400280) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 1026937270790029396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 70926084202605) (lf 738665110243147784) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 846763051944411276) (lf 3219847) (lf 990900775847247940) (lf 846763051944411276)) (node (lf 35738222026797) (lf 7084387479601361141788) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218709) (lf 1153057303420731400) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283625) (lf 8707502790911056789516) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1409392645) (lf 70927023611969) (lf 9445804899425009385484) (lf 1409392645)) (node (lf 11745419399) (lf 1026927928967725100) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 8412553059507934543912) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008067021611172) (lf 135800021352474) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 927837191354310790) (lf 3457321) (lf 8191345238716696985614) (lf 927837191354310790)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 7084387492795500675124) (lf 1695943) (lf 1695943)) (node (lf 16846266603) (lf 6051162634893771505672) (lf 16846266603) (lf 16846266603))) (node (node (lf 828746454143238280) (lf 3244381) (lf 999883785980543002) (lf 828746454143238280)) (node (lf 1515687) (lf 9371909843336049639448) (lf 1515687) (lf 1515687)) (node (lf 53332287332377) (lf 9150612004428334268512) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056439) (lf 8781496930589865377800) (lf 2056439) (lf 2056439))) (node (node (lf 122606218043535) (lf 878287699444989976) (lf 1071978764487606340) (lf 122606218043535)) (node (lf 68723570745373) (lf 7896161312436369653788) (lf 68723570745373) (lf 68723570745373)) (node (lf 105784551419033653416149022) (lf 76971719942156) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 6936669403027247153164) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4764917767) (lf 141304358969569) (lf 7305604285601620901902) (lf 4764917767)) (node (lf 15637749927) (lf 878307492533633076) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 1035920280788975656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 108863664209988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46731190542357) (lf 3473719) (lf 6936669407425293664276) (lf 46731190542357)) (node (lf 12819226767) (lf 1144040762276560998) (lf 12819226767) (lf 12819226767)) (node (lf 5839167571) (lf 9371900858127027437632) (lf 5839167571) (lf 5839167571)) (node (lf 110016382146554406048989228) (lf 7305550239107557474312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 981886983952621714) (lf 3424615) (lf 1044925280483311652) (lf 981886983952621714)) (node (lf 3825639449) (lf 7822131141761518780444) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 1144040757645934694) (lf 8255168603) (lf 8255168603)) (node (lf 8389566565) (lf 9445624753240890982408) (lf 8389566565) (lf 8389566565))) (node (node (lf 532509) (lf 1144021517937393688) (lf 1044956066809086040) (lf 532509)) (node (lf 106115557073053) (lf 9150611967044938924060) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371950412022486253726) (lf 1062947927746248716) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852565098911132447113276) (lf 8560027917512914272268) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 8781388847497343172622) (lf 79791760605869319544422404)) (node (lf 15772115107) (lf 1116999922454822970) (lf 15772115107) (lf 15772115107)) (node (lf 13490512009) (lf 9297996777246626889772) (lf 13490512009) (lf 13490512009)) (node (lf 66527500738601) (lf 108863664357446) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136316053) (lf 3547567) (lf 81369766592532) (lf 117110136316053)) (node (lf 417827) (lf 8412426949922274918424) (lf 417827) (lf 417827)) (node (lf 102762974726248130400632900) (lf 8486511190180933402696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324327) (lf 8559955857719852957704) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6241361933) (lf 3482023) (lf 103359999148092) (lf 6241361933)) (node (lf 16711622825) (lf 9150341751067296202780) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 806234502379896840) (lf 68725718605909) (lf 68725718605909)) (node (lf 991351) (lf 8707908112678497615880) (lf 991351) (lf 991351))) (node (node (lf 55528894308389) (lf 1144021518205829148) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 774706004842872862) (lf 8523358271) (lf 8523358271)) (node (lf 1859683) (lf 1112492471583473678) (lf 1859683) (lf 1859683)) (node (lf 139104127525053) (lf 999876089398984716) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204359) (lf 9445881518900173848766) (lf 8707854071681992327180) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1008913530189774888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744829) (lf 1134993975838375966) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307766132963) (lf 1071955127135223822) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 94568470126724) (lf 3195163) (lf 8117459183229922230286) (lf 94568470126724)) (node (lf 15906349229) (lf 1008922877850550356) (lf 15906349229) (lf 15906349229)) (node (lf 7315497029) (lf 1026915280557473836) (lf 7315497029) (lf 7315497029)) (node (lf 1117020816129425576) (lf 1112518865231642718) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1253401) (lf 3391829) (lf 8781388854094412939290) (lf 1253401)) (node (lf 6936804533563976614036) (lf 9150485864056349065240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 1117009263874408532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1657395039200723052) (lf 8191093033839028895752) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 990895282651824268) (lf 3441021) (lf 1071965570347876420) (lf 990895282651824268)) (node (lf 33539064504349) (lf 837755300114546716) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520916) (lf 1112467182681440268) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445854497302812360888) (lf 6051198665889813790732) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630683653) (lf 70926889525345) (lf 666610814739972110) (lf 4630683653)) (node (lf 1384489) (lf 1135014320024813612) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 9297996775047603634216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616103) (lf 135800692441124) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 106505) (lf 3408175) (lf 9445723835731228196878) (lf 106505)) (node (lf 1360147564766552078) (lf 123158389456992) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 14966972615) (lf 9372062981116543303732) (lf 14966972615) (lf 14966972615)) (node (lf 1958123) (lf 630578720528236552) (lf 1958123) (lf 1958123))) (node (node (lf 32437673631771) (lf 3162463) (lf 8191345245313766752282) (lf 32437673631771)) (node (lf 1466535) (lf 1026904285441196056) (lf 1466535) (lf 1466535)) (node (lf 66526963769369) (lf 1144037459111051360) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056419) (lf 990866690986770440) (lf 2056419) (lf 2056419))) (node (node (lf 999903581552459926) (lf 878307490654584856) (lf 1071986461069115460) (lf 999903581552459926)) (node (lf 106115557187757) (lf 9150539909450900865052) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862875) (lf 990868890009886732) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 8117261023746805940236) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208302727) (lf 141304224751809) (lf 8559982882616152113166) (lf 11208302727)) (node (lf 15637749925) (lf 1008913530995081268) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 1116985074618597416) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 120958292295748) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980732527781374738436) (lf 3391803) (lf 8191048004439824875540) (lf 83418980732527781374738436)) (node (lf 12953444525) (lf 1135043458626453624) (lf 12953444525) (lf 12953444525)) (node (lf 14698586323) (lf 9298167925027583557696) (lf 14698586323) (lf 14698586323)) (node (lf 139104127639781) (lf 8559928836122088685576) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 4093878299) (lf 3244397) (lf 8707755005684329529380) (lf 4093878299)) (node (lf 8120705081) (lf 711654510547943452) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 9372081032898448162936) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 1062924286098604040) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756967207314882584) (lf 878297595318222876) (lf 1071978764487606360) (lf 10625756967207314882584)) (node (lf 139100905971885) (lf 9298194926834138529820) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338141) (lf 1112519959240359948) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180253) (lf 846753700323491852) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 92919001325701) (lf 3244301) (lf 846754801177296910) (lf 92919001325701)) (node (lf 128655344107682) (lf 954870336271843392) (lf 128655344107682) (lf 128655344107682)) (node (lf 647245) (lf 900814490990870572) (lf 647245) (lf 647245)) (node (lf 62129453998121) (lf 1071965574978715718) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7822230220957885309074) (lf 3260741) (lf 1071938082557165588) (lf 7822230220957885309074)) (node (lf 1466531) (lf 7822176175558769311768) (lf 1466531) (lf 1466531)) (node (lf 134155184283858) (lf 1035937872975020104) (lf 134155184283858) (lf 134155184283858)) (node (lf 110621361578709332567638062) (lf 6051225685288554807304) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 51131384569877) (lf 3424627) (lf 1071960072789721148) (lf 51131384569877)) (node (lf 11585104751533025091634) (lf 7084324429206577840156) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057693) (lf 891811141637423112) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 9445795890026731372552) (lf 2040055) (lf 2040055))) (node (node (lf 88255274414894044026257412) (lf 878307491057238046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 8412580075608140677150) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 135799216046094) (lf 15772459235) (lf 15772459235)) (node (lf 9445872513899808129212) (lf 1152998479011282956) (lf 9445872513899808129212) (lf 9445872513899808129212)))))))
set_option maxRecDepth 524288 in
private def p39856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6e2ae85a0a6b31eec40e42d785ae0d3a9abc05b008a021a99fc5a30b421edc3b6933ea6ab40443c5902487230bf42068390a6a705d40af81791f7d4d46010920ea4c71dfc931534f8e7e1af43298712a69b17ac2c4534b85fa0e4244ec89d01be2654447534983ca09fa290c7850a41255e4c68956a68f1e6c1a753458d7e1c3a9a1c02104354d0618180fa91cb484c472533f89f64cf6997874aa67717a42c25339821e4bda99bc02309354c1e0d993069123265c4485335821e49fa449c98511254cce01b803f1fe14cc644e899511f14cbe21a86c109354b7e3c292dea65b031406e532b8bce160a994c02709354c9e2b48152a64b07b4140532390261c3a14cc04b0532029a990c4350e954c7e35f849aa63b079410b48e7932e239a98dc5dd0b114c660109308a62f016c907527b853249ea98ac5f109a522164768884a627204438748ab92da22aa49ac99712694c469278588a61f05e42c4530d8192200a985c05b01614c2635f8280a60f0324982c56902a14c0e3c287810b9d45ce308861522e54c0619f87470ca125664ac843c91470b4c05947e992da228a3eec7dd0fd21d2a97fc1e504354bf64b1893aa5f70c0417f802aa5f3484436c445b886248241a7845908b608ac25f802b09c6147a97bc08b01120dd409a52f5844e47b2979c4a7006e026c90886d692c7251c4b145d586ea04e22e9c5d50922174a978c49309321742977c1170a3d4ace3c0840f256520763c0881ca5db1ea43bc88270dea2032975c2fb01de0dac191491b923612323d0c77f0f4149be3bf926e8f4b1dfc3d2495d932e2572917c77f245d23c6478830ca5d30de4917438185ea04fc1c052e785ea0e024d2c9a713494b963bf83770f3d4b8e2ac81ab028123ee4cb88faa5c324144ad526f8d3a49ba96fc4dd0a414b7644288ed120523264c688c8a5b7036418648dd934e237296cc16b21b14b5e1188652a5ab3e8c0ae90d8a5a7187c3a552d18efe1a643cf52b98eee0d6495c52c788261c32492c7770ea614543ca92c712494b3e3b78324a59b18a410e48cf82fe3efa43ac875119d0c36179830ca5971e043d88818923f267448f487390e604aa964c2fb07aa0d9c3b78322a58f269c4c352bf86c61ddc95f52c5a57a092a45bc977116d4b0e479898b931a262a4c8c76b0ff921ce4398990864f0bec19352c18f621fea95fc24b0f2a4af645b8977131d4aee17d836706454ae63ca830b0383231c4c441bd837a0d140e050d7a1ae05ac87948f590ea23d28a0d14102ba407295bc77f0eca4ad419b879e92f71dfc3b4836d0f3d21de43b897b0e5522669508898a56b17f432948f191e2231e4ce88c6a5671ef440e48d190ee234419848b5931a22d24a9c9a712a525d64bb8974a5631d0c1a752af8f621d2a956c77306494aae3c08413103a207c3a182cd069d226e15587fc90e721cc44d432185f60f4419052a985fa1e043de874aa54f0bec190432585f60c92952c7ad06ff0bd41bf52a392a6269c45852a1934e249294fc7b110354a7635c929b83ca09ea94cc0df252f23fc44ac96d11294a5626e85029007158c0a8431f85f60c7a3ffc8030e5e1ffa949c7850226137428f52918efe1d9493346378f0608d430286508c6318c43988636827713b42799044826704ec19c8132a51f338469f88471a854a361ba8139069209ba945c335068609ba944cce31ab220ac6ad528781920542942c7710c594a0e42d840910394a0602480a0a4ff0dc409c527d884e10841a7495992021a14437c86f12b10ace159927b8096028a4afc95f11fb261447e5279809206440504c4b86e61e92580cc4b0efe2c0293bc54b24eb23ec4cb892a96032c049318c4aa4e70b0419888c1131a235222cc43108b149c63bf926f86ee1e92283c6110e363532280c5010e66141a936c72f0e8213fa935c8130be21c3c24c85cea4d308c432a526786ee1e8a598cb3116562cd42938b3aa4cb03dc281526386f21e92598c535166214ac59245358a5e14d4591526196962cdc2958b2ea4bf08e42fe8650a4bb1d943ce525b885621ec47c843b09d2026c0ac85a4a4b30b2438652578856127c30880350879495624f86110dad494e1b38428a4a32204927c96d12714936215849f0c32010421e524b8ed61d2a924c6b90935491e01484bb0d66126a922c5d909a5490e020842b087a07fc920c901115f251c457523f8aca1d2a91ec411069d48ee35986e4a4730a843725237896e134291ac4bd09a148ce2b4849aa463006c913522f8ec61e82916c01b24570a840515229897a4892913c2930145489616380b2a447008400d922184d6022a4bec99d12f924164ca8904a43f0cc446289a711a1472e23291caa43b0974045521b89761342076c4150f6203b290cc2a70dc9221e4ca8886a42f134490ac4b90be9484e4ca889c9113227c4cb8888a423258c4a38882a41f12f4059520d8926133a28ac4d70a2903b63c085c910a62072073c0e701da00aa905c4c50e2148263c18231069d481e20787bd072148163ae86cd23f1480e3c08707240308e432b51ffa3fe35543398c58a3ff196c3308c5ea3fb196c32f8d0299730d641af8cb8a3f708c432851f98cb617e430d51f786a60bcc0fc83a9061547d6089851ea3e709a412b834ea3e301a422e51ef86a60e5420d51ed8bf219123c7c7770f1d) (ReplayFast.packedGroup 6 0x160a9c4c6b3271150d615680a4a867224c45054078ed2501aa18c50f284d50be161827aa85b032407d942b840600aaa14c0fb0eea03f2a13c4ad0c7a111aa12d2dd0879508e35b94218d6a1d2a9c3c78b270d507e07d80fd0eea4a9aa0ec6e709361f0c2a6858aa8371dcc1935419a6da505e0f68632a82b1fac3735413921224daa08c50f0891503e14a86e4a81b0b64140540b8c1210f2a04c91112814f2625693c8871f15b41c78154a80f0db43d054058196139a9bdc025043504169bd832281ff041400c80fea80715842b1934aa8031ae414a827aa7ff1b7c24d53fd8ad61d2a9fdc6e327f31fc49aec7df26ce4d743a553f784be0ba290cc6b324314fd6021922aa7cb12749f253f3898602ca9f8c4f501bd4fbe14a826b05d14fb6279843aa7d7118c9f353e98fd61b8a9f3c61508794f9627a843aa7c713842e5851ea7c31ec441053df881e1ef441052d38c4a4b4a9eec5fd0ca14f6e24986e4a7b3137428f53d78086028a3f4c7e909194f5630486e4a7a70b1c94853d18a9e16129d3c54f274d4f3e9e6843aa793185423193c8a79b241447c53cb8c2a11c421e53c9887a18f447c890508954f1e31386e4a78b0adc94853c388164d2a9e0c5b7277f251448546878d0e07d434153bd8eda1ff29d7d3af27714e7e01f939ea777018404453b9818a059c0a053b78f7e0e429dac34f2767045408c802aa76303140a053afa6624d8a9d6c29326d94eae3238454a75323e42aa88d6a74f176c2c25233898a48ca9d2c889015d21b6030802a828b09ec13e81e106fa21b44508144a747247449b53a1a6f2021a9cfc6d712be4d8a0f8c80f11da26aa00ac0e303e200529cec2c5069d4e6e16380b49237153c48d539989da10ea9cbc1e300554e560be803701354d8e27a8440a69f0a3c10d533f92de1bf2991d2130aaa050400988d6a627155497ac0c502894bce31e844aa5c725bc48652b9808e0974043526ba3e60bb2932c2c705d9496e26480b4a3fb124c13d40b78986019c05b51ef8c8e11628f6c25504ce0d3a4dac4c300ce02c24d3c25f05dd267617e933e9337128492d4959885625624cbc10f0271265639b934e931b024c97949858eaa4ae2492c52b1249260e262926a9303131498a497f8d7a4c4a4bbc4c5264525b604b92e292a31dec97a453f8eea499229ac53f0a69253e3bd91ec8c8b1dec322443b885610ea21fc42b087d11062158440887310ac21c443d885610f228ac77d0a291e4e3bb87928f231ddc3c847958eee1e5228bc77d0a2d203e3bc880e901b1de4406444d885a11320a3c097028d051604b81448287025c0a14447885a111a225c42d0895252e32e91fc8283025c0a0430b85e60c2a187c2f3061d02be04a80ae889310b4224491587e247ba04dc093013523de264936291c723dc47148c391ee230a45dc8f7117522e647b88b891db263448a48d3931a234a00ac8ed002923ae47688ea914b23b4452489791da225a446c8ed111924464cb8910915b265c456455b9296156a493c94b124d24864a58920928f25dc4a8493f933a266a498c99d129d237e4ce88de917b269c45e492f928e26d2474c94711d124b64b6892e90db2614436491d930a24b2484c9851211136e4ca84da91af265446b486b932a21aa48cc995127d1cae4c1872a922f2604395491592fe1caa2adc9310ab5136e48e84da891b245c2464913922a1232488c9130919236648c848c91af2444246433191b20cc246ac8d70661234e46a833090e3234c198401590e20052436c86d002921ae4358014a6e710ac2388611006a127c9b952e98efe4ba2976c3ff25d94b5e3c192d6a5df138c977529f8f024a7a968c37725a14ade34592b6a56b1e0c95a52838f024a0a92ec77f24b9312e3bf8c4aa4cf1dfc933525f8f06497a934c78324d1495e238925688bb10c422e4455886211528f8c43123e120663c0881890431e04410481b8f02206a273c43309cd1e8e3bf87a28f3f1dfc3cf479d8efe1e7240fc781103d034618080d086470bec19146538f06194a900c7832401195e3c186568c9f1e0c32751f78ebe47da8fdc78323f519463c186508cab1e0c32a44578862115a303c4350c0d47d63c291f48a3b1e1428e45258f0a149228fc7850a3d148e3c2852285b7132416d53018e7a4c0294ec4bd26154a4614d929c8d331a64948539380ce130c91253918dfe16e44b5c96b128b25b44a2538f851e4a6a9c6c2170ee64aea9c5c25f04354e26260849aa70f20246ad53678ac24d9a9c2c1e500554e0e287848d0892244c4cb8906a70312442d042cb85960d3a4b7c94712dd4dfe40486fea6fb0b4c38648a38992228a9bdc04d04354de602e805f069d4dde31e8682a5474a8c1225375852602929b9c43d26e3257c36b487980860282048c8ed10f1023e047801701214dbe3b587faa6db1afc164827aa6d717cc26953698fa216224bec3310e5625f4469422184c60d3a10cc2210036086216dc06505b602ca9b3c55f0e954d961b88367020109b6136834e91b70cc447b88da913f265c44f536385b24d12992c6c126494d8635386a50bfa195a9afd35f1f6e05847f2535f82ba05dc892487d932e21f2728ce511ca60d3a9aec433093545e68bc87c92301481e17e9206890b2a0c547882f151511fe01f8487090a11fc27a858b087624e649c896d11fd)) (q (ReplayFast.packedGroup 6 0x3f5c30c902c8fcf1f9c3b885a6aa6310442069308aa5f1ea4a6f87d5127e26a28aec055095e02ba620d15d188152063aa9480aa5b262c4b9552b8eb61f4aa91c66b17b5544e46e8998aa1319f43338d00aa0f199433d867f18b145be3c187810e1145a603484589a1b013407d4d078c22184c71d4b31966214d4298cd070a6214b46894d079a1a14dc69445358a7a14d42998d06a2c71a3495a515da2ba458c33f867118a1458e8ae8c5f0cf235328aec67b0d0219d46274c419882457467d86771a054576339867d19f931066228c470cde31028abc4bb099945469288584a23b23ec9f250e980aa112a473c119021e02220dbd51311ce45a40db90e92a12457422f916f22da128c88e8f210086028c8b19157055217a427893e522a223fc3e8916ba49e163288ed15d08be544c0db90e90062048c05e9073097a489c4739169036e43a4a8480172a0e02c48ab88ff09ea521c44a911d22d545be8ae845f2a26239c8b481b721d2542415693f501463c8400b802d2a0e455c09180bd11fe13d4a439073112a45ac25e80b1223b037c0d980c522394576a89915d09a2486c25e916f20e61aac05e916d27ea3c828aed51311ce45a4a8484d1095212f425c84b720e645ac8ae80bd0a9e177c2168f210086028c91582a922da128c04a915111ae1f44499858891cf239ca89d5131fad239ea3e88e7036e43a4a84911d2a4645aca3888a112121354269845f095212f425b907322ba0154224850f22c554a625e84ceaa4f12c4a92c8090b71548e473951f8972134a8b8c1952a15239e2ec81b721d254242f785f322c645ac8b881252a263f5ca8f8283055a0aa48b691510f96106447388a903be06840d2911d2a43062ca90880291cf06dc8749509113e239ca3883b9223a0df42b1818b02aa548600c80a0aa3f06dc8749509014a028c0c5804322ae447479081a508de51eaa8ec91911f14be625392f90135546e287951980aa11229dcc5552771545e35c827eaa2b13c49d3550f9272162a9abc477099d06de0db8e458092489a721c8a5127906de7228e431fae02fc05d8f2120e6011402d929d097a02cc20882d326ae53fc8b781ad036e117c23b911d22d6458c8ae84b10bc6543aa89c0bf01763c84a339072aa2312aca87c50f28c5543621d89390b095426a8481591c8a390ca868f212a1e3f5c0ae80bb02ee447483991690ac64a1c25e81b1035a4d5aa87d50902b24a02a86d50902b202fc9408fd6aa13056487495091fae05c48a8950b8552029209bc337026d54260b790e8aa0f012487493e522ad5416097831301f5540e0aa802504fd540601a846f27d9519e25e9466a9ff0224045810f23d953f606494fb870e0552933c69d24cd53e611c8650a9ef1ec4a7ac5c3250553ce2e192830e8247d2a78c02b25f608cc1a7523d8e861cdc11c923c8f671ecc3da849aa9df0ffc40651ef88f201848f754ed8d7e4e3aa75c7b110a61fe2a74c7550f29539e3d792e6a9cb100c9a554e38eb216043ea54e187a610a29f9c06727e5537e3d4880ca9bb1d641ae83ad25b5536e3b787b726960cd42059291254d53661f092eaa9af05241c854d58d661b9aa69c7b110394c6e2a7931aa9a31574262849aa94f10b4a53520b9026482aa67c7b704fd533614781e50932158c2b0929b278609faa65c415104153260ac82830135531e46b858b298b1aa4a61c7c30dcd53062739422a8871acca21849aa97f22dc465546fa8de4a1aa5dc2452976186aa52c55d294952f624c86e4a97724c445954b989321682a5bc06324f952d63c892c3083552ce2aa8584a96312349278582a95f1dfc34f54218dd61b943d99420a95b4e9c2a7946aa957126437154a9824e037aa53d2f30d56523aa52c4c70ba1528ea14874aa91715a40e152338d7e48caa06c77329154cfe35f940c91b34cfc46c54a18f6e4d2a920d24103f9527e01a849d09da11bc99d8939087552760db80b0a937007c0805499804209eaa4bc5fd0e9552562b386c30935524e4b188d8a923010430c8440a91f2424489548d8092060c050548b84264a9aa42c49d290a10eaa44c04303160282a43c49d09ea4f94a42c93927a1520e3e485eb0b1952061ac8790a8ff010c913547d83164dd2a3dc0c5007e5134a2f888f0902484c0a05479893e10eaa3bc919126551d6263939b83664e6aa39c5a30b421db43d9874aa8e30314a29440f8f7a103c40d546f881a05529f2c03f27c94c2e26381b3261551b649f87d2a8d7493c2465339a672022299dc4ed26754d5e02d82cb23da04bc9ab54698236148aa33c05b244949d621d92750a8909b612c826ca7df0b1c9f754658962235aa31c15d0ab206942db89411286227c484814100161122165c0b1059602caa30c36b0645517e279944d252e10eaa12d4250135225e44b893c85af13eca1142d585aa0b5aa2ec1b703720d3a165c4110595138e2718520a7a3177c9e8545b830e03240aa54598aba167aa2bc2070055515619a81bea8a706942ac8140a5e712b497952a3844e4a8c4a85451825e4de2a27c021043951162789444a71310c49c4544d89e65112a25c12d069d5126035834ea88f031406f5445824a037aa21c43527f5510635586f30dad4d3e0f2934ea87f1fc427e85a4a87b1acc919543b83da181aa02d4050e9550e61b58138a3df13048f754378bba) (q (ReplayFast.packedGroup 6 0x14470e566b89261b9ab34d331087904160828218accf10c424d566588c64bcab31c06108ee4642b30c475246d597ea03869eacbb09ac23d808f09a20ba417784d509261014aaa88610dcd596e23d921aa76f10c49db5659821e070a8c9c4b92325595e3fb9648acab11ec26a56538d721b9ab28c265011d593e2a785b6ac0b12dcad1c47709a14b1e1c393969cdb13b423095809c671dcc3164ddb859256526c9d2c70e1101460288dda911f011cb02486b8bfa1a3c8fd42f9809a568a028d64f012a4f5c6c980a3014a014401680491cda38cc21582f905ee21ac447815905f20bcc09180dca61b061c986564f8526376e05d8ddaac9b056443c564b8be61332b24c563031a1692a43c173290d58ee1488383058a09e2845c6b9070609f27f7c2b501453ce6b1d8fef1e72422a4cec4b90bde2672b13c6b30e193ce6b1394671e7148762f1850f095616da8c9c5ef09a54646023921ca31f13cca485187808e09940f28627043543d687a96271e72460623d9236a1eb463cb1d8fef2c4e3ce48c084a1007611ec135808f023e13542ec918708c25924045804521ea13cc93a850f232617bc0cf91910a0205dc5d55649ac4e3ce4b1d8fef00b6422e05d908aac8f1e8439887652c8b195c350564386f21e82b20c63d12b1513601f944cac7f155499dc49d267558f625b8456ac77589ca3f8f38a5ef010c03084b725ed12fe25f849aac730a84053563789da4e9ab1ac0e9005558ce2c8849aac4f589c05f8feeac63483c05a82e905d6018c20391f2ac5f153c2c4532188664c82b13c0bd2c4d58b60c58563097a02840528019003a09ce0aa8273093551c60ad9470ac571afc13e544782b6511ab14c7670f39496635f9258a94f10b42a784ab11ad1af6386870b082a1af42e4881c88d711aca535627a3fa422ab12c6b904f54ede25b9248829b05349db5241a48210f2b11c049014d588626e851ca8cb153ca32561f88d64bca98bc6ab0e2a1b5a4cac9952695239e02d929d11ce4c5ab0ec4bd01691c4625f84c50c9d1c2e38884930e150706b0781c129014e5e064814e80d710c40359396a82312aca0854ed822604d29afc2c929d91f563d687d4a6a74d4c9af561b8eea03dca30494f84521bcc4a756198ea219dcb0bc3630f215856376880ca4cf1d9c93356138e9e19f43c856118eb60c32b07c755061558361b3960b8ede4a9ab04c85f06e648bab03c78b2059581612e821aac071d8c3ce56018dea20d43d794eeabff104c40f55fda80e49c410e55fba80e087aafcc8ef134a2032afbc93f131157d63ef959aabe71ebc40755f1835244daaf7c3690ee6083419255eb8ed257aaaf6c407085157ae1b687a2abd30db43b492a6a26b05740bb9134abcf1fb437355e58346069485655e38fee1b9aaf0c4a70135577e47e8912a67310c4219955291cf1044044808b11ce4ce4097822d069d57760228134abb7148c19c87a4911306ac4b6888922b957669379263010d0c46023831104c2085aaebc56329f557563fa874aaba3158c0c695d085ab0d3c16a838304f153f60c294fcaba70c441318216aba30e1c0a955cf83120292ae5c04b2b95573602582af0145572e15780a6ab93130c03389b508ae068428485b6ab8f0dac18f55c580c2022aae1c38d04f1570602a92f2ab7f13c42a255bd892e00aaaddc2d327e556e6142809aa3fb0a4c8fe5343802e4d0aadbc0210c6e1162abec4ad2af956d6023934eab6712dc23b806108b156c60fb9158ab5f17f432755ad8176425aad5c279004a0552ad4c5550346050aad3c00b028156961b4831eab470c5c10b55a1830a4c1aacfc0c7025a0402acec2b10d7255faacdc62b0c461d2a9c8c0b10166068415b9390ab330d641875597896e11f2acac38704f94ca62b6838b2651564e2379398ab230a6c9a4558f8d6653449ac849aa3fb0b1c0518017003647f4059558d843608640f383190e95562e15a80a4ab1311a4029850f27821122ac3c55502c20502ac2c1790bbe153c2519368ab07010c14e80a2ab03128401d843aaaff07941c3827eaafb014c225557b8bde133aabcc1e504f155de21d95759272160aab9c90112c61b4aab8c11b0a3d55be31386eaa5ef11dc044845702264bda067c5690a32033c273556d8be213328a8d151013555ae49b956991fa10e2ab3c42304b60bbaab2c55d249151260349448aac706cc0ab5561848a557e95e8794aabb079410f44f989ae13e2aadc407037e0ce421455598cee4afaaabc0670986115a9d5c4c1275555561b88428aaa7044c2905551868a0cd409c5329a6520552aa7c0bf2069513ea278086a9370114a4d8086aa9b12f42695519895e5462aa5c0c512d9552616e920eaa8f043406855098fee1fd431650738b2e1db43fc4cb78b92319e20a881e96ff2dfc83490730c2241d25bfcb7f0c2a18648644b7fa12e184c84a40f5832a029a075c0f501d600aa1d7c3af07660e8c65b4b7b98ce31a45bd839516fd31a66338399073e31a2621d509188e198c6215545854e5352640cc7f18fa19bc6404c6d8a3e1172633cb7d18ce0eac636554382162492a99c0f72a651b76237846923351b56088810d0055120e36a84830db955069bc802aaa7f18b414d8632aa7b18643098ff8aa770c1c81f5539a5ba026aa9bc05100aa3af2a9ac117005554ce3ba83249faf) (ReplayFast.packedGroup 6 0x9faba5d06d20de5d2c835575f862a5122baed24d27da40eabadc7170db15d66304934ea5ff013497f56bd8e2e5af2babc17b013556261519588aeab113c598575389da42baba8d0492d0e42e2ba2c2c92e895d3e35587150d121b4c3c387c310d15d36287964e88f311e4ae2574b8076128473681812a715d269e69478ae8f5d0c3b586a6ae8b0a4417557438d4e1a942fe8634ae83186436d573f8982191c92c573da0da5044838573b8c724962b9ac25f2e695ce611b94f0ae6f123c2695735851e0bbab99c5f322ad5cc60bb934cae5f3d6c2308f4eae5b3d642308f4ca69b1f249a6572b8076167c2d184e902b25a32b94c563031a168ab53c3172d4d51662f79458ae4f178cb64562f8bbe58bab92c38728b54956355871524a9590630884a100761c5423196408d6310d40f3802a8aaf1ac42ab88d6ae4719dc5ea572184721952b8fc56302ad1bbe37785b4ae3b1dac31a571b8d8609eab8cc367069d490630a9240a75f15549d7571789625a0ab89d5050aaa5c4a9f6c03f27d95c56093816701bd5c4eb7e88f8ae231c1c34f48d98d562362b87d70b1c864ee297ed2fd09055c360d089b4ae17155427a81670b09174e3c287810ba50c4e189837aae131f440b68588adff215494f5243806a048c18381712dfe490a996c15f02460c1c9965707893e10f4b82c95f0db5031e063802aae07014ca0857018d565192b7fc01101b95bf635584ad11ad541624e9504adf713cca2353f1a7ca4a5c9f856f982e62b9ab7bc409103d5bd64048d04ade7143cb7156f1a7ca13d40b9916ba2d623fab77c1a50ab216e21dcc37d07711b6635586d8addb124c05956eb9fd24fbc7e1471389921e043c182d90d7e1c4ab74c54f24395b9e0d989b4adcb025cb7256c5825e5b12b72c559281216dab71c1252d9d5b86062815b28bd5b7e1ee821cadbb00149099586adb7033401556d9a57a1e42b6bc2fb05fe0872b6ac9cd03b62a12b69c90528215b462769484ad9f00fc2799274a7cf01049f356cd85f60bfc39a87470c5a0872130c045025a031c07e425184c209441a756cb830a0552b64c50f0b6d5b1e087834ead8b0c5468656c183ca5b02b61c90525e55b0614b82f8ad7f064c2d056bd8d564dc2b5dc16126755ae62748438828f0df40a356ad808e0984b5656b7852e0bc2b48c4c32d215ad60d980b4a7e3058401a8123018a4fc29d8c15b276125962aa96b491d723ac4b256b582c21612b59c10f019a200ab57c9332b09094e0f296ae8443094c11056b18ac61692b57c387052e09e2b56c315042d2276091947102b6031444e56ab92c61b6a2dbc1a50ab216dab54c0970ab21fa4a3855cf853a573a438c8df10e15a960b996a4ad4f03240c28d0cad4b13d49e85683812e5a0a6f6c5691bd95a8e20681bead4351cc24d569f831a054aa2dc56328b5016e02d806708f95a7616780b5080e0baaa2bc16f02ba05dc86e4215842a515a9bdc01926f55a6e90084750ca15a660cf8ded03395276031949cad2f15540b58588ad2b126437342cb80ca0b2ab49c2cf01695a463c1878500ce1172b47c17b09e65a3604d92dd08755a2e2aa854f1e153a169f29331277138b671684f509da38aa716ce2d09e63a12b44c2ab0fee1baab43d3e525ba4e52a07c6b9281d5a1615595e2ad07156446b568180a65992b3fc6b9058e09f2b3ec2fb05fa0faab3dc30105fa0552b3cc115021e3432b3ac0b1035a0b2aaaec8b1117a0b02028c29500a1530e26381b3016152be0f28d6aa8971ae4a6154198c7a55f29f7c0c9030a013418b81029c4315b49fe4d6b84fe4f0c13d42f1809a0c5caae40518176014417880bf1ad538063c5854a9be7007401482169bdb03240ab4d618ee64a9a635c72f0e7e18ca5cac78502360d3a17bc783295d0bc635c82c726a209ea028d3ef2832014405d8d6105e20bdc17984a10d721b9437386090ed659d47089677172a37cc6358ded0c660a142fe92432b66118c7004c6b808e09740f29291042e0bbc16182c525920d9ca2593a0972b0bcc3f68e210e320f245ca809918d559de35c827f2b22505a5cac3cf07922e52b3ac6b90dce09acb2e922305de59c61e1827ea833486ca6a923b08f61dac9af9418a6ff12c49bf53efa7de59c2b39c63d0e3220246ab56718d720b1c9e9827b0dca1b9c300966f8ed618cab1bc47b09a1584e0878134ab130c5c10c5241808249029d7c03f275d50b6026942ca8bf00fca2f54638956518a9cfc4a3273d4c8e04b932298d312acac443af875e31a29e4c041279151ee0ad947aa44311ec910518f893e463aad4c49d2c6d07061ac81c0ab270584ad4551b9072584aa83c4af2a35541601a95928dbb11cc36e4c43aa0e310a29ac11f0a6953860229504a7d70d9ca7053cb80824faa9e3c0332795136e15393c6885f10bc26d5363807e4d8a4c2c2f31309461e14d9186a44711ec911508b853e422ab36c4072aa9253e32d894eab3f0114acf560f86b2583a874c4af21d157ce1fe95f2a6af12dc9ab55998eaa5662ab6c4b92ad955fe14b957ea923127ca4854db8792536aa74c35929d1539e1fe94e6a72b12949ca531382ce4c4a4a8c66112a14dc624f9371087958361ea960cab231ae4ac8553390ba4ba2a1dc6c1287553661b59532a5df1dbca6c52df82264b7a968c78525dd38763b292d080a3)))) (q (q (ReplayFast.packedGroup 6 0x1941298065051206dc0228289050609ac91082ef083a108c05d8df11bde4de2129c25d2d81031e168834e80cb128401d80bf00ca1964308843d1206221406382532f2e026c05d81751da63cdc25e832084a7031c01d84a100ca184421e88f9120a09cc05f828b26be3cdc1299393058e3cac9bd920e84a70a2c06380e3817e0ee2063c03b09420194308843d1206221432c8273017e031cbcb809b02de094c25e80e306423bea129c03b09420194308843d12062214063809b02ba05bc0ac80bb04e60a8c05f8d951d9a3b3c18b930d2d4e559cb3c8138818f031cbdc806481c7196436282a3058e0794b6082f1241e09ec13c825b049e018c36082fd05aa1cb431640c784e60a8c01d84a100ca184421e890110de258c05f80c701c64d7c05d8ecd1db63b8ca4397731dba1f24ba78ee481c7031c13982a3007612840328611087a23fc44a890112de258c47c8659017e1b14215809901763b349af8ee30d565dcc38a8f210f8608fc07182531dba5c5c9fb8ecf1dca575e2f9972884a712e412953f7ae2e4dfcbc08ece84a71574a2c932f2509019613980bf04a612f4163828f03ca02d4907827900ca018c20690f504b6097c6c4537b809e4bca87ac2c72f453c86129871500761284308843d120221bc05f96410d123b5c25b936b1db21e2c77240e384324dec18180e31d9e35e60c695d681c75c5c0628edd01c613a4a2c40c7851602fc1dc82732d8208fc05d825304e602fc6b78d6d26be031c77196411dad094e05f82531af1365601d84a1087a240c05d88851db605dc04d4d8389761c3a1dcc0bb1da5094e1dc825291d310a4176425384e6097c05f803b0942094c04d887f11fa10f4a3c8609269e013405d8ecd09e63b62129c27304be02fc129817511d1094e0ac8273051e15c40ba815d02de02ec12943b9817e0ee46bc828327ee09ca1dcc0bf077235e605d8ede877309cc0f2828b050602fc250825f077202ec76997991db60be477287c91d9a17acb7848e982ee05bc77996c11e5d0ee6162827303ca4d7c14580bf0772124c25c976127be02ec7698ee31dba5e64abf8ee51d9e06f438b8809034a30821dcc0bf04e65984141825f05de128426985d90bde0ee405d8ed91dae5bcc76e43b9a6d65e6c05d8ecc84e75eec25e97b704e50c8616997ae84e75eec05f803b094258c41dc924d1206221404d815902ea05740bb816f04e63ccc7868f672e4a3bda139c4bd058e02d4907801f002e00840118063249a240445786191af24dac13984d111d21a54b5e925906423bea6bccd851b065f0479748e99b2a365cbe090f4877302fcbdd96311e4202fc6bb8d792f7612f401d84a1058e483c01080632f7a026c441887f12c623a447e94792f823c54bb38f2708325e543e583b91e495d9e9b59766af830a44b1d97bfa3e60ba2bdec17502ba05bc78a8eff1dd256561489594ac6312f414182891e4235e46bb82c72c615eeebde80bf00761284bdf809b10fe23f492697baaf7f02fc0ba815d02ee05bc05d8ed31db63b34b928eceaf7b02fc14497bb81763b42bdcc4bd2f6f4e4c32c97acaf6b108c17540c783ca58ecb60824f018d5d3e21285f105de08fcba740c78862079402696c104b60d3ca2480c6af6712ec24d57b18f865dcabd7d3f32f5b11f4268427389a617bc13957ab886a180c24d57a9a45e1e843b385a4a68317d4269427385d20bb420381bf0ac609ca190c321047e17549a0820086430ba4176933501f650a41b38320af4f108c1765719a4fa0bb2a66c4b926d54bfe17d97189beb0b24984499da10a417c85c9725209118a62b1899c84a70794314903d1bd640e48228de72c76094a314c25f03ca013417c92ff1bea42048298df70c525334064930d28b60e3c990802b081a04644ce81c2aba705740bb90512e4a41ba129c253070e158c161815500320334ae9834ea68b0b249a241e7809a0c5cac482f9004a079c9428102af4b0ef41e080faab2b53f424c9594af470a3c174439187224db2bd0c9a5101d5bb614782c7271e4d0cb76579f90ba501abcec42505cd502e47d940aaf37079402696c1042e0c5421443bb8f9610641dd579985060a2c4d384251da5474e8e98f7b08c63d5a8e9c47123a50e46169930911ee0a443de8390af2f1aac308871526e15e563e5975aaac30d8cab04f5588de11847aa572fae5e11bc23291c2af270a0c16382e8af231864b83572dae5a11bc23291c0a3a711948e951cba3963d8c2308f56a39711bc8e552dd89424e5496e9362a3073ccc2329182a39b3d9c05c90b8a38b47142368463238147168eb846123993d468e28f5108da118c7a54f51a38a3d742308f50a38b11c4237846523894eae32393ab22d21c246c9851f0e822072bc7c4b311ad5dfe258977eaf1b1f24bad578b85224db2bc4c8ff112a0392bc3c02100360222bc2c48d249e162abc1c2fb069d5e0615b8252aeff1f2435584a1012610ac2ee854f28ca52c44ad84372ee95df612f96c0ab6b0974ada577b856e45729d4d3a927c936266c48d87069d5de608f80e4aeef14f43ca57758d561c5c36957738d561c5436957718f021c2abb7c6190c2206dabb6c6bf1bb55dae144828b20cd5da624884d0aecf3c6c2768f1caecb1cd43d0974287730ee498452cda6c2501c96687a0aec7153c798568f80761284b475761851e) (q (ReplayFast.packedGroup 6 0xb5427690bb0bde266cb6990c281c705d4a929086819702eca28804d22da0e3c07183930506128401d8e131c2e564435c81e50dce503c3b587b70c12566c9908d6b087a032c2b588f90056126c482804f096e12e485190c1282242baa28d16d01c60a140db516d871e038c1c982832cba038c142838f017645b405f8ed0a2db013412f8627269d0e3e0718285072600941c790c922da17fc05c8f76871f038c142839305060094bb5804504d611ec91082e905de4fdc047805f00ba10141b896411c8e4de217cc7cd0b19038e17c9451071e0be4141965d05f2038a1c7c2f9004a02ec84342f985060e3c17c9547094200ec35c940f2d0a1b9c30487c30fe61fb421e967711fe02ec1c3924f219a42e4b9a905eaa8f0114aa342f9871e0a0c01282f92ecb02ec86442f984d611ec91182ef27ee0be420e8423084a5d944ce438f81760e3abc1d33507d95e061c386e70fe659dabb6c7f72d125a14b4a86b5287e18ca1c7c38f2ebb02fc76f438faeda5dac05d8283094200ec1c780bf0d72503cbae96850dce18247678edb0f861fb421e85551dca23fc2f59310aedb5dac05d8283094200ec1c780bf1ade35b435c940f2d0a1b9c304861f0c4a3b6c3e187e10fda10f43a58ee511fe032c2f5924f05de5a5c2c483c31d9e1534b65576b81765daa9adc5ef26b55dae0129767817e3b82aa3c26b08f6488c910847905de108caa354a383da043ca51575da9fa503c248869b8d361342ac3c1a32b0d422e162908aae9f15a4a7e574b825a4e821c7c28302b21ae4b42838eae6b17acb4b438f82ba05dc82d8e0b1c1253f4064838f2a8352f42b592d2aa4b05740bb90612e4a42ea39dc7d90e950c8639d84fe862313ec2d24065896a15640d59524804b0094a338064804b0c4401284a100760c843089797087a240c442809b02b202ec0b7815d02ee05d48449053210240f40648563250e516c25d84d3081a4dac2f7838f103a4d12190c0bb06220094190954128a24124b4790aeaa830194b9a802506425502b9ac31106420094250803b28a205d404d887f11fa5dbc21e55418d8a17fe14785fe86230194a33828300ca009418895412577097402395b503ca085c3b992bb05dd5506032802506420c4414186c50bff09740238f212b6a079410b96ad0ee618b439c84350e7e17fc6b5827b01920b14aa05451817642124cec04501165144047432180ca09ac1908047133a11ec910808f00ba5cd4b9ec37902695cd6032826b0642011c23d93f72442017cb31921b26c1590679082e905de101493e9554933b26740328321008e09ac23c847b2446135491093f7011e017c09793612c62218cb9a5631a80e1e843b2821caba70a3c16282e8ab8b0d3c06382ed192b10243874c7f84d611e263dc40d03850c86032946706412fd60ba903c86430c844ced65b00c90c861908bf5133a02ec63f4bf5804a0194250803b249a186405d8903110a026c0bb817521124204b5e847b09aa17cc79c499d80ca0114190826b004a128401d847b017611e4045906720d6135402781752e96026c2f7887b120a5cf2063c2cd018d0c860329467004a0c4605d976a804b0194a338024821b0a8c1884025821a009415180650d8a0c420ecc16f0135043601282a300ca0974b608320804b0a4405d899d0d8a04343188025094200ec5bf843d1206221404d815902de07640ae817703a6071c0eb8c95207241145858bf518f617bcb59841d0385320e0c2928698531e2c283499d81760a4406986c5021a18c4012839300ca128401d8b7f087a31f44818885013605740bb81d303ae26745858c7b010a10946258c9f185219f46504c7f894200ec81d816f013621fc83688fd2eb90436032847b0d8a09ac04784d505aa5714032847b04d64fdc047976924460094250803b05224db4b1d8c8305d20bbc63f82c308461094365843d1206221404d81592cfa0d3c086810f02a2515cbd4966126c15716032847b04d6023c9118045025e0bc4910954780be09ac9fb829126da58ec177936126f2109439a87a0a7ef1e0c3bf86a4a6f710941774f2185f60bfc10b4253884a269a012c06528ce01941418253004a1b146f7c65906230974b608310804b02ec25080650512094c308803b087a23e44828025050640ec0b78f21243641dc32c86c50c6218446f74f2188ee41ac83696e128be414400592f32eda41da6f7c71519f5009605d80249b2b01141dc8d95003e01ec02f805d29c25e0c07d4d95808a4bec6ca402584a61964362863100761284308843d11fe493c14495d3004a2ebc0c2819320a241bc2aa933b20d900961448def1be20194022803b0942094c308843d11f2241432c828308ee41ac7908d95047e0214b2090770d7e4db416482eb04fa0094bd24d95808a0ee46ca80869e430084027936d25e641da6cac12f025a01ec1a781e905864db413d823d0d82193a1dcc2c5083a0b92178c4772b89094e14180650d8a094c17883210623097402395b503ca58ec188821705f60c6431687390e8a10d42ff93a126f200acabf954686430974023847b2442559c047805d02690bc614481b704a601941448283094211ec135922305d20bbcbb4808f013202ec81d842520f237bc6f88423083a4db41619077069e1c5c087810d20da2eccb7083c102ae414216ad5332e8d09ce2cc850084a7) (ReplayFast.packedGroup 6 0x23aabf4c4ad0a1e5c0c40497e7921625142da57e581925b2abedd7db203111ae02984ad08d55e36251978cafc7495c9e69680a5c31f24bba48eb877623ac24147e98fd24ee236bd2f325c21b5abf0c36304895f7e0bf97dd8fa21632921d24d11fe225430c849f050e490aad5c563031a56aabedd70320555f662a78c68afaf1c5c4048b48afab47f475d52e791c24b9abe9c78b0d05076601b81d8914b2294a3857d1898e5592be7c17d272a4944a8a567f895a20242f0850f0b7556e614a967e9a4f00e4adc49498bc6143c69348a58b6e22944a457cda64624caa18c46728611136005844caf97143c90e93bf284d50562499414af9328b40fb8a36931b184c4c657c7807a05c418380dcaf8b044c29157c391d60eeabe0c28b051245320ffc30703fd15de2bb8438aef7143c0d285b70ab2057c4b4c9411286227c484977b0281259e4b3896911f6242421e800125e55276263949caf7b5ef4803846d20015ef6231846120255eee6d28da3069d50061639400acdf10d424b86e72cde1b92790c0471e415ee644f89410b715ede25896a8af5f23f422057a5aeba067c0a857a39fba59cc7ea57798bc65bca8a1c15f1fd1449637386eb0d6a18ca86ec16322493aae0ae91429d533aa4755834e98db1d249808c6ca1af435c0b4818121b95db615581932ed95dae6b0960b0dd55d9e155937aaecb043c0df55d58b8a147a4c6c2890d561c544c647ef8fde5ca23f1c7e32ba95d760ab815107820f2c1775751852209ea958c73725615cd62f8951e97632ecc5d886631769570e0bb8175210131160bb815d1e1104366218d0319fe19ac62240c181760302071c65b21d10306bb5802501c6421c06080cb0cb2128401d8175013621fc47e843d0c1256d45bf40e381c6032c32c810d2ed5038e05d80e2a897522c0aa538d87ba0402071c0cb01820094250803b20ea4f9c4818885013605bc071904a818302ec060519184ba011c0f2938d2b692ba6b9d90e881835dac0608ae90506032c01284a10076421c142907503ca4d7cada804704ba433c3048217087a1dcc47c9461120a4ae4027806125e64292060c0bb018137be2f38e00818300948c88ae90506032c32c904b1bde18c45bf80c1217613d4a25842521a21964858850118961e2c68c544ba09642c4280812519de2c9c04282eea4ef1e2c2f6927681830094574904b0132128485896e128be41840608d78a32302ecbb34d9580aa4f225fac25d2686086495c83032ef12f2e15b82ea849f096c127834e975f0b14ae14ae981760a0c0658659004a2ba485d8099017e3b845d79663214a42c473688ff249e4cec2aa90610bfe06145fa4baf804a026457490bb0196128483a93e7050a23fc843924f175e4cec8584baf8a9a1554a7e906095d30a0c0658659004a02fc7709191004a032c1418099017e3b8470d865920ea18c45bf8285210e064cb9289ed175e11dc6ca808515d207240ee8b5d179617bc0de51918bfe064c5fac25d03cd032e05d973523222fd406584a120925d4485c93e509ea0a0c0be88ff249e521c860951f0bb2512c2c6573581762fd406584a100764124b9a816f2326430485793ed09e6517c09285e311f2002c93a890528221424851963d80c211dcb1e573597ea5d728c8cbf5004a5d925fac0cb094200ec8c8973504d611ecb3084d12436135404784932f020a0c15597990c1210f44818885013602ec5fa579b86920cdc09a4bf582de2fd2bccc6e32a661a9abc0c2e927b659ac30f953324021a92bbdc00b28215cd68c880cb01765cd2ba9c4b909a15cd6250803b017e3b34a0786090c4e189421e88ff1206493c44281d91da235b46b784a10506026414286b91da61b9cb4287c30fda1f8476d8ee5264213d498d941d09723b72b69c12709e62c628c8c0cb2ed602ec8c855ab870e56aa8c8c025094200ec825816f2322026c43f88fd27da42c28c8c02508f65da4135808f1c363864250828305d20bbc1b8840526f248848c8801920ea0b0c142834f210e043c85896e120c20e1c0ab56678fda17d2b23c6b92f0159060d0977aaa4b533c6b55405ab2e599c23e499b8dd61b9491d82ef05d21ad4b0492010d3d032e05d80ca86231d8c3fe42d5a87e16943ef940481970b54065899b2a4a0c4485c84a1007605dc04d887f11fa5d4c21d431181960b544cd95251c2e384c250803b062242140ba809b10fe23f4aa3c43d2a731824a0743118556064c3fb96892d0a5db4b4a86b70622566aa92c04504d611ec91084792436134404784d527ee017c9b084932a66514614a86e69337266cbae52cdab2e1352584c2ab0dd61fcca10499b933602fc76c499b85aa032cb308b09017e128401d8edb13363b5a584d661094200ec8c980bf1dae3b742f1850f28c63b3ca2d930d081a070c087811b281e182421e8903110a026c0ba81d31da60aac5844d2b8a1e17844048d2aa2db12642d242d581760b521c7c4d527ee17cc90d964726c10b56bb5804501960094250803b2192386470d826b05aa11ec91192212cc6267402f90a521620cd41c790bb133739b40bb9538871f13542f9921b25990b561358045004a128401d82d5087623e44818905110a11e404d90a5216211ec91084d5009e50440bb90c30bde42ea16ac26b008a009401d809308f64884178976909aa023c02790a52162))) (q (ReplayFast.packedGroup 6 0x1a4c96b58978de21c9ac4ac72731271bb490048f186be1d5447851a79ea2469c36e8f4288a74b440158453023a148ac48c7af135b1bd4393c80d0e4225d44d646458e4225cc4ab898b0c8a1c9c3c846798cf207dc0db5623831e588ac47c04924556236387870918f708e43294803a61a516c0c3880318f55d96aa89764ad5f153c23c96aeb117504ca8a5889834a1564634588796522bfc33e8b2ab10b4f3421f5883818a059406f52f588c2541a43fc28910fd390e97a8e432d3562061d69288b0ff117cabd587d88be48d2c3dc125288d61e635c94aeac470ad4b115877853a066ac3ad2b3261161ce4ab8972aa5b54b43905871844a01cc125586f86d2582ac36c70724bd61ae17d8369069d61a620381c2a7c3104c9f058318d1a4f72961c1a522454a2620d92c32901357667292891aba339abe7c337069204e2a93d1931bb612f426985d9306e3ce493c962d245643c4891801728e206942ac88a3113e46344a095269ad70a846b55761898e4c52b87c17702de43cab85c49d2e1d33964028ce490ff128443f52e189464b82b61c4632d855c0e25297ce87730a441dc569b893a5c2a44ec0311139559e15195668a6b08e4b4d45318a6a14c29d7c49d275d51be064946e97231d845c856d787fa60c2ab7c1e52ec1348e35f8d22aa370a9cab7536386c6546a692c49d26c5138e08d8d24822f045c271539189624e420a2c0970289116ea24845aab1b5b5cac65473893251cab6ec7b909354efe23180c0a31711a4b815185834645f62f484ed093a155499d950d2dba24ca843c0c928de0c827f5c4ab277d3cd67f590871e693faeb02917d2316461423090871e6a519c060947f1fd5619e0d1947aa10f421c05f91fd1fd5421e05e9086ab7f176cadf586588ea1352bdfc5ef2986066ab7ec5f11bb511e621696fc871b06d41c68dec84cb099423c569d887a24e42c454b79146018c169969d2f7d3f9e45182db296d3cc63848d9326b1376e6ed8f311fcd420e25d84d29e6351fc8fe8f31017a420ac31c4bd11461afc16c80210046126c05a814d2611376e05d9083017e376a9ecc5f309a9200e03480cd08ae046c4014ddba8ce3cc2692c5c527b1348e1488dda8aef1844355849f0856257447d89110aee5dca66bc7f910722cb266acd2319aa335c4208d2499ab209c41a8cd49a473484668882b1a454d2614b9348999f33946af8cceb0c3501c07d585f8302349a68fc78b1a3d617614882eea5c7570497186fd8e2a18f435584ad0df9616e1eb9859878209fac2bd09d08c642bab6fd6df04356156a9e8fccb0a7006400f808ab0a3613c7fa84f11f45613e27984ed1f51357e6ae928919d335746af4ce599d24a246ae8ce499d320b441a882719d161363a291f49abf21046af4d5d908e20c46ae4ce5905a2094672584b9072612a6aec83d1ab9612e33d853923c53f5e1a087490a3d32867f880551f1521fe01d887e993b32747eb487f90fe026a64ec6110c2a3f6263ecc9d18fa19a465056a5893a5a92c24c45f004954762b181870b411c0e38182392ff94efe28785db1cda5474b27438b8ada0e2a90ed411277e4872435c45f2ad912fe2b48431097d1166030845910d6022ab5fc5ef2d7d611e35c86c10c5d55ee25c957a9ad7028c00d8d6ab08b0ad4c21c7ed29a961064da95290b8a555ab4bc4a52d2d181611a86050ca560fea3380caa78312cc28793c12a3160f633e9480b07708d401554ed86e61d949c2c8630f41350eaaa840505d12e5e1b894ec97270c2ca5f824897230d5c06c830e8643140406496c506422e44936804726f22e4c07b812d069e09440f1821d00561dc49904b938a0203241908b9124da50a4990938486431cb41904b918e921cd427f4b7b97ca2f844178bcc875f2dec1d78b9717220e5c5c94b9787520e745cb4ce199c260ec66e88351a8560ee419884b19d533864238845105a3382088c10f022202c2c1ccfe51f42059c7db4137869204dac1bc4bd26d560d60598411016160cec19901d02de443ac19c17302ee3eb2c18c7af06fd171e2e385bf093560be3b387a0b05b102420187c0b0570a3c7905829b02e3632c13c06709861162c12c2a704be189c10c54d18d665342c11c2ff05fa4cfa03fc07f00f200aaa8bc2ff05fa545ac10c6e10c69607e35c82ff05fa0a8413f571f85fa0c04b8f581d854a3c820ffc03d03fd21b6021886c9beb0bfc17e8df4b027064cc09548b867a0d0417e8301029e522cb3d581b854e3c82c0cc42507c9605e17f82fd052a545a790c25d1e41605609181291c55604e3fb967cac4f0b4c264962690db0bfc180843110d960460c59808b01f10c417f8301008a21b2478c39511e22452c06c18d3011602e1998341027160262b1967ab00f0aac12f86272ade0f8410c580585461fdcab7576385ce0cdc1a18428ad975d8c797438b81920e2cb6557dd82f25f72c01c46f00496006253828b2f295ffe9ec85a4affb180c32857fb82e63fd2ad5c2912b555fce304804d2fe55b0ebcb925500025b0c4ad57f9a4d256bc31b821aafef0b1caca57f589221692bf9c25f269d09de01482770935266e12f862713355fc60c4958aafdf4f34b0f57afaf1210ea43fd7af10fd094e1518252afdb1fac375561f80a6587abf5c2c705220e1c13c57b9834a51c42ac97b891d705c418382870f96) (q (ReplayFast.packedGroup 6 0x30ae61d866316e630ac5f88c3898772dd461d8bf11859314e6298c5b0cc6289410a4c5b944608aa629c67d0cd62b4411546bb92961aec62a8c5304a93156202878304724bfa629c14f0d76252c32c836b05f61dcc19180e918a6313462a8c5980f604e262acc5518b2199c513821498b32b6410a4c5595a60852629c783018e497a626c10d188635543368c5e8d77053c0a686bb2af130f68ff81ba986f101c9cb93528d77252c117814f0cb20dac17d820504262b2c62082550f06233c6fb963500f61144329865500da1aec26495c49297053c0a6894a986b03bc0984bf181320e8c6d6422f829e0534117894b85c20b8c10182788ceb252c33a8d010cde33fa15ec25d287108be15e8609029e08bc10282df04aa1e0c5d888cf2c6a37dc03d845125fe01b4203961c976318247298c4c919f0dac09a422f829e233c00d804d045d233ebac814e874b009479a42bd8c123102114c229057a3e740b68fa8857b0594467422982f6435a0a7c36b254e1cc439695c701de03a4079960d2bd2358432c814d05f6332c97f927d080e1024202814f18fa0a0c5d882292c561942114c283013e0e941148cc317a6351c6a48d4b0746209479c422997e219ac61b8b71186a314c62a87ad074608a437c82bc97e333146a98c5117ae32d46a887ad07461be411382bc874b0e9479c8c590cc219745bb8c3d17e2026409f8fb698b3316433b8c5b104a317262ccbdd18b202640fa8fca97630dac95387312b8e03bcaf48d610cb209bc87a8085176232066408cf91a8a19ec6a34cf98cd219946a64c8199fa33e43318cfa9763252c33a8bb1038e301a33ac6710cea355263ec40906d64a9c39895e91ac2196498882e304de021464090f518fa252c33a8ca6a1eb47ec87a8652a62310241b592a70e6257a46b0865904aa194c32890f589824d12665c36b2b8e03a407995e91ac2053487a98c11bee095261fcbdd0cc22dda1d2cc3f074a0edc5b48677174130fe61f83a316f219dc5f34c3f9996198461f51ffa896053a6fbc2351bed43d6014849721ea0b8414050f584aa08e424b80290501394e33b866f144931365138ad90ce62b2a12acc4d23fe3534c4d8d46829b100c0a695c706d64a9c39692ff03d209541b582fb08625124b1a425588060dac0a692a70e5a4bfc39781e90586539439895c705f6394caaa813904aa4de4b1a823d092e25dc327847b133915fe2c0857f153d394e97f81e901de0dac17d813926f2519cb1a81c3092a4a1a6fbc23b2c692f1614980a68b5f05e414387d1262116b67a180b9212905361b5840303ca0a3c0a692b105865c6a0a6c36b08060794147822f063a16bc2d68bc5041a053487a81c2829b100caaa8df70be205326fbc36b08060794147822f063a16bc2d682fb264258d49bc9334829b100c2d785ad03ca0534a00951f03850536b0d84030b5e16b40a68df70f021dfc0f2828f045e0c7470dd555100221926fbd38129724c0c9c782c703852f1614781052b6a17522d7c36b25d603bc3b995b5026116b62d781e5051e0b0c117971b0b5a53922d7c36b0806555497f92b10e5a539419192eb261a4a1c14784990ad24a6c14c82c716ca2f1443096950b5e37dc6e28dad1b3e37640d487d116c537de6fb80bb1c1537de05d8e1b1bee0a2c3e88b86978b0a645b287810f0a16ac2d74b6596ca37140bc8dac96cb05dc0ba8e528b5f373405d8e0e8b5b0d2c18e82fb250e12543df856b0b5a58d43a58213047650ea2d6c495093258d411b929a8b5716ac2d68bc50b662f422d6c5af0b5a2f222d5cb5b16b216ac5b258df8f6e5392c6ec4a3094e3fd2227c44f0a41636e0858363124908be1b5832302621dcc447422b842a358209bc36b05f60d3c8f68137045e08acb1ac0f32c69630611798c0a54b237c95248bf91ba5b5a15ec3f9057a0dfc46f88beb1b31184ad4941328215c5601884f12e29635e9389629293563562519482a5e31c643c58d5a8e0b12642eb92f10e0a104c2f8881ab1a71f2498d58d18a9e177ca4f81c718d1633e8c98ddab19b178c2a258cb894210f2c64c6b9053656440f286e50dce18ac31195250f6e4c843a5856b093525a62f18968b18f032c7f456278d660b6c169962722c602d438780ed0dc563163ce925d0ec61b8ac61c01b275958ae164962ab0df0824c3758c1845600aac5fc7510cde1e423dcc7b9103121fe30c887e800f0c1c00355f1936a02c40318522abcb5794af89058822b4acc20a81bd03864d6408a8154b17b0dccbd4546d8b360f6c3ff54238eaa520439dd46d1311080635c827c83f707eca1187e50c4a1baa0fdc6e50dce189430f873a800f080400381fab1770cd4aa8941eb173186430991aeb16f541c9e6924cb16b1904321897cb16712acbbd5145a28a06a483058b1ae6a3ce2c57c0bd1e5d25a62ac81a508ce12ac4b496c8b15b10c423e58ab8b8a51a2c54c7450e7e15bac53c49d2ad713b4ab5858ca59b4b3426958a59e8a02f484b5311893e4934bc888ff09164c42bc8c0412f21308e397873f0c692fee60f8bfb0dea308ac51c8630be962863a2873109fd627e08785c9037d62763a980710a7a4afac4dc66718a14cde25e9337241d5abe218989a989f128cb574c4d989a6274627865d18ad627633b866b1a8954b6a968790989b19f4331866f1899626e25b849ab133) (ReplayFast.packedGroup 6 0x1e61b5860700f103d6a33986880f32f4c08283d307aa01e42f791f509c25ffa03cc10507a250e407a83d507a603dcbfa80790efe1e0ca338c4309a2021412a407997a603dc08283d307aa01e4204885b0bde4d642d24079820a0dac228807881eb010c07a4451863604d20f5c16f21f501e608283d507a603dca1c916d07a20ef41b582fb08a201e419280f303d6101413e41eb886a0bec97f937903d600aa03cc73f086a1d1402380792b1911469b3845097a704141e983d501ee169a03cc04700f250aa5e1d141178605dc7e140f786d603dc09a4bc7862e04d25e1c16122812e366e280bf1b090b2e1a582ca971313b427a90da8fab04141e883d50dd50e061fd8380874f0e9c3ea4b7393da00aa5b1cb63187e2f5a5b1cb6316e219745b94b638cd619dc5e948e78dea53ba461c24b0e5b01bc09c46758d2e57aa29cc7530eb22f9a293c67d2c2d0c7629c878e857b2f9c5b18b79178e636c5e042118ac6167a103c6751901078e20381be829f2e24812414d880a08dc97f410586d6078c953872d119e03a407982bd029a0bec082927d027201ec16181e92b7a0a02082c1e32c1a57a41088bd5020a0af422f814f040e0c7415f95552aa211ec191d1bd307e40c218ec4092aa90afe5e18839104a2f9211ed09b01963e6a103d66d06d6078c953872d2c1a57a46b088cf042204140a689f317422d845f08bd717ce080c1fd8b8d015a081c11e82231bee0b043798bdc847b041410888cf03c657a41b58d6117ae58345f382072cda2d84056814d17420fec1178be90dea0afa103c9f31182230c4ab89af129e4bb45ee8be91bee08ba101c0e901e60b7c202813683c70dacb0d81050422233c18e81e3040e0af409c807b0405081e4f3933913d214ac29389f3270a27aa101c1e52c69078e0f181ef119e03a40798211020a0af40a7961b06d6080c103820d0646276c4f3823d0ea63154ab0822713dd080e46780f3057a0dac62c934f04be021410198ad2c690c8e62c802a847b277c4ed8bbb13cd078e467831d01e60af41b582fb11ce1dfcaf586970d3a1e84348927d0272078c191807b05be08f2473c8cf0422041447382bc97b31a7c23e48e793e603a4079836b0272021403d8215269d084610880ef032e49ecae3462186d630d2108c14d06d6233c07480ef272e30f44a54205a8ce3e54c1f9094820b233c082814d28b60842082c20502b21884082814f187504de1b592ff026e5ce417446218532027c07995c68647078c10d410591ce0af41b581050ee6358410386970c4e0c8c31083470e6e1e045ec8e1b06d6239c0828d61040e1dcc191862117b203a40ac82bd2c362fc462c821497e312542d04bd9868e056415e961b06d63164aaa82992c6a21845b284950b4918861b588e7020a1dcc1918d610c42081c10281592c360bec5ec936705d2101497f82372c6a4c842d287db1a852f661b588e7020a1dcc1918d6101d208140ac814d06d60bec174840518564bfa473c36b04d604e2082c20506d60bec17b88e70d3e1da4af48105280e078c93e48e7840a316a114c22911ce435c0be90dc91cf08a4c1c460781d204d2102c1592c3608143038bd526a6239c2d24bd585324a04ae348e7892a08143038159057a053c1b5813918b204d443c9635244630ea303c1592c365ac4108c36b026a05640a6836b05f603a49408c3716ca239c97f420582b205341b5876f2c164b2415380e9040a516c0aa856d100108160ac836b2c160a64102821117aa0a9c10992c90ede0b8c0a7961b05f630ec9a982f70b4252e424a87b526ce1fec3038df724f92f569648159057a053c0a6836b02723164430966d272e488461d4bbb844a5f841b187532abd2e267b780b92181239e9cb815517e2252a358cc9d1ff110865c58138857b0af43b986b12b8e03cc07780e90ed21cb417d84210d4e47cc13598ba88431ac4ae38e450d62053c15e95c701e61cb417d84211ff202fc05d8f4311ce4252210c6b1029e0af43b9961b2b8e03bc07487690ede1cb40a6836b05f604e4a33894b272e30ec5c5840508422e225c5d1ed133910861f7840908422e2c5eb8bd51776612c5ec46b18d620af261cc28f2af12e26a338b8916aa60fc61c4c5b98aa0ba262bc7a12c12218c2d34c3b9876450c7e14c3b82ba05d489342bd98760af2629c6270d4d0af6aaa836b254e0af4ae94c4d989a45e479a4c4d8f9a1f2c8d84bc397c62f9c4168bea857b0dac15e92a6971710dc5df8b8b177a2f0c5cd882d312130ee1b592a71876097409c4c3b86d64bac953814f18764fdc09c94670532310e70b80bb1ba930f6a33813898770dac17d842106462674a1c4c39815a3e52615c2991855053e32c95eb029d30ae9a9815523fe2fc624882ca821b31340868c430cd21a0462b4bdb97b62fc45b9866316e92fc633e952297b72ddc5f0866717b92e7637396952981252e2038c3c8d772e643348b9c88a3139c3e0874a845f1e0420492fe829f08bc4a586bb029e2f6c174821306d6095410282111882114411d8c2b2c6a2fc41914c2b944219f45644bf1829e1ac618e88ce88a31e0c0a7865906d64bfc2038451026a03a435896350862194a228c07b08a201b492d865497b71aec4a5814f029a0dac16f840518aa09543b9832325d603a414c8c53046e4bfc615867d0cd633246528bf117b5))))) (q (q (q (ReplayFast.packedGroup 6 0xf5411792ff0f0a1e0c2e9814d0b56043474e40f780f21dcc08283d107aa083413591250c61034608283d307aa0dac07b831b01a230ec10185a5242d080e101807901a257bc07480f3041a1dcc0828495318218d439c841d25fd080e08283d507a20dac068966b1876134207ad7bd1ff103461b5813500f21dcc08283d107aa0dac18b80d1027203d40f4c47b0c6103d6373847b308d0346082831701a203dc04f80790ee60f441e983bd07aa03d40a6c7830e724fdc0868c35029a18ba07ac10501d20bec1b583d507a201e43b980f7062e10740f480f325fe2e745f88df701e907a63c2813083771b9c31a40f581a203dc04f8079020a0f441e983bd07aa0dac352810d026a1dcc18b80f5029a4c94317414dad2a5f945e18137a2da578a07ad6230c61034607a831b013e01e408283d3077a0f541b582fb0376101462a8bdb026e2f9c4f98b7717c207a44138be90f0208bc20f92ab029a031c1199327103658d43a092ad01a208520f4c10507aa0f4c04f8be706d62f844f983bd1742315407b83930fa6267c4d0898b12ea2df43c0822f029a08ccb1a8134826f027c08283d306d606ec62a8bdb01ea03dc1de83d5072604dc0f48b7913b62da45b68b7510721f4c4cf898b0f1e14ac09a8b6f0f0a080a0f4c10507aa0f4c04f80f7026e0dac18d81bb18aa2f6c07a83bd072607a45d18be3057a0afc5f5961706fe261a15ed4f3083e4aac2d482bc83d304141ea83d3013e03dc1b5840507a20ef41c982fb03d20b0c11741e9826e0afcb0b831d131224fc3e98be507fa4a920ddc10507a20ba209bc5390e9e2f02098c421026903d604f810507a20f4c07a8b8516ce0d8c1ea836b17061aec33e898f05d222dc62a88c3170103d608283d107aa04c46558131013e04141e88ca9026204141e883bd18e603d4098810507a230b43d682f50eee1d642c0810507a20e4c1b1813707f60e0447088e313460e9c41281bb045e53cc11188d30216323a0ddc10507a232b209bc7590b0204141e88393037607a409b8cac83d3238c4d183a7104a32b20ddc31b020a0f441b5841f17ed04de3d6882529c626644d28c3717ed03d618d80f7013e04141e883bd0726309c6448c6f06c61eb409b8c8d104a03d42b88b8f11be26a4af985a90be904de07b8105077a0f4463782f5013e32243bb831b07260dac11794f3083e088c6428bf307f60e04085887081eb03dc08283bd07a231bc3d6809f19121d3c1e9839306d60e9c4cc88dd070204d409c8bf301d203d40dd95a1129504c618d80f7013e04141e883bd07260dac3968b9b0262309c6448c6f26c61d3c41c95f7074d04c61b5810507260ef41e8809f01ee0c6c3968b9b00f21d6409b822f29e6088c20f8131107207a49b183630cfa263c4c488b7123e24fc12283a703de31c4956852b01a613e20f4cc2503d22fb2098c137045e088c3ac809f00f204141e883bd07260dac6178c7519220bd43d6877d09ae2fe41c088e111c622d447689a30bee0e9c3eb871b0d8a2e1c956813103de01bc1234b878ee60c5c31a441f8812172407a881d03c60e2c09841378eb2027c08283d1077a0e4c20f8c751962209c1fe952f0dea1bc409b441f9072107c4cf8999131623744d29363186630943d48c3707022fb2396c0f7013e04141e883bd07aa30c46578c8b18ee0d8c33e87530e5a32cc4168b87130e1e42396c10507aa03dc1e88c8b013e32bc3a9867d06d608bca798223192614ac39692be973716046138c8918de4d8c41c87ad130e23744d2838117e630dc64685c925560ba25ccd36306c619f49624b8f82c2539a5c3c8dd134a2fea1bfc7af07fa23744d2837f101a2e3c3788c5517bd1f4e3d686cf0fa614e43a78bbe96fb4d8c3678bdd17d21bc438e46bb970a4d8c5c3431d96fa2e7c5d18ba517362e8436787a90a721f4c4cf898b26c62da49048c3b17321aec18e437f87f20dfa461c22711852fee08283d507260ff43d7838129ce57cc406813d0b52078c5fd8c1f18aa1bc460d4c3b810a04e261bd4e72be604f42d481e2883f1d6420f4675a6722e7204fc0790cea027a61ad6230c6930ae204881c97e310140a694f0973b10d45ce863497ab00fc69284f52f11020604097fb1f452f4ea2b861d1f7e056c7d449ed8f7648fa3eacfb91fea059c7d147299d7602f47c5461d82e605847ce441f874e538c3d48c78810305dc0b790f880f301e420f8081020a109490b441f8102135212cc98f1312251c48f861d0e5213da0f4c7ad0702544c1d3409f8ed21dfc082836b05f657ac3d0841f026a04e497f82591339020608283d1077a0dac04f877f0ed21e8420f813501024bfc07481e88d6307d40db46a3817602fc76d413798ca3154653408186d603cc0408130813f0dac09c813700f204141e883d3077a0dac0428081013e04d423d80e9083a519c17491ff18aa09545e18c4313ba080a09bc45f00f21f5408283d107a60ef41b58139026a021404093d708f603a418b841d28ce0ba435191ff18aa09545e18c4313da04da351d46705d2315412a81b70d62032c14491b8846f36a405d8df083d31a8c0f4823704f1233ebf2838b27f91a8e0f48451ab7a09fa18dc425020901e61b580f72872233c08283d30636315c03c83d107aa45b41de826b08f611443514607817642620ddc40728ce06ea228cc5504f9) (ReplayFast.packedGroup 6 0x4c02036c07d2cc201b4082846f08ca39da036c2070e8e1cd4362927b0c6a391403e83330e920d040368d711aee186409c8d810a0613cc0928b2680db081cb30833f068201f4117806d0e8e1cd4362927b0c6a391419987490272140c04e8e2d042a0aa4c0a8b2716521b345834215b02a085204ec3410e925984290927b1c8a1b143a18735067a0ccc8b8919305fe02742f987a1103a1fec214981524c2339405e8e22813b0d043a496610a421cd419984d52e6e134c59892fb09224e0434e87a10b3e027442f82ee85ff38ac72092431c9d08be8fe8206842b1b143a187351c5a20045938b290d962cb2103c07d063a081c0128d65042a11d417f955730823f5a10ac207004a01f41178207004a36cc03e8d650e861cd419e83330e920d0410a983723261e846f0881d027236e42908dc90252143c59b8b35060320b45994215897a081c012807d1aca085436287430e6a0ccc3a483411b82134c09c8db909fe04a427698d1160e2ca46e486cf0be21fe4596420780fa0c041038d6508ca36ca180c07d0602117c1f2984100fa10821f2c45f00fa3f5caab8420863b01f418e83e5017e361a1f2c02508be01f42388463084201f46bf841f304e0b4c980431d8e6a1b143a3862d042a01f46b28dd10c220c7405e8d9b097a0f948c983fb2f590f966d586c50e861cd417e82fb1b8220043e88ca3197a0e74663431d9ba21cd436287470c5a085419982fd05f60c741f284250f3e3784283878b1b710c7603e8d6524ae24044b18611093e1f0cbb9831c860335942378db8842b1d1c39a86c5042a0a3c31a4215851e085217fc0bd1b35085603e821527261084117cd9b017a359210ac07d042a35946d38db30c32014c232924d11f2241411791931b9250446dc422f80fa359439a83330e920d046e081391b7213fc09484ed164d085603e8025040f02fc082cd7f08c23602041c25f043101f6082807d0dda519c3a387353056020c31993012b66605ca3f8207045e03dc38a82151a8a18f4701422f9bae4efc73e42158e2a351431e80bb1b65081ea33822f1c25020ec15981701050416c158105302e39a2082c07d0dda1d1c39a86c50c6a020c07b8e6526021c54ad98d450c7a395a041c7470e6a18d403e86ed06660d0423d826b0106577404740838e8e0cfc23d826b05e2591203ec07d1bea39ba03ec1050972134408291930e921cd427f82070e8e0cfc199834108ee11ec32986010c6601f427c93f51c8a3a2c71882151d4a38b409a81250c2a2c9a03ec735066611ec3d18747067e11dc329845f2326519c3a182ff06020304065973504aa020c03e95bd0dca226c37144f9a32612e46ee8dc11ba236e46d38dd709da1854a8f86b31546171c3844207820a464c3a4873509fe127c36294670e860cfc19e83330e7a0d0417e82fb060217dc10396631e420974023860105060a8c23d88012ed2135404785f1026a55543d0810305da4d8435281592d320adc38381a10c5e19fc01d809b10f6221c27c915d0b5519fe6dc84611b6518be0608ccf1bc1081e08287470e6a1b1431a862f01ee17dc8c994670e9213fc33f820708be030418e42078e6a0ccc3d18747067e081c329980f1c5a345c68c867b19dd19fe6e88e95036e3a240bb867589da21fa317c735066611ec13584d50d4e17c43d045f7820a464c25c86c50e8e1d0c39a833f067a0ccc3a482fb303a21b49eb8e452e6a58dc31a82a90a0a1e843fc842901ee194c7168d191a2a345c68d8cb910721d3c29cc6632a5914969e692f4820b519c08285391c1a39ec43685248a7304141a09467067a070c3a387350e9214e42fb8e571b66380c73f981d27ea391490d81a90c6a39f4714850308f639dc07b84f318151806c0d825d008e5b3229cd4671bea14e22fbc061096e11dc7eb8456820b04146fa8ea08a4b02ec6e441058bee18040d487490682110c2929467067a070c3a387350c5e39bc6d78e5b303a4fd490d850f0c6a38ec734847b020a3032317c5f70c0206a43a4834108861494a33833d038637d43a38735067e0cf419983411bba3a3cc0e93f50a1e18d47248ea90c323032300d4671bf6366c70f8e4509764fd490d8de709a6386422f85d9093e5bcc70245f78682110ca3387470e6a0cfc19985f708be02ec6fd8e1f097611ec06086533036134c35987090e1a01ec95588530dc517de05d85aba8ce486c70f45398176387a27cc0bb1c05081e3a38735021a081c12e862e898711a4bf4445185fa0c042b49562884302ec05f8d6c883f4fcc6bf43fb8682019c26188a318d90e9e2878b3486ff2024bdc431d9bea377218dc69509a10afe3a3833f05fe0d04180865300da56f438642bd99ca357c67642338976568a117c0bb1ba1085693d8e468407177cb2741059a0e04120a6c2271725041630c8e6481ef5dbc6838e6481e71c3440d40e980f250e2068c0d116ee2ed433f8be081a303445b5867b16e90346340867d1765027e87e816f1ff501ee23d863280f30dac0828bc706d601e495680e901e6536407b809f0ee604141e883d505f6107403d80d10d4a4fdc97f867526f260ea068c47b00f704141de83d306d601e495680e907aa0f443b9809f01a203dca6c80f328ce252c0a6807b0406180431798470dcd080e1e883bd08a1053620e92ad05f605341a58b8a829b1dcc1e883d3077a)) (q (ReplayFast.packedGroup 6 0x565c6464c9381723cea648d093213659cc84c4c8f81964252646c6df003a58cc2694c8b906621146584855995232b44178c968bef02f47cd42e78dc2545c3d88781041e007436f86e12b36247c64597b310aa4d642fb841305cd215642a82ee99174f8494848e38686194c6c947b58f0a1ed447146a584d61a92644d02302c23f225dac101176a57a240ac343102a1942428c7b10ec621443fd49ad87fe26b2642c59d277932061ac98be86af03641ab4c7dae1e30d47f24c79adb2093263bc05d2db531d685794671eb931ce85894671ebd244eab4891298e31a34ad74c6f89be13fa636c7532eed09261b08249297e2e42632c6cd1e69107e185841f23f13176420841a98b750242dc4c598236575262bc149081a0fea62ac3df30dd310e379894f30e61c8261fc55d0b450d5e1ab96108f5b23743d64c3ba5aa05bc61d4c3d8ebe07dc5c94c3b82b63ee261bc70904721c3a61ac17302f23e82619d3450c6d30c6a4a933c985f18143298435005530b67e18fe92d4e3eb217cc5eb05f1309e8d898b922a9309604b849f08565c4a60fc053024e01da60dc7d90dc53036141827a98170b24ba8416d8aaa05b414392fd0b11265635f93092ea2481c4ca4bfba9ca0baa5fcc46f01952fde0b78159188a05d47738f011e062fdc783846d08c23c34b308f0497ef35d46b980251e1e0aac5f9d68505ae04da5f8cd3b1a7a20f466d4bed85560bba5f5c46127d92f9e24884d297c71ae4b424bdfa6ce5a825eec78b0bc215225edc339066a070a5e3c0db061904de3fb8136976b4e3407e4bb3888618f4ad78d5488b311dc90d84b708ee11625d2c403080a4c225d1c36706de08725d0c2a1003a028a5c2cb850dcd2e7e3b684fe973b09c43e047e58fb21f94990468b8d161c225cdc63d150d2e3e4138a88970f125ca284b858fc21fcc9904b8389161b4a5c0c54f0f9250da5bec49d0dce1b943e186092d3917362e6957096f30894bf04b6f8ea25562077c0ef2b8d2db6c63917a96d7153c25894b096d31accc624b6789ea10ac2c28933126e235c47e86a927aa349259ac935122253142c446818a9e1a02597c1250a95276e0629714935326a4a3f8f14935347f405e9066934326a47f180bf134126a64ed98cf13b626a479a917724f6453c30c8e4521e200fc24f842b26ea062c89192c30ab24ec445088fd087a117c90d918d0d565eda4edd3751c8a43c44d48f3522ee49ec8a786192312349447f924f09ea127c0ac89db1bb65cd4a418f3893b7056472290f113523cd48bb927b229e186469288ff249e13d424f93d09353276c4d48fe32456005c15680a527ea3cb4722951f2f7e2cba4edcddb13523f8c9fa8f2d13b62cbe05e907e93b726a47f18e4521e245dc91a845f2a4e521c8c446bbacc21aea4d4c0bb0e9241fa4d0cf2d28ce02ec83f499f830e158c986946f0385266ea9286e69333216440d47ad8f5a0e024cbc3d7085124fe98993311a491b0e36183892691247e25c856509351c1e31287070dcd238e270959a91c311b49f642d7893250fc16b48dfb06a06fa461d18b28264e9a44ec49f0fa25414276916a84cb011c132489b899252da44cc6b32d091b5e355871508ce1b5a438d231275921b638786030ca51f5e23180248fa713cc093803327da5ebc47f890303e6225404880df001601da3a4d401058e4d423a3c4bb2a9a48d416993f32c4d1cf625d822e8e5b00ec0b585552a191c1e3f0874a86eb0dd44cb46bb854e266a340c0952f1d19fe17983f5243e141a336c40310c20f0c214462f86e61e7a300c37310c660ba2fbc40926b1054e21495ed0806054a208c411276916ae20896c68a0f1d6c1d6830a89f31d9cb2144c3808a0222228c76906da0c9208ec11d2a69108636a80e8883f251c465412b8212135c06c8517113204aa1fdc3cf29410f96a0a936a863b1ee496586e685ff0654ac5422f88be134210ac6590dda208c38c8809259634146ab86690cda356c9728c6283a31784261406d842a01b40e898171bad07460e8806d1c8a605c71841d180fa01b4c1487350e92034c281834100fa0ccc09c821500da0bfc279846f024e074418e8b290e6a0ccc8c9951f2e6a37042ec87a1045e378218ec73506665cd48c987a116560c7415680a507ca3a6405e8e2308a24fc471c43e596521d0c39a8839108e2cb458b83db0ff90c7659487430e6a335c75641d1868201f4199813900da085439a874901a6140c17f831d03a202f48fe8e18863b049c23784f30e860cf41998dc90bc62274a438b251b463704b8f9809301a17cc2cd95ed1bc2207466a41d180da0d0403e833302721cd43a480d30a060bfc27981271fae2c8c17d8b0f05fa2c5423796d3007e0ab491580a5160e005c1ce8159067e0cf41998341017a07440df981103123944a428dda83a31d0c57981d1039e2c9458b84cb250602c459785b31c190bfec0b8e8a845f127459588392de10856036807d302e02fc6c6420788ca032a082c59709fd03de1ce8b0e813b117c065406d840e391403e809d1ae20ccc19f8341067a01b46c4927b04de03dc3a387350d8a18d43a487a3027236042818c4104aa13cc22798871a1214cc68c409d80fa0cfc103927b066601b413780f70e8e1cd436286351c8a1d241a081390a0602747178e8909e6049c593409d8e6a0ccc3d182551bea) (q (ReplayFast.packedGroup 6 0x189c05b8fc3029f56740a340b78c4e37546e8862b0096051c361959b0aca4c847d68ff9029e06840d18f95098e4ffc94e891f1d8a02dc803846527e240742f7945909ba529205bc4c70a321c1405b414f8c4e37546e886090c46012c0a386c32b363eb47fc93af203a5424a2c84dd2026053ca3d42d58d66360a0a3c62705ae3e540a386df1fd2012c7d681710c4618ac173901d0fd640c420c8385097240942f282d4870b37546e8935c85cf1f0c313804b1f5a05c46ea8ff91ba2182424e84f51a4a323447f854d0a9e493c81282f9097240c43f293fe85af189c6ea8dd1097a63220a3c6271fd2012c7d681711ff218240a3901d093a13d469288ff249e5a9417c82e72049051e3138fe900963eb40b88ff9007e18240a385d90be617bc8099031204a13cc092841905aa3e54c3e843f11fe22ac49681df0a8a068428789b5200d0b56313804b1f5a404c0928ff909e600fc30481a9017a077c76288a9008e23ec21f84592f79051e31386230c56012c0a384b91baa37449b3859f0a0610ccab241478c4e3754311862b1ba24d9c2cf902509d2189c0258fad1ff218ac8099295024a178c0a3814faf7a11bcb1e8ec4828f189c8098ff900963eb401f8609087e23fc49685450a1e401cb1e92cc81a3178cc59404b81a2189c6e88dd50096051c16a8fc3029e03d4803862b20261b7c3f587f70fbe40c47f493212b3617b4c59891f20490b56311862b26ce54740c384fb2bea168a0a3c627029e3754311862b1ba2012c9b381471f864c340c398ab05aa165c16b8321854e1b9a0a3c627029e401c02585ef204a12ac2ec80f52026188cb648559034a5dec4a0921d1fd2227c0058193062e0ac4a84814707d5053e3138dd50c4618ac6e8804b26ce4eda025c627202601347fc804b2f7a11bc22c8ec48097189c7fc9013203a13b424e8dd51ba2188c3158609087223fc92785e9009604f40a78f95081611fc0bc8fe92dd6233c1c283210ba702f4762447f8192407480985e91ff213b424e804d1baa37442c2854d28de02f476283212d8a4de44f3810327de08aa205c5e909da127421c88ff249e05640c295a92ad63fa481287cd05cf12e498a9030829f40748098ff909da127421c88ff249e37546e884bd029e0614c64414f819204f480e90130bd23fe4276849d01a64c1c81295a90a9e05e42c18fe9185a5bac3e1831705620fac27f83ed070a137c190933502a1012e025901c81a3188c31586272a7e594a025cfc3178652ca00cc04b0dc21b7ca8b80190fda005c25b96af0f6a11743c198c88097189c068804708f90066068845f00320134025802d0c4e1f0c0a782e71ba240746ea8fad1ff240c427a8cad08164092173c0bf029e034422f8019009a011c00e802d0c4e1b7c37087c30c123d9c7a18ef71ef61294c65817d09ea23fc656924f1ede12e4a0e414f81a2117c00c804d008e00b43e18609029e11fc2e9951f05ce632c47c88ff120a493c2699083097a12dc5f38c93193205f405c8c9a99333264b0f80b92179326605c909e9927128405c8c932636427cb4090bc99274284b4090c497cf12846518be702fa4c6c76e8f4f1ee6324602a966497cf3dac76d95c11e990b9e0a7847f0ba6547c17380470c4e134c25e84bb096e56bc5f38c9301723242649cc9321192f9e7a08f472ce63cea2e9c14f00320134025801d0dbe1b84304951717ce12e4205849b0ba637146d08db10ad206849d78da497cf189c23f82e700962f9c7fb8c99097612dcad78ffd2ce63fc264cc14f09a52f9e0a78be708fe034422f801905ce012c00e802d0c4e1b7c3e1860909365eccb5784bd2b5e32bc6548c98995f406c81096732005326624e843d11f223fc482924f26363262654c47f01a2117c026804b005a1f0c24e81731f56153c2ee8ca91f4d32b624e854f0bba55da23fc0d108be0064026804b005a1f0c23f8de11ffe378c7d9902309ea1274205902b0a9e55dc2ed90188817007436f840a88ff053ca8f8093029e034422f8019009a011c01686e10f861824656842b0942632c47c88ff120a493c6578f6d1dfa3dd40be84f50a9e11fca634caf88be02e42699083097a12dc8699419215132b67a480b909a612f484d414f8032053c2fa4cab82de4b6487c4ca989da55da63ec49d2aed1c4624e96f0829f0344023801d002e189c36f86e12a2e1c44265849b08fa16f422e40d1841e053c26a8019009a012c65487ed10ba067c0688c7d02ea05e40b88fa89953083c0a786230c4e1b7c90d97692d5e193cc62810c994f12ec254cc37256a1c220a7d753029d102e48f84b90f66566a0a7c4d50bb2006402680470096189c37087c30c12053c80e8fad1ff240942a7849d09ea55d4692414f89a212a425e814f081616b48e6854f094a024c0be8b66994b13d42a78c8c99473bbc76695c11df5326e820961f2099326680290292b823e4a646c49d2a1e349242fc85f0c5d1c463c1801d0c46189c36f871109361ecc2b2959a9917159cacd48558ca656bc25d8c3689cf21546458c9b105a326200cc019191a1352205cef70172412200cc5970b36007436f96330b22328c64687f700360064370957b096e54940a8840b3156139a205c59b0b221f7c36f86e1301205540a8959b2536102c1a681c29947323400e86df2a5212f4b194c978a1e404a646c627008e) (ReplayFast.packedGroup 6 0x40dcbf7843c864701b405f823d00f2051c2478d971efe59bc38298c8847b01e4218823d064611648e9802488b301e47a480bf04790c8e191823d00f210c48e58024847b051c3618029003a3ffc11e86090c221864818938b1fb908f63618fff17ce01e47658465006a127c011843d08b21b0c7ff80790d8a10c411e84dc88b302f44518f9a847b23e448286c31ffe2f9c03c8ecb08ca378c6f081470046123c05e84d31f364064bed889b298617bc81b8fc9184a408a03cc6c308622f0c0a3801d004608f422c92210dbe01e423191e28dbf519c36f8459847a1b0c80c423d847a21cc230832308b121ce0a394670dbe01e6011801d2442519c24b802908660304b3786e704ba4ae417782170a7e01e496492ef04c111662308467237908f611e82d78bb25cda11ec6c31ffe08f42308c891f92519c7cd81a32e6e17bc8158559278108f611e86c328ce3e6cb9b8055095e1b0c7ff84970866123c21885d90bde40ac28e850f25ea06a4485890f128a223455a85bb015e201437a82b70e1e40da11ec6c3086610c481185e9047a3e6c98582d6847b1b0c81185e91ffe13b402a86c31ffe408c24e8de31bc2051c24b8029003a10cc011848f0862488411e8fdd111e097495c82170ee614fc9908a9f08b217d440b84a8847b1b0c011801d244240c47ff814700524f249b69036828f1b0c00e8023086208f443988e91bc2378c8068ca3203211845578ecb1912051c65481b5035e0aac151922123da53fc0f48c9d206211fc4ca4ca991d21b0c6519023203217a4218900d08660b5e815851d0bea0b5a644d0231f9232246544aaf88621b0c474900d10e640642308ca3204608f4011848f017a63447cd902b01622abc0d08fc9191245f2654d17d230a068494e8f9a99471b0c47490190d8623a411e8ca3031a3f240c98fb3086240344398023091e1184a3d81a1034602c47cd4ca3847a10d421986c311d2378c6f087e3086240344398495004e168c2ec8ca3077e05547e4901908c217bc81581a50ab24f046348f9b28ce3b2a651c6c311d208f421a84331bc637843f184950b4610c480c85ef0a3a10c4361900d0bde40ac2878a8103ae27a2616c43508661f8cb244b85ad36511c0e693b8955f06cc0a3c495028d23a6439823d003a008c2188aaf017602fc15588e91dca4efc91090cc91d308f41558873091e519c7bf984909a121ce3618fff11d2426c05f887291d31b0c05d8ffe8bef125424793390bad0c8e3618fff003a008c616423d886a00740118431064617dc11e88e905ba48043108b85237a30b69108c98970b008c474848f0bee0c8c21a823d0862480416e862109a2117c91280ca91d317dc011848f241e134422f8c2d0dbf02ec84d46218cb210d43108a230ce619f456386df15a50e1624784d0847b0c8c24b8435091e10c41c2823d170a0b3438692d70ca60cdc1a188e8859b10d400e8023091e10c416e82cd09a2194c4549263010e62b25c2c23d0bee46f465182d305ba2e140654ca3a37a125c21a8023091e10c4907870d01964b5c5c2423d8bee0074011848f0cb2488411e920f045e032c64cc0bf1e9108f6011801d244219642fb86c3091e0b4c268845f04790e162fb86c3092e0074011848f0c724df438682dd09a2117c64c8659244208f60658385047932662fb83230c42032c8de4621886a198c333865b144e1b7c51045f786461b0c24b801d0046123c2fb922109a240c423f862119321c3445482dd1937198c3338a26993310d400e802308624b5c3298087068608e4aaa82ec9153125c247870d15a60b7433e8a228c43008c00e85f724422f9c36190311ffe0a0c81b96c3052a40d22fbc6c306463ce421a8023091e10c476585f7115202f47cd920f0162228cb9b9201196e40dc0ed81d719321bc44f789cf04e204445398621072a298a64cc48f13ee275c138811114f618841ca8a6a8bef1b0c24b849505be4cdc2fb48a98d860c8c21a8023091e10c4b9b80bd1f36483c05888a3240240dc65b8a870de22a3a36fc7652a7d0c8e36183231ffe02fc05d88a886471b7c24784d108be0c8c616c29501810c8e24784d108be1b0c00e80231f3602f47659221064611fc6168a8905be0b8c5268c93810e02b4b368a08985b2b64011801d2442123c2688497086a10c420b81db13a2021451282ed176219ac5648ad130da21525c2c01d004610c422f8b8497cf1b0c2188bc3955e40325c2c08b23a52abe05d80bf2152519c7ab4a2d8462195a4e4c76f043903c62cc80f10a0126565648a210cfa2b2a467c4f1138922a684d8873a8ce3d223dac7b5145e0e7452b47b5872e0e545164793803a028c1eb80a08f1f0b743864705892e0aac5c246df8046123c91246c3803a489a315c7530f1d1466355976f26e113768068ecb206240dcbf1903488ff007401195d888b340c4218900d086a40dc327863d1549102e250972a879714ac29e89c8870b02e47a4437f82120d9429988730f250b9e0bd8d2685af143c557414f859226520a3c02702a20f2c0ab40b7870e0a7ca81404b8c12189c7fc804b1f5a02dc8128147203a349447f924f2d49051e3138623028e0ac4a84814f29aa40ba0a7c1470c46189ca848dd50c5637449b380b7204a012c7d6814f1f86404c0628ff905ae168c0ac94712866513216bc4b10bb217cc1bf9030816f)))) (q (q (ReplayFast.packedGroup 6 0x7401192210265027e6bb80b900f2125400e802701f6027c0a98c3b13ea27844db883f13d618042d289e701b243e43e490fc82a70dcc3bf8d770172125c24a8029003a008c24780272cf605540a99329077e4c843b298bd010227d44ee8d7116e5027e6bb80b900f2125421a8433004e23a45f38c3b0102027c0aa81510b4a35fc6b986cd0d9e2b3456f8771105a4aa45714d7f88060efc61284290bde2f6a6bbc01d014135ce51f8c9b947a20e451d45ad892e00a4c2d41eb8b5a125c0148d772ce2125c6bb80290b5a616403c8c4b17ce35dc64d85ad0f261254013967d11d235cc0aa815103d635fc56d8ad9104a2b746c0c5c9256535fe2d68793017201e4011848f084659d438d8d75ab5a3fea6b9c079189623a42d68793017210d400e848f004e35cc6bf83bd01f6040c94284d1315a02146ba4d7f9aee125c014827e9aef312c2d68793017201e424a8435003a009c1e883d7077e0f640aa88e91ae6040c94282e31aeb26540f5c1eb1ff135ce3c98c3a9ae300a400e821f092e1b448ac8d4703f2285417097508b5b125c01485ad0c5f0b84171827a8b5b01e405c85ad003a008c31791b90e2e46ec4718d652aaa0b7c04380a31e8602fc7fc462f80f202e42d6801d00461c6c38c91bf11c6228caaa8087314916b631785ac992702ec83d462f852635c22d6cd7105be0b8c21a84310b5a18bc5688d650c9d16b67fc8d7105be293461282e3003a008c84a8c930b5935c605c8497086a00a400e8431014628ec9b6827b0c9e0b84568862f237245ec1458ff88c5f32e43358ac90eca18ba6b2c497086a123c21888e30e1a3594214467994522a6c566867914d132ae38d8a3b185b2b243688ada932b2ec44ca4991886a00a400e86310c5a0c6410b436f886a10c419b836f0ca626423eaccab0fa907ae7328e6703d605740bb912f235e0e2c61684fd2641359619b86529abf0f441de827e9aaf20b45654d538eda14126a8ca6514ce20b45354d4b95522a9c4168aac9a93137403c432b9a861a5c4df8d45011a01d479d424d827e4482123c24d0656091a6a3d7c903e607d45304d45951a01e4219843109ba2a2495b883f104e2a1c5418a8f088a32f45404d4394fa1a5c26e4d3d891e08ba68dc4dd0d2e2a5a36fc6df153533266648adf10922b0a68acaa7020b1db4082482b95c220ac56f43118efe125c21a848f0f6e4fe41884d0790e62a22680c83115b933f620a929e99f30ddc9174ced87860f6413f4cd7944a20b4667d609144d331e6658cc71451332e512836f151120ee41d8a82999320f44218ac0998f20e45134cc5886a10c454392d71431330e21a8431158e4b5c5104cbd8b861472654cad30cde2b1a471c497086a123c21888e29937125c2478ca88cd7326c3358ad89973196c3308a24996b1e04651c7b12641141e1a98506973703648704aaf886245d431e917e857f1d9431940b981722abc15f8ca3086210d4327807906660cf47258e571cca39bc21484191735328e03c80b9057e0a54b378ca3155e123cc644ca3886210d43278e591cce328c7384cb3805200744bd8cb19c3a085a657cad3105a2b5a656c62113232b64568866b8cd628923daca4d149e20e452842bf955e02e424b848f086245bc3da82bf1cca503c254899128a122a624b86e705be13723dac49731890b3621a84331be618cca1042bf891e5cec247849722de2abc05c8079086a10c415f8ad125ae194c5d8833f066e0d0c61b8caf15910afe3a38aaf017210d400e848f086222a417d82fd06660cf419f8e4b00fa0afc3298429059a1ed453948a9891e125c8b78079086a10c445492d70ca62ec419b8343186e32b45658caf932210a426e48a9891e125c8b78709115253544c8923a995b01e441c867d144228a44c8c497086a123c9fc87b113212abe05c8079092e123c5578ca99cce32a48b78e70995310c472c8783194718f438c8ad0955f007465140b980f2007405c8aaf19471c1403e8d7b245602fc6d74aaf892e0aac373877f0f022abc4398add15b220c45444aaf87862aba64cd555068a04d2644c497092a0dccc16842889bb137456d8ad9107a2a22612c023091e0b7c0594be785ee2b045618839157d23a64fa89f1107227ca17bc2f715b6211456f42f7907e20ec56c414794be20dc53540b980f202e4c0b81468173007491580232442125c26d877f0f0236c46be8e3f1c9a0a145e188e90dc202e417b95491bfd2f0e5208a3b105a28f2557c49700520a5413f487390e620d44238ae0947320b45294147852a051a474c497091e1b8c4748add15b6209444d8ad891d3125c371848f11d220e4413889b15c123a624b86e3091e2b8c4168adf11371a5c268488f911e20d44208ae2911f2b744158ada90e72a3c4168a8a8dbf01d44ea44dd89ba2a3441c8a8a89bb211c4208ade8647211c560423d996e02c20a3c497005210cc26e40798d8601e40a38c991ffd051e0a38079047a0c8c05f8f7e86470c8c0a3865917ce00a443984650dbd21ce439814700f248d405d8ee490e70c8c0a386590052117c36fd4010195051e191823d028e1b0c24b8029086637846f1903509bb1b9437394cf25a51166c4b8a38864701e436183231d9600d4818823d206a378c6f0843123a62f9c0a38497086a10cc24786e50dce59bc304959b27f21ec481184a9093a) (q (ReplayFast.packedGroup 6 0x1e405c8cbd189a1f0c04f8a89107e209c5418a8f13d22a04a03809f005200743d682a31966087a3d6c079005200743d68d4314fa1a7410e47ad805200746a28445043a1a4c54342978a4201e405c87ad189a278c1ee8d5f052e01e405c8d83197a210c42087c3086a10c44f2888f157e2b2453289e9156a07dc512926f1afe2a5c96b8d709b0745643e491549aff49bc3498a971ae311145684cbd886246743e4919693d310cc2188cbc93c701e442080b913d2357c303c9e514762b244f186d10c0e29924f4c0790f86027c6b884dd005200744f44d7180f202e46268497005200746af8e1d13ba087a6afc0790f86027c26e47ad892e1eb42908ced81721ffc1f18029079e09fa3d6c7ad16f3027c6a448bf886a07cc0fa8a69159a1dcc31a47ad8a421eb445f808d16f232561ee95e896f302345348353192a0ddc3d0853b81722794566801d004e1d9c5558ced13aa2de45da80d921fa184c87d869d21ee14ec54d4ced8ece2aac1bb843308621e94aa9926f0d262ae454d8ad50a5211148ca4c9594d202e44f28acd0ebe01e42198431145207dc8ac9155192a0de427c8aab0f4a554c8a98ab90a5213c454d830f0d22231456d8ad5198f254c38b8950992b10cc5bc8b9b8ece13fa5bcc9d5003a009c5558bb51735279621a89e4811b02e403c8435003a10cc0118b79042638743b28a69145218b434b888f255229e41ca96430dbe02341518f2896f300a400e8027280e29a410e8377305e49bc5558a9b16f2275408080d90a7643da5bcc25f24c52dce4258ada917f00a400e88bf2bf600a400e8e1d13d3501c10b48bf8a4202e421a89e3117e27963b2863493c7125c01495e913bb0f1c13f48bf8f5a2b3451f80b914d207e48ac86cd15b51eb629080b9092e00a43ff87630ff21edc394c3e304fd181e8ac81f91475148604f80b900f22794290860713e61ca4421883713ea27dc3b187b10ff11ca630389f30e52501c4f0472993d6181c4f98521013e279405c801d0866009c18183530f5a26dc07d872913ea1ffc3b183930a0a1fe4a7589e70f6e27dc3b092db13c622fc4624729813e279439480788f5b181c4f9809f13ca01e4a9989f50e5321044f84607813e279430380788a43027c4f280790a4227cc303c84713e1148604f89e500f214844f5884b13e1148604f89e507ae54cc4db859713ce009c00e80fd092a10cc21897a9280e0ce44f0852101b227a429690f687af01e424a801d0866009c4fa85a5107a27cc27c94070ece0f0607d8502861b2b6456e882515b50bde4178ad883d738943f1409f83d6125400e8023004e027c17b839307820f441eb83bf07b20b8c1548a6513e2055453a8adb144a0d5461d875b2442034c07d830d266a23143d68a088783125c0148a3b04f609fc17083bd078228943c98b7314ca27c40f980991f990bde24b802905ee09ec04f82f7147607ac00e802305c2101451284292aaa0d9c4e8808716e6299403881f31e2d0bde04f81eb092e00a400e8433004610c417182df144a0a0420192210852555419c837313a2148456c8071156a14cc79e409f8172125c014809f05ee181c3ff872905be3094b9b919328da277414049c9805200743b589c893bb125401384030f6e4d2c3368bdb02a11ca605c81eb092e10d4014843104f609fc9b682e124021edc9b7869e8c0f027c2d6c497005233b217bd609013d060e1ea9252813f027ca03809f092e00a424784d108be357c03c82f7013e0d9c24a84350866123c0138431085257b41a28343080a102420188cf02ae148432b87b50bae32bc37989dc813f07ac05c8079091e027c0c185ad16f21c5c64a8d7305c60b7c61284d100f21ed4011801d03d648845f38417092e00a4219848f0862489c14084030852555419c8cc70a42089439486070e1a1c3c34692b30bde1a8c3e48adf13aa2ae45668b6f80e214cc5b74c95805200741418b73244e4db4be08ffc96f3008c00e92211e6a2de46b98b7322b2489c1428ffa96f33094c524b7384be37ca467c497091e101464a418383060dcc04f81eb092e125401487a1305e1cbc2cf945918561764467838508be1a745b982df080a61642144b73804600740f59221017201e424a8027241e0ba41eb89972bda100c0ab89dd0e2e62924eec4312356467c8db917f316644c2467c497091e1c2434884d08307060c04f81eb119e0dcc24b8495003a123c01387a1305e1cbc08083850d3a1a443848d93185610a43c9973703321724bae48cf83060dcc05c8079003a009cc17810113ba46c487e91a9024a233a4eec717236646ac87f87c9024a27520c1c18306e6027c24b80292e7a0d14aaa899730b1060e1b9809f03d600740118183032610a491095508307027c1b985ad030517de3658a36830712540a98e450339054e0c18185030e10a4af684032d31027e0a9809f092a009c0a881eb003a008c910933482a7027c0f58659017201e421a801d0866009c0a980d3020613e42fb84fd13ba20e44138a6715c21024954955507d60b8c1518a270c6a2b2c36595b093bb01e421a843314d22b7c1ac882d0eaa2b8c20492a92aaa0fac1c982e305be0a8c1868a290f6a18d44658acd116e07dc5bc45f79aee01e404f801d004e054c08184f911d22f9c0f584970052008c9a9926d0bea107491093350bee302c40d415383d6) (ReplayFast.packedGroup 6 0x12540aa8497005213dc0ac92810a5e05d40af8fb88a5f19e4890414d811a056404f8079003a009c21886a1020603ec3b692df0ff6165c0a68a81150614bc4178e5b1cba328c54747fb811a056400e802702061eb63b6843309fd1a86046809f017210cc1268a5706b21d540f587ff07261a844c488c7178e354c53f46a186b253a42808a7f18da0e7e29589bf26722a020f5c079013e02343498159003a0e7c547882f1506165c53f80db03d643bc0ba80a11f451a4e0ac84952cf638940ad8e34873f1ec43c08159092a10d421980270fc64c843b68a7f0b42036c07690ef02a20e7c9038a6c849b01e42198831108e09343b68502849b09340468159003a0cac05c87ff011a056424a802729f514860ac801d06550936046815900f212542d08693049a1064877424d82b21254013852101da054490386a1049a295406d8a6e849b0e6412646a193fa036c5004693892a05642d084350866009c3fa81eb0a421e0407692a90fc6054471a8a09027e29d2290caad01b629aa0f5c4350866389c0f54325811a056404f8079086a0074219802715160c8c290859715520a6453381030756036c7138e2506490a6603c808d013e2a2c19185971552056405c8495086a10cc01382fb0a76055453b83990532058c4e980d71c4e0c963f190ee82c71dbc17d8159086a10cc1b59461064a1f8cae58e371c4e058c6d8429982b20074013829901f914ee3b787b707921fea14cc36b0ede056424a802702aa29dc1cc853b254e448414c867982ba3f7a29dc497005213da290c433173e02e43ff8079011a027c545832302b2125400e802715b221cca7580ed0ede054408183c70faa0f3405344f787be09fa1e3c159003a009c0818159092a00740138155065702843ea429781b643e20a6c849108e2afa046c08d06560a5c290809f00f2053426e88471092166c55f414d811a0cac14b852100f205342cd83238d262b020a6c08d16f1051e21a8e32811b053419582970a4202e403c808d0b36214433c884b106a2b12046c323028e07bc195809f017201e421a8029003a10c4a03821f043a02343b292b7108218b4b218ad114ca274451286591a36089c1a983ad0eb601d45c94323a80e01e4195823f0a76223c70e814703de0a5c2b88521043e02344208843064505361958079078e053427b888e829b0cac03c8521078e051ca03821f011a21041c981ef013e02e421a8029003a10c4b6f8765256e18b4b2186591a3627445328a2515a201d41ae875b029913de70e832b00f214841e38147280e087c0468843108207bc14b85710647299455f8ac90ebe141c2cc89e924de23345538ab5152e248426b852909ed087e014801d1962087a0a3c2970a42051c19195e903261142191c14706560a5c29080b900f20c8c5bc859b0ede4b041f04323892e00a41ee89dc828f027c03c814709ba051c19582970a4201e42cd869306462afa349c84b10922b621f0c3e1158a20c456043e1909220dc570414787c2051c29dc521052e166c195807919f214ea33ccadd106e2afa29dca251096287a1e3c77f052e10d421987e3066648ba0a3c3e10ec6148414b859b078e182419580b900f2051c3a18e3b0ff60f8c6a341478ec61dfc21a84330fc64c8442887b7028e07dc8a6839514e220dc53d43e1878e1824195809f00f20f8453486930a7619e42188609086a223c350920305d914ee3498a9b0ebe0cac1a982970ae2148403c843508661eb42cc8aab111e27a455c84d70a5213dc491887523ee28fc29d96432552275453c839525b51eb603c872996e62b0a349c69324de28a2349c32b06a602e403c81f722b21a4c0db869115b62b5438b92a28d2701e438d8ada87c30f1c19582970a4202e403c83e10eae210c420888f14ca2afc4f482f3075a07dc2cc8ab522b238f48a68507154e135c3e28195118a232c43b8fcd116e182c05f824687c30f1c3ab832b00f2210c42082970ae21484218888f14ca2afc51289e90b3249bc55a8aa7152e135c29484f7124621d4a6e89d124c635fc8ca43c786560a5c290809f017201e41f084dd13ca0f1a1f0c4350b360f84b8e8abd10922b2a1f0c9e5157a212c56443c7959a2104564432b813e02e403c843506560f1c31a89e50ed613721e3c09f150a0cac14b8521013e02e403c843115120f1c54684dd0d9646748ac83e1143207dc0fa8a57192a28ba1f0c09f00f21a4c93843c7892e10d401484330b362a0c4198845151e2a2c3b1885125521ca2195c5210052007419583c70f5a0f841f1821e878f0f1c3d6c09f06562a1454680b900f210c454484dd107e209c3658a83151e46744f48a8113c6501c3d649e380520074afe43c7852e148404f80b900f2166c5418a8910662114547885115150cae14b8521013e02e403c83c70656166c3b587fb15061ec4547883315110cae04f80b900f210d400e80230862137470e87652c862864195862c878f0a8c290809f092e278c61383c72691309e03c8029003a085c70e84dc93c7125c1e79348852f148414b8497013e278c6768a8c93c7027c05c807913c632cc3188a85184e1f248dc8a890cb619cc6624cb380f202e44f18d83197a313404f8d5f13ca2a143498a1903ee07d465946938d261a745448a8714fa20fc413844515062a3c4f48a80996728bc1ee8a5693c701e43e1809f09ba))) (q (ReplayFast.packedGroup 6 0x17140df412186ce100c1de8428821310cc29f40d7905a209c56f40a7811a01e4014801d014e035c0e58121280e05345348761189653b432c8acd086e042454d414d80f2035c0e581210eb2209c053808d0052007462594ed0cb2036c54b8109a4de1a4410e810882432aac4138aa68213201424784970e12023403c8109159a2b6c5348a2915aa0d540fb86f112a2459c4aa84f3118e0c3a084c805091e125c3848779104e1ea45328ac9144a2b44179835503ee17e4113810926722ad426b8877118a253418587cb0c350426532835505e613a43bc801d004e04044e880d91722092487690e3118a202c09088d081af035c4138829157d035e56d88331585029e04f80a700f1027e03c809f100a223a04fc0d7013e2b8c03c8435086610c41268e1d0eca4adc51492a915aa053456d835b044e29e43bd866713d2590c17a83f11572275408488d11162092c36f869702d1093604f808d00f22b340a68adb03962aac3ae8437153605a493786590d2228a4a038ad506b6089c53485f903ee0914a5d8cc71161072e00e8433004e13e43b3982f049a0db41e0409f80f205340e5809f01ae096414b80791082023421a8431111e2a9c56480db13d2480c3ac8a97156a2b44937877d09ae32e42fc8a25280e299417981f70a0e23144658877128e1f1430d429780f2210420b8435086610c470e8765256e590c4478aa7144a274456889e925521d641ad877b044e2ad453a84d7021214b417a83f10736234419888c5124e4b6c28b8a65088a346c4bd41cb813e035c03c81cb052e096444780791082023424b848f086232dc1928323256e1c32192c48f02d21a4435e432381b62a5a14cca9d159e10dc5564297829a01e20e5c079029a027c0e5425988661d9c12683d709fd072e06b8079108227c44478a4d141209344f48aa7156a1df4085825915921d94b2181cb13a1096603c8841011a10dc54b926f144a501c1ad822514ca07dc33f424d886616645cd41eb892e00a4606409f80f2105c04f84dd02b2007401381eb09f2501c08141eb82b20074013986082c71054c4f409f80f2105c04f84dc81b72b2421b8aa6813f027c0ac824d0a0201e4420808d0862036c14c9101221e118c0b1816988fe62b20b1d26303aa270206dc09f280e05641268501076201e4420829902b2093420b90f307da0a8c0468431220201e424b80db220a118468d86e281b7439488889e50c322b2204fc09f280e035e03c841709b902e63ba8504813f056403c8417013e093426e409f80f221042808aa701b62992046c07902c60234447808d02c6027c03c8a8f014f2e3c546408d8172029c3b180d70efe02340ac8495086a007421980272f52028419993210fc61edc0aa816902de3f7c0b28fb882d343bc86c81691f4502e6053876301ae02340ac80b9092e007424787ff0ff24ca419540d781ae029c0468159003a009c0f5416381ae029c0468159003a009c0b181eb820613e407d4163813e07ac0b18a57151a029c0468159017201e421a8433049a31341f392a90ece29fc2c0829683d7029c0468159017212543b187b1196a1fe419997a882c7029c0468159017201e424a801d004e035c0b184f90b4a040c12c884103d646c414cc581154d09660468159003a035c01380a702c613e408184950b4a29a455580db21f215f456182130a41058e0b1808d02b2029c06b801d004e03ec12680b900f221040f590fd14ca03544e8424d892a10cc2d287670a0507ae04683b101ae056404f917907da0aa40404163811a07544ea414d8e5221044218abe81af501c053c09f00f2137406b808d014e053453b839903d6009c0ac849502aa01e4191816301da282c09f8e35196a0a643b783c6829b035c0f58b7904b2093417d876f1969035e04f807909ba027c54581eb01ae023412c8693196a1dac3b78a85029a19dc32e8cc484b307ac046815900f2007401384f7029a040c3c5876d1cb632d20f5c027011a056424a80a702aa027c03c83cd15162a3c4128a8d04b20f840f587fb0fa907ae04f83cd07c2295c5458079151e20945468325011a056400e80270b2e040c0f543e180f2027c1e6825915162a3c4128a8d09ee14ba12cc25901190f3603c809f10e634041e643df914606f21e6c079013e21cc56c43c788662e7c1e34299811a056421a801d0866009c14c85970fc6299c0818aa901b6389a0b1c08d02b202e400e80270ffe0a642cb8a6702062aa406d90ee814f02340ac809f017201e400e8027014e21cc19283cd02c61edc29d90730206093456c43cd80f2027c0538d06864b0f8424240a7813e01e421a843325520c940538cc9151620ec54640a7811a056405c8495003a009c29d876d020616843ff83cd014e0202192c433086a4aa43de808d02b202e400e80270426481c5bc83c920e61fd41e68103014e1f5206bc09f00f2035c26e4213892a009c0aa8d8102a1058e415883d10622b8a06bc659011a056405c8079092a009c192814d05f61dbc29d8155196a13dc109883107c209643ea81630b2e275c556853d01ae43da12cc1591aed084e17d876f196a02340ac809f017201e400e8a8f105e2a0c29780a718aa0f7c50c87ff064e51841b185710b2e07bc10989bf14fe2a1429e8c6d0ea60962297c027011a056424a80b90a76055461d44f7817214ec046802702b2) (q (ReplayFast.packedGroup 6 0x5cda083c0ef14520d8c3c384350866008c2188079011a027c053806d151a2b8c3c08409020e0b7c9018be715b622a451f8ad50cfa089c17a97e1116222e446e899307f237cc3b993eb0e964aa44fa82130f4e29e41d18381141a17241ef8cb687f3125c21a8c23037653d43a6877115721e542958aaa85eb07bc45f410794a2029c5718107081e29e41fc82f5013e2a34204881b0e5e207c514822500f203bc1b187770f0e10d45f38adb05d232dc2e1867d2a7e283455c80ad0216235493988b70de661c456a868d153503be24b8029090a03bc08380a715c6103c140415188c20092077ca29090a29441128acd0cee0d8c4119619131e22dcbf0824b03de07dc0388a6913aa0bb4a6c8495004e109407480ef021e16940a88d7726a627d2242ca29159a19dc3c38435086212144119619131e25d426b8223044e2b5432b92030dda2b6c433871d05be1b3451f44d7959a28a43c38677090a208cb0c898f116e0d8c21a84312fc2092c0fa806f00e628fc54d82df10ce480c5ec4485959a28a421a8029003a10c404f80a7151a2b8c16f92030d3e28fc10d86b088ff1184bbc40b78d7202da211c6b71835107e2518b8087db05dc61a43e18866247a1ebc2ab2bcd0f4e3c089ec87a3128cc6943cd906a33a21e3c4ab2e4d0f062ae96be822b049408a43bf8076632a1dec36518d90ec61b896128743127cc6e437390c251b21b7c76310bd0db627085cc86af1024b7f40758f8601d219ec49d27510cc614f9646865713049d5432588ce5f2a191c03f2f5d0c3e24e950c861b4fdc9b0429782c24612139c16122f909260b99444847b128cbee41c7851e46420b1c46f2da504fe2588556826b128cb98412b89464d32090c0332659045601f96fa820f01d404f8a8d014e2b8c046806d091e1344b9b89e915721df451486ed08121e0424b8a510e1a0ba411281150cb21924348868d15be2b341b18b6f13aa5554112839308460efc1e8834f14f229a408382f507f230f405e9272822b01d404f8a8d014e2b8c1748497091e1c3401188a3081210d401384310ca60d2419b8d65132e0efc4fa894b038e283207cc4350862626203ac07901f201d45f340d583ee2b3a03ac0f900ea029c03c80230256102411e883901aa299409093eb14ea23a41098d77026a27440e28a09196e17244518114826b27a455a84950212058c55385a5141214ac89a813f1f79035603c823d1072029c07c812b01aa27441c289e9156a023403a8249081210a43c0806d0e0a096409a852b154e03c410981631412071c474413586b20e4c22f8495091e009ca748989118e584406981352c2604cc0888a09307e02143c9975d1f1e068c7de4259892e125432c9405010a26544c882a30c61035611e8359070a01e405380f9025627a441c8ab50f02023403680750812092421487050726047c29980d5118e2624a74865908be023403c8497092a0074011940528ce1e4c060808725724054171863119550356b08835701a60354553827311d1092611e838500f2029c07c812b13d220e455a845f00ea027c046802906e20d9c665842304922744532853313421f2c1da83a11ae629d4612840f275a0a54038824c849319641b7423d847a03e456c8079014e04ac1c2845f00ea023424b8023091e02cc12482970dce030412c42978812125c01482e3144e01c44e997512aa9096600e8c9b01461b3c10f4249892e514400e9227070a117c0468023047a123c05980c101f201e43da8ad9014e04ac03a8497086a10c412486590e361c647cb9033015a1c3450586530b920d24c344249870a117c0468023047a123c05980c101f22b6403c80a7025601d424b824d0f921f2c38b86cb0d9e2b2c6b982490e1a1a3431882a31fd10926b7b85ef204108f607c8ad900f2029c095838508be01d40468435003a008c247843124062b4c17082df1152289c3358c9b01461b3c124824d114608f2126c01d0046032c76392212059092622f848f00de01c44e9837102720444065821f817a3e5a095cae110722b7207cc0f9039601d41b9877f014e023421a8431043e3224214833d0686102420188cf2642501c5358a7b0cae1d343b283a1053249bc095421f80ea0dcc053849700520e4c1c2816924de1a4434b94070f421d34397812b0812302c4cc412b95ba28ac56b8acf14d61b2c1aa81f7083d03e624784cd011a01d41b98079014e092403684090efe125c24a8433091e10c407c8c4b2aa61e84348872f1856206c2e8870d021e031a07cc07506e660bc03c80a7049210242148029003a009c07c812b12f60f4c1e8869d0d2e03f410d84508257297c41f8a6481f30c0c03a837300f2029c124877f081210a4046806d0e0a125400e80270b3e040407c8a9f13962afc06c812b0afe1f244f58997049a087c4f290eb03f22af2095d1110d961c6c55e8697221d03e6181801d004e040441f8aa704b2274203ac09f00f20a5c6a4809f01f2295c3ad8a8900ea29f40b4926f0d2e19643488a19150a2a1c1aa81f7044e1b2c2fc94ba80eb027c0538a8f13d22a040e58a7f011a10dc2948a851c3a1d946a28a192c860d544df8075025503e6a038d48817310cc07c859901710a5e541883f151109662bd853701b24412126ca35107e28ea124cadd107e2b1206bca1700e226f2053c079100a029c06b830c829b) (ReplayFast.packedGroup 6 0x4d8c52792ed15c107ee22f8075086607ec10e838484b301d44118ab515b22b74504874f2c2e1ea420085b32f42261a10ec65900ea208c36786cb13f6290451b84010f521a3422c40d7840a01cc03a80ef0cb2208c21a801d0046123c21882ef05da4884b9b84d10be2096406b82f52aa208744338a8b24060d8c3a793632a5a1a7c543898f0dda089c45b897510425f84391872f03de1b1431a42f58cb201d421a8431137e01c417a886724060f1217ac9bf06c2196441188570d2e1a445478a870de20bd206bc07301de01d410282ef05da008c00e92212e6e123c26885f104b21964411848501ae215c34b869106b6076c4e7435b86b60bd437881db13ad0bd6113872112e6255c45a8951049601c44e640d786b6196403a8823086a10c443382f52406089c06b93df0dda19140ed89d281af035c1c0448580e603bc03a820505de0bb4011801d24425cdc2f882590cb2087424282f4843b602c21a84330efe1e5c10e874a85eb0d6c03a8823086a10c4433920315a61d3c9b1952d13261bb447a93df05ea29ca27bc77f1551121631c80ef00e601d4011801d24425cdcaa8980b0be2121421a843309ee219c3bf87970e9513de31c848f24b22082242c0ef00e601d4b9b82ed05de10d4397821d0d3e0a3c14a8634843b125c24a821c84b3196403a8497092a10d42198a8904b21dfc3cb8857090a2e743a54485b016076c4e8425995120d6c03a882315b21d3cb0b899311ea09c412c8a7487030d6c1c088f305ea121453b84d784964af49b142f586b60bd2242c35b065a089c62e839b14e50f165458a8706c64d8c11392c48703262c45a93630496089c56940d780e226fc4e9835b26c6264c47a80d705eb0fc41cd8c5c843b215c5ce4205ae6e01cc0778b87040a286403a8a250cb2208c24784d10be2087451388670e9e0d7c3c8952d13261bb447a93df142e09661f8839b0835087632c80751046215c3488a2b14461ea41fb9896840b5cdc03a885b14561ea42128a250cb2208c00e8023091e13449b585f1135a117c50982df1422028c3679225070907d600e8023244103be039807501de086c5128497086a10c4b9b81f50dc61b9c1c086210ca6215411c885b05d907d6b9b801d004601d410d808b086a10c40fa820503d228844ca8cb910c6288c63d82ec840b07d400e802300ea086c043808b26722874b9b85f10bb2123c9b5845f28ce10d493d821d0c5a051c94287651be6286c5138259050614ac1c283c513421f448d141f580ea5cdc2f885d9003a008c10d808b091e4dac22f808728ce01bc5128485036e49ec10282f507f21b3c1e282a3142103be039807503ea07bc26b80ef04360e06bb3801d2456008c247843128ce022c22f820516da5cd49b583f9307e407480390250702404a26bc1f503de01cc00e802301de086c0458087090b117ca33806f03de18c403a84312e6e17c499c947f040a0bd41fc976f01822ac48038c9720490fe605d8ff88437123c21897ac83eb125c014801d03ea0fe410d82170dce051a1fcc1f524f601cc03a848f08620a0c15182a72e6e13449b585d90be2117c23e9467070a0f141ef8c930fa202ec84843df9fbe1f447fa43c5a8ce03041e28f910fa23e221e2d46701820e8421884330a3a10d41e2901d2006403c80d821d2d86143c23f81a9028e4a148108fa91406238cacf81c2878b1f447f08ddb13420e8e2a781a927810e162188f351aea03047cb9009203e4054813838180aa05e4c6c421d8052007410e95eb13290bd612691b883eb06dc077c07300ea03bc24b81f505ea18c415f8cad0dcd0bd65648667158d0afe21a82be83eb01cc03a8497086a123c21886530c9e08e438782ed05d221644ca8107852a18c2077c497086a123c21886610ce62ec456886530c9e08e4387885905d901ce5148107159a0bd403980ef036e19cc56d40ef80e6041c56680ef15be28a40fb95eb14d101ce17a8107159a28a424b801d0046123c0398a3f01461ba40fa838508be2b6c36691591fb24894060407385ea041c56680ef15be1dfc5148497092a10d4219807303ee29a417d87692bd2501c3a583c50f82215cb9b407385ea041c56680ef15be28a41c2807314d257a4a0383dd084a27d40eb8a8c80e70d5403988b1116622d44a9893111e61d7c21a84330d222b6c56a894f23f2254452887170de20b7c03c8ae3151a1e5c954891514f101ce32c8245048e089c0398ad50d222a6a17ac107003a4d3a083c0ef15be125c21a8765020e54fc0ddc6e70c59041e0778adf091e226a077ca2906c603bc0838823037629441128adb05da0ba433e8425084e5034534983d131e22dc4ba824b30e201bc54d98ad0d1a2b5437987208377041c51483630f0e10d42188adb0cfa06ec16f8a8d10d2219c901841315aa089c1c0898f116e5f8412581ef05e90e065148adb0cfa208c1b184330f221d343a98aab0be613fa17aca29044e19f4083882301de0d8c037807113aa17c432281330dda034c41093df184629e4bb388f114d20dac6b041bb94522b6c33e8107104603bc1b18497086a28fc37382f5070206ec318874d07bd0e0608382ef1452125c3738a3f05ea2b6c33e882301de0d8c3c38df3028e0e0443283a315561d4c1efd61718f2263c03988b715365f84346822715a90e8e08480b913aa074c4fa438190b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102410f882329a616a43d88781011a10d421981832c1228545138359124a2654036924a845b087c66b8072843f01cc03c821d90c25cda10dc3f10835082653f81d713cd07d64e281db14fd06ee0eb89f2828f00eca1240f9839e282a079c66b14462b4433e8ad281af125c00e8023091e009c2188c37185e1c22053d2d7014d027e04f8ad9014f027c568865d1591027e654865b0cc62b2a03ac435086228b2039c073047e125c21a843100ea196496b80f3013e051c12e80d7014e02140dd8ca901f2273a0ddc659092e198c32d89d3159618c437382e303b62a2a0a3c6591a7a06ec33198ad1531027e0798431086a01cc03a865925ae123c0a3809f04ba08bc32c81bb0cb662b454941bbb15a2a5204fc49700e601d432c81470dc603cc04f80290376087403980750cb2051c04f80f3092e1b8c0dd801d014610c421a92d7047e035c05381f506ee0bac116826f28ce030464e96d483771964218843525ae08fc06b80a703ea499c17181ba83eb0214c5641bb803a009c5da84512daa196c3088615139e2a9453180d921d503ce04f8431086a01cc03a865925ae125c00e848f15a203cc56c81470dc62b2432f86110c2a2a5cc56825d28ce457c060863d1fb245cc3c780a2828f125c21a82bf0eca082c0dd40f3886210d403980750cb24b5c56884970cd2197454b8ac9315a09740fa409f886210d403980750cb24b5c24b809f04ba03cc568814715b219a432e8a97159207d6042863113a207d43734147886210d403980750cb24b5c0798ad1013e097415f8ac90cbe2a5c04289d1028e07d617181db1511051e24b86e315b600740518607147607d47fd809913e103ce04f946700e60974218843500ea196496b823f092e007406b80a7010a03cc331865b028e0afc93386e30412028c0fa8d7484132a8c4e68497003a123c01382dd176a1c3452484510de6298406c90fe828f023421884350cb24b5c24b848f15be2b2c318863307ae1b9c3b982e305ba299c545870d075a2aba079c09f00e601d421884350cb24b5c12e823f01ae029c0428497139e03cc65480f98c621b9c17181db150d03ce04f807300ea10c421a865925ae097411f80d7014e02144e78ad5011a125c21982bf24ce1b8c6618aa50d965cdc2f891a90a3a14b455940d78cb2199433d867115a60afc66140a78cb22a54331865b15320afc549409f80ea196410d4075891e01cc053814703ea0b7417180f304ae097c24b86e3013e01d4411973709a217c434e869510ce035c38693df01f21b2c5428a4915962b1c1af86f32a5903e603a88231512293456c8a7507e60d7c1cd94b4813f2b6c5668a8d14a2027c07c882318862b520a3c07301e609ac24b80a70dc600a436182090c5e051a10ec2e104f508267a28205817e3fea0a3c48f09a21b0c03980f304d6125c05386e308be1a7426e807910d2008c247843126d617c40a380a9016206841028ec71ed23d4c6398feb1ee1081605f9009202a407cc689026828f030410f824c820f123c18d40f9813e208c21a843101f2195c56f86ed0ea20d7ca9640f3892e029c371820501e60a4c0a340f380e6081405380f315b62b2414982dd091e008c059810707f24252083c2e3151210c4bb7820904ba0a8c53283ad2306631a079c48f092e10c421a807325ae081416e870d004602cc05380f3104608745638a490de646ec1498107205d0876218843500e64b5c3658ad518862942102c0a7092e1b8c00e80a3028e07d60fa8a3f0bee28ea0facc2d0d9e1b345664147a05a051ca3380bf1eed051e8dc848f020f08bc06540f3886210d496b84970dc6123c04f807515b62a345668ad505c60b8451f8a510e1a1b3437991ea814f01cc24b8435091e10c40838823013e01d40538a8d15c60b8c17084090dce03cc96b862d0e1a1cbc40d40f3892e123c12f868f184603ca083c073091e041c34c8ad90d362b6c21a814705c60b74a9f8a89149a1dcc0fa414795b6125c3738a3b0c62051c0f7821d14c907d653283f306be6202083c1f500e60814125820b020d092e34c849708621b9c3188147237207bc12e8f51315a2a6c54c8a3114b208761da81c0840b01cc247869a83eb01cc247869b0d8a10c4318825d041662b48d38a9b0d9e28c2077c35f317d035e21a874d0eae1d3c31a8aca80e701cc03a80d7040a03bc32c8823086a0074011848f086207d4043973710c6216c268936b0be2087403889d113a6275c1b1874f2a5a1ea44d686ed0de226e490089ce843b10c4219851d08be01d441182590f52087455a8ad90496274212cc4310866147403a882313ae2b8455d824b8e9e14cc1bf8f3d03f707ec7ad421d80ea208c21a8431135a0874c4b872704b21bb44d5898b26c6293c9008ad2843b01d44118329065a08741258a4f11720b7c4bc8a3d0d9e1c8a12cc45f00ea208c21a8431101a625c40786ed04b214d432b8a4f0446087212cc07510462b4c4e78ab30e9e14cc1bf8f3d03f7521c7ac41f580e601d406b81f510c65cda0fad73700e603bc10280d703ea07ea10ec36309ad07ee03a885b2672109c32c8495091e4cd409997cf0272175c1a0834d04b213442478023016201d421286591046125c21a843126d639140fd82df0e1e195c10e872105ea294c1adc6f315ad0bd603a88230f5226b43788a4a843b25cc4b8898b134a) (ReplayFast.packedGroup 6 0x10d432c866f0cfa19ec1378cc3152a288c3b58633043f0974c5640d5ae6e01cc42e802915122a2c06a86590cc619f466240d58052208c03997371512214c547821f10ba2a2c1168435086609143a587b714da03544d5898b0fb608a431583bd073d0916014973700e6214c547885d15162a24411876d0ed61dbc53f8a8514ae32044c3898f12a626944a380d514da0914543894f148a09c451781f92409091641180292e6e01cc42e8a8b15121dbc52b876b150a32044c488c706b219bc3b68a7f0e9a091450c81f718f22e44acc806f137e034c099424580e65cdc014882315122174545876f14ae1dac54283590cde1d3403a82378dda54b2116c2fb05fa295c53683590eaa03544d5898b0a4e1e4432c8663198903563d783fd086a10c4473880d01aa291210fc0292e6e01cc4298a8f1512125c247878322de2a1c3788e71043e3a5c748802900e613b4114c7ad14fd087e014973700e6214c5478a890f062a1c37887851502123c24b916f10ba2a2c2cb8a7f0a563a4210ec3952dad084e5328a6b03d710d421888e7101a290c37686f12402298a0c1ca67075228f20abc75314b503a61fb83f114f5035637686f124022a1a014c073043a035403c8029049603a4419882d158103a617b8abe80530354046806d00e600a43b68cb500f22b1456e88452c122b82014c0d5011a01b403c802900e62a7c5538833108a2ab4554876319690356046806d003a0354050802900e610d4219802701d2041455689e70f021024a6982130306040c12285ef045104160398433020903a6402808d00da01e400e80d5014200a40398495086a10cc0138157105a03a41ea83c307b205540f587e3043e1804a9989e702022f4a10fc433043d07ae4168805003a028424b848f0f061dfc8b78caf13e62f0c37880991bbd03a603980e903d61ffa10fcb9f1a9503a601480730b2e03a20f5c08d00da00a40398497086a123c0f5859709ee4fe20f5c08d00da007406a80a1005201cc24a802703d62aa44f39533062203f40aa822883d71eb40394157805201cc0a9c4331a290356039801d0866009c1ed8153011a01b4b9b859b06e603545d0815727d655545cf810082a70b5c0398029086621840a98a9e82af0f6c24b8495086a123c1a38403080e4fe4b4c41538eda167427f40e9ac122aa2014d73709d201cc24a801d004e218401483db0b360dcc06a8ba1033a4d940a9402989d201cc00e802700524b240c180fd068a03a2014c01d005213a40138103045a055c4f881d313a1055e039886106e2326206bca6503e628ea014c0732c1200a206ac07307b6166c1b98ba1033d00a606b8659043e01ccb9b8861011a01b42748495086a0074219802701aa07ac12c8a6706aa093411389d306e25554014866d0f260f6c3c080ed02ae0b02113c071172252fc1234029891e008c10f80732e6e218406b8659011a01b406a81eb04b2299c11380b115c20afc5278355049a08fc2748495086a00a400e8433004e555416f975d0f260f6c10b8237058327cc08182458fc62f4a113cae1057e293c1aa808d00da01e416088cb116e09141238223044e01c465789d30f060dc42d542c18ec20c2c5c883932cda274a15fc76106aa08941ff86f5048a22c445988bd118e0b041858b91015a0e4c4e9966d1415093621a843106860fbc20288cf080e102452786571416089412680ad2aba091212cc1eb043e01ccb9b8861011a01b411f8435003a008c24784310ede32d40c1834506861014c1a88cf080e03a452786571416021c4e9824d015a01c4771418390c2060a0f5c073043e5cdc430808d00da035c32c80d500f20d8c41681eb059a1dbc65a82bf177609642028182859b2184535840929a603b4a7b85a905b907ae039973710c201e4416821f011a01b406b865901aa08fc24b843508620b343b5869f05c20a0c372837303d6480c15f89f707662612170c65910c208fc170840906ae534ca7b97110b520bd429583cb14660dc41ec842885eb1d4ca748bbb2ac2261c523832f25421452170c079057e29045dd82df04b10b364308079105a1d4c046806d01aa32d415f8bbb059a096416f8a40857f14f415f42cd996a20b421a84332ac22614113839d195e29ec3c187b70e9503564308079086a07bcb0682cd01aa1dac31a8cb50dc235440f98bc2859b07bc21a8a6703ee07cc5658a3d0ed6608206bc21f00e65cdc430808d00da01e411f836f01e6035c0f7960d059a1dac06a8a6703ee2b2a06ac1ef2c1a218403c8363105a035420494d301da53dc2d482dd03ee2814aa18ab085bb27f4aa18a5c81ab03546a842cd83de10d465a86331aa207dc6ab8ace81af01cc10f823f2e6e2184046806d06de03cc03c82dd01ad03ce21a843301e626543c1826f0ed64aba06bc07310c2023469e836f00da01e40db89c9196a2b8406b826f195e1bc493d902f00e632d406b8ea710c20234011848f004a032c8f59835184a060c16642dd847e19f43a9882d036e272465a826f195e089cc4e9561057f275c2959339157509be21a843101ae193a12bc43508621e9c3db89ad14ee293c1fe9894843f095c10f42599472293212bc497005218ba126c24d06b62b72126c6f50df22b42125d60900e508b62d68072843f087c1168a1f00e628944228cce845b01cc1168a2b01da27e4a7b8a1d0216)) (q (ReplayFast.packedGroup 6 0x396722900e81c31f440b640db81ca001407040d98a1258f206bc369041a358206ac01d046a08ec01540b9821a497c62040b3803a4d64b6e881c814f10b42a79382813f007425c85ef09364cbc9819472811b129c98b40798482234a03ac27b2536505a039cda1290e3732014c1232211009e24f86d880471d3c1af873b0f2100760148027151201cc00e8023004e2b6404f8075011a01e44188add00da32d204fc659086a10c439a876b014e03ca013c023003a196403a808d00f200a40398435086221cc0368cb501e61dac96b809e8047007432c8075091e05a4268401d816601d40469737005201cc00e802314ae2a1401381cb2a6629fc4df843714fa49bc06a8a18804f00a4059802314ae0bcc00e8a85017201d404680792e6e01cc24b848f10e62a2c3d880ed0eee0d6406b89ff14fe10dc53e89e91502042c492852b0b5253a4965881d130e0fbc20988e31b2623445228695044a2862011c01d017202cc03a808d00f25cdc039884700da008c0768cb50ec603e2011c07500f220d40469737005201cc4398acf14d6072ca998aad0532275c93780d51455007605c80b300ea023403c9737005201cc24b8435003a10cc011848f004e10c43b5806d196a21cc3bf81cb2a664adc70e874b02021c2404387b701b620d45358aad13ae28ac53d80d9044e01c41ca81ef03e63bac61182ab1481036e00e802702022a3c52b8a7f137e2a1c50c80d90de201c477d40b980522a24039973700ea01e405c8ad910622b7407681cf1411035e0829736817302cc5328075011a5cdc03981cb2a662a9c4e880b91592036c54b926f144a03560fb8226817301ccb9b953313a201d40e58aa70ec61dfc0598a65011a10d42198e1d144a01b4113874b03de035c3708c22816701d403c9737005201cc17d876f196a02cc5448add10625e7c56c40b380e61dbc17d8cb500ea01e4b9b80292f3e21ca03ac0732e6e217403a80e90ede054c06a80b306be208c07883f70212075c0ed80b903ea1d4c08386f12a59041e083810e82a718e421a86590cd6027c1068632821323bc4d288f3131603541fb80b306be01d4039973710461e443928753101a1bc40a940f181d20354b9b807310a6075c0ed89f725de275a074c0b300ea0354b9b807310a6208c0748add14d6198ca40899311ea245453d80f107ea283c62b81d713ed03c6a40899311ea245453d835f25120eac0e789f718ae283a074c0e901e203540398109021f29d40eb81cf13e2315c504410981661d5406a835f00ea208c378853881e303540398a5503ae073c4f08c5713f903a606a83f7016601d431c973700e6217441187af01e2299407481ea81e30d7c21a8395122a4a244798659013e23243b5863303de583a074c35f135626bc4c588f5122a106c532839903b6198c4f089bb0f2203c40ab40b380ea0354b9b807310a621744118ad915c21bc41fb80e914ce02cc53b87af2bf22452059c0d52e6e01cc42e80e910a62b8403a8ad90de2123c24b86390e12208c21a843300460bf43db810904e202cc527810f0e961dac04f8c431595043e21887851ce23a0455b844505260a540608dde82131edc17e8a6706a60fdc4118497086a10cc0c18a3d083623cc47788c9134a47dc4068acb0e4a1dac185874b03de39541eb863481d35cdc039885310ba2b8403a8ad90de2035424784970c721c244118029086a10cc21882fb0ede03a453b87b707921d2c3c2833b1d022adcb058445051e2a6417789a7043d03a61fb87af101a26bc47a810906ba274c97781ba80eb5cdc039885310ba208c0748ad915c22b4c137865904ae01d2084c41b0732076c4f992ef13a501d6b9b807310ba03a45698783086a10cc03a8a6705f61dbc3a54075ae6e01cc42e80e915a61e0c06a8ad910a62b84411843508660c0c0848a7705fa1f743f2874b0ed62b2c03a82710306319451e407581d25cdc039885d15a6214c0148497091e1c3c03a82ec82130fdc21a8431122a1ebc47789a52c022034c498a4e81d30354b9b807310a6208c21a843101d22b4456e826f07ee19640878a652902261c4c4899311ba269446388f50412042417e833f14ea195c3d79614821301ccb9b8a6510a61e0c56e80d5092e10d4219848f0e961dac56491f71476087453a82710e1e01d4084420981aa01cc41187b7122a29d2087c0732e6e214c137865901aa2b741fb878306be208c21a843305f61dbc3a587b70fb629d4087899311ea041a087c7910ea649b4553410788360e640ed89f125de2742074c0d52e6e01cc42988230452091411680e9020e043c5358a1507ee08245309619130e075c0e789a513c227f41098c570f5e2952104c48f048d043e08380d510461d541af84350862042411b9200821300a417640e9ae6e01cc42980d51046092c4c389a50f061dbc21a843305f61d2c3db80e90f4e10c40eb81db039e042497789d711ce2034c4989b882131e9c4fb89b713b2239c1b5810f247a277a05cc0b9021226da0fac02900e6082497781f4849701cc3c1876f086a10cc17d874b0fb603541af8823091e62fc3c8875324da2a8c123c68d09a108b611480d52e6e01cc42988230459091611480d52e6e01cc429882304de08b656b83f7045a298c0eb81db13de4bbc4e7422d86be4a241d5839513de29cc62b81cf140d08a6b9b807310a6) (q (ReplayFast.packedGroup 6 0xa2c2eb468f890216e233fd34f1c664c7233dc17902e63baa2e3c1a90b8d19e605687008ce31f0c337c6b928a100a60948028873b53e4381839c85e71f24179466d92ca225ca23432f852658ac197814b03d5041e0b98107047919ae156922b014a01240cd44bf8d7212fa334d35f20d1199eabf849929f90736062803f0aaa058421a8d25275e073494c4495862e125212cc49d0d720a8412c86e70c121f0c8b584408ccb1f4424e861929221994480848b2d55199624e950f2921198e23093988807100c2038dec84a3011c128808681fb50a463780fc8cc3581c80a465fa4c6501c938925d289d19763c586131a99196e24f95731a491916bb786311a9d18d68f7902c8c5f119c971462b8aaa153c8994621850614e230dd3cd2b81181e487888d22b909860c382608bff51c4a1981148bf30004c6c45f789da31f21b9c46d06e5175e01b97568b9b5a4472c45c3831a158c2e1422984524c322e3c1a51d9d170e986946f2cb25a9a114c563009a061ca37822884c34a1ca378261038514962928bea8b67127427692f508c24f3a219c17f086516b623098b68b4b13b4a4889390b2d16868f7901c8b3f3be40928f5e8b3b51a4af844fda5a213f4081453d8a1e2ccc698853d1a151666381845c8b2f153c25185db0fa2160a2c2c129319913f694980fa845b13f427d822c80230044be3453fab6e083226ec8231a7e5bdc965853f09b916060c28bcc8aff1ee440c87bb02ad15f69c98ebc89cb0aac272457b90f6349a2b3c17d272a49440a943cb8ac605a205bc3cb016d126e670849b0ace212441b8d5a8acf126c6708ce7105e338a260cb7b098221144198be887eb2f841fa8ba88acb566c37145578d720c8229fc81f10320cd4397879e8a4312447984153893a054a1b9c4a306e50d762f4835c8173196405c40ed894603b204fc55d013d042e389810a804720f401144e5b026148219ec09706790bf617e84e489ff497427f44eb893213aa26bc4a109ad0dae251836a8a2b11a428a4263867e098a29dc3c331bd14e624e8b668a5f187c3834529807e2e12293c6ed176508562d482148a43064c5f940e18946038228bc46f0fa50cf6215833c8a2b00c460f42cb894a1cb2131c34905950866a03922f04c60862283c7310e7e1ff2272c7bf09ca1d2a282d0070196466a27fc97b24e2086227cc4f92126068c89644f98352069482a44f78aca322a277c035007e00ec75944eb8f7e52ba26ecbf109ba35044238cde89bb210441f883919b9105620a80b289af00ecb46449b99c24a3c69d883119b50e2624d838889832f3c4168bd08937126c33e972289372f843398bd6892f2b945ab853d16c10af667282bd1aba0f3441c8cea892b032402690870205123e30a8434890b05cc21a445982fe10d2229c8df016111462368398886b127421a43ef87de0d3a222c045005510de2f581a32e1510d6692893902a510ce27a8c8c886311b40a34201856e0df41004429a6f200aa210c2ab2f69106e02a81a9243910461428146874717a41d1440989ea00fc18743fd98d60e0440e84a887f313bc27588ec828f1854250814687ef3ac40658ed487eb20c45f2424d849a0b6447b88a3240e4c621f9c2852d1d0fbe022974a879715b4aa043998bd20e62126c6b311460a7c010824c8793118406843c5854258e400d8328823b0474291426d84da26721dec69116610ecec459506875731acc54856f0e6618ca1cfc817102217d21ced8a902ad0e6e3d888530ff900ae064802a873313b41874395833a040a1c8c60504a90e265ba8b710cde2dda1c2d8a90ca50e061a192b51b25079e15181e686ff05dc0b7911286ef06840d1930d1f890dce276861108710dc67ce81ab1f550dbe3e68f3486d71554b844369a23a241a17ac6b705e90d8e0b085550255035606a8c2e86c3138428e435d89e22cba1adc78d0f1225f21acc56303d50d5e85594671eb10d567b0946721650cb619690d486a73be4a7e8f34868f41bca338f1c845308a40e14345860e3cd2197d8c317890cb687690eb0412439a160d5cf05810ca635c95e302010c6e8fe8ed286233c5c3098f4486173fbc0cd42fb85421ae4916899a85f3001421e42f7a6be3b8a078c4c501e10bd62b3815685e71f4479c42e184ba0b76b6085fe857f1f445c182be85af1acc9f442d1a8fe3cf2166c34306190b060e58dda83ff08fcbce4011802207fa15fc7d1261d0a763bd877d088d0a6618384f1024a036a13ec17905f109be01e987a84b31ae491c4257806a010478d424d85b209ea125c17902c23c02123c2a326f509161688ba505d909061c4827c803b007463b423b803a4ffa11bc01d186108b600e8bde84570074b194229803a4eca113c01d0821087e00e8420823b007408e407f803a01fa10ec01d0da9084e00e822a841b00742294209803a50f20fbc01d0b8d07d600e94d081d7007407541f3803a563a0f5c01d263d072e00e9232837700743d94183803a52520b6c01d285905a600e924882af007424d40e7803a039a015c01d0055054e27a8584821f09a4bd3410b85a6132405a88a3004254c435f828100c647cc9a2839105da1ef40d98fe71855042645180212f16618a083c9371126036a082c29d30c5040635c899a81f30074be840f38f065dc2078c813095103b60c0936881d31c2c61984c10c09) (ReplayFast.packedGroup 6 0x4947ca86ed08ce3e2c30a84f3087e23e447f8905112a4bcc3a99427022a002c2ae84b90bde14247c297c726d6173cb948f8880230044022801d08f658141359221011e017c097838e803b1bb403f801d03863fcc393849f00ea405200ec6ed00fe36d419284e500390c967f8842b1f9e401c30a8699096a402411686ab093e1c5492681932e4a240447c8fbb12c65a0c36990050f8617bc61f407f808a01fa13ad84d23f508b68038fcf1fe21a648048fe1008207fe1439796838707fc03ad76d003b464c0228295281e1ae43378c6b0fe201d4b3b82c504ea4d2c00e81c283ff01f43188685232607fc64e9725045a0ddc81690271f8a1564192422d8e6a1b5c11641ff852207fa116c49f032601541e093c90e6a375411643c1832636a433c822d8aba12e42f783c1265e08b2342c05523261a141bb8ffb205a3f64813837127911a168c986310d0a327439a86790daf17cc36b4735893e01542d693c920491b5e0db8fd50e2a178c69a468580aa3f347ef8ff91fee615414381a9064a120436b44cf9ff2119c2674683921a21bc9bb4679836e3f5433c8fdc899f1a0c7ff40118dda00441bcc47b2c0a09ac047979b042b0c341bc838e8023004410a440788ce570210ac2152c0a400210ad0130dda110c20391930d42503c337874d20224064ad787f10429101e02a8fd1202640547f9849f27910dc62408324802312d40088be3080e1a1425b963d08ee18c426785092af617649688d79037a1cd464e873f08da30141b881a3093e451239fcfad204a22947e14371980a5b8c1b847359f463fdc4528fb88d0b2f8c14890071f9e3e946da90090c263fc434c918f093e619c4808fbb12c65ec4066440780aa110c14881ff08c21c7424f861b249a4f2447c8fad110e619c2038fc283ff3f347fc8ffb2a7a18f423395c10e2a18bc4868683056e21bc7ff81ff0d09004637680110e6a464c3508295281e5814802900d24ba0c74a0d90071f9e3e947f0878b10120c1c65f47358ab6581464e900720123f3c7d28fe12f7a4ccc38a86ab0e7d156eb028ff080231bb422180110ab61c748c986a1052a503c35c866f063a506cad787f100ea59dc31982c50e8a500c28181690e6a1d447d69025206213cc4048cbb060e3fa23a8c4610ea23eac33c8fb28e6b5e8c0db471d88c232748168faf0e6a3f622adc46100aa110c24f861b2792374c6e7855b1fd1186e30d81b68023110c376801123261a8414a940f063a56bc7fc8ff72ce63ffa008cff91ff661547ef8fcd1f46119cae08287024a241c44888ad00210fbe812862f204d0b962228baf26f10b0e0f2828f2d5a0b9416282c307dd0b960f2828f05c9156e14386190d5610ac25a809500aa11842d6924d2f22240447c87cf0f8e258c443890511ae5464874850d0c82510448b80af0346156a347c2870e39101eae896412b550fa6404884d136626c447d89190d1e4f9a066c387031a5744ad58d7907d60fa420382c3019a4bfa3c1cf651e3a3d3479f85ad1ed11db69ad8c3f0eda4a542e74781893e01923bec03f09e6031494c843e8ef33914021826b0ef24882194c2ad2456029400d818b06511dee2bf96f48ef3023c3bbc05f00ba5cf418647758ee23afc7f9846520011dc63b8846908de3fc23b8cebd08c23aea3b7cffb08c240223b4cfcd08c23f3a0e8c55903a1174624f95008b9f173c2e8476789e61d8606281650ec2620a277cebf1d663af47618ebb1d8e13cca8384ef2e911d86a19896c8ebb186414396bc8eb70224adb80e68eb33b142378ff88eaf1d5c23684711d7d1d5e7f984731d751a66bde8ff089bb202426e461b9f9e186c7cf44fb89fe0ede38c938680ff0184ad984772c7a0bc431b957b09864b4403f4065896a1784032409fa6b613ec04f43b5876a0edc34c45cf99fa173a33cc46700aa4bcc4858945121a25bc31e84b50e32202433c967e8eab0a9c95d4751807e13cc3a9890711f610fc304861527b60a9c3a84753ab8250c47c947519faa3e1c97a890711f654e421f474d8dda4044350940f052a4064638831d2ce51cee8e28f91203a3ea480f900f2006614439d473f850e4dc239dc03f2e92570239ad5c1008213ccc4242bb8e5e1bf425687150c7a1aac37d83ff093e4f2402a805905751cbe308849f12cd186e30d93ec8d073e2c7fc95c10c7a1e2c486886f0d061824ada98548e5b56dc222472980824f9c21d901309da4072393cfd12002404c6ca901683cf06140f3472585524dea391cf8503ca08a20e1c1c3261901962ac80648e43153c242470d850e13d40bf86648907493421c870d1fa50f7e1ef84831fbd1c760928010839b13d40e6471389e25f7a241c28709051c3e27685448e1b13b47e84495830a1252383c7c90e211c167f081711f491c060c981e68deb41a4a9d907a8de73fd48108f911b2a400a1fcc3f913550e0e14883832c55041e2788307024a041a378d0590f164192377c637285e4f7236fc56902ad1b66094812322151b560ae8bf68d9f613c7d384f5201d1b0e48c86c28d9b058475a4065812a1aaca048064829f54c40a742e5ae3630e4a7282e4874b0e9475c46c38a9e1bbca32424b84963cbc0af8f088d63500401092248d431fac337469d81963b1234dc1570abe140c398877127f51a66279812706450cf6873833d22351a4e2ac921c8baf)))) (q (q (ReplayFast.packedGroup 6 0x1c543098c9f050e02f47948f01043a3baa0c5c1b71c8a0a4c052818b017a3bfc7748f17043b068c236947a80cb02f478d401180223e4405c821d00ca02f48c38ec080cb00447c880b9043a4f1480786ed203a019480d81a9044e400c25b80bd1d82011c15cc4772c7a14fcad942278c0e101a032c0111f2202e410e8219054e407480786ed008e0974b3180652e6a5fe4304865f04a9087600880b91b82403c7c88dc50dda087412f8ff5017a3b040239663244611ec91082772006594426a805f00ba406c28784612f8a17d493e830d03523004176879b044d09de12f80472cc6488c23d92212ca2135402f85f1061a58c43cc9642843b00447c8821900223fd405c825d2cc60b7439d40b980223f4c8078f91017209dc10e901b03523fd402080bd1d8211ec13596052c6e135404790030926015497a8461243a5e644838481281509de008900f1f221bb480e8277203606a410c960520060dc43794277a03a403c7fa861504320196b0297352006408c38c878b00c902e60088fd31f22407c05c821d04ee11d405e8ec104d658f463f808f0226147c02287332e7a5d0a13bd01b201e400c2d68ff4843b086425c9636817302e410cc0bd1d8102e67e9901f203a184c38a900f0172400c23b8ff50c6211b467d40b99b7e370c23380751fe901962338683080d004600880650dda0a9c10c8065054e02e47c786ed1f2a464c7c986a11f360c7427d40b980ca1bb415380b90433097c313951b09b66014bf682190d6a314c34f8475043902e68c9806501721a8419282a7017a3b0c76286ed063a13fc1db8eca843b14d4bb1865680cb01947cb86ab01723ac47c786ed23263e4c258821d1f1611bc24f82771f1a12dc23a964b1f361c5c3bd427788560f9210ec06523263e4c7cb86ab01723ac47c781291f2a11cc38a821d1f1a12dc7c5842b093e4dcc3089257120223e447f89632e2e24b4bb98f850f86096c7c184f3076a04fc7c495d71f35087675897e31f1504fe2f68e0080cb02e4192821d2cc202f410e9193096e02e47638ec503863b0c75d849f0eae06a42f1842b027e096c0de8eb500ca3b2c2f98c1084b7158c114827728b504fe75d842b0bc63b1c308849f0d56359c6b184b5012a3acc12d812509e65b3c48088f911fe244c2d8850b0a2225bc09f892d0df61bfc2a5863b0c7e0ae41ad422580da36ba10ec0b9064a087405c9193044a1dd415d81e52efa08a405e8ec31d72034475a42bb8eea13ba12dcec71d663aec24f93ec843b02e419280b905760fa4abd85d32a6e12d410e82b707de06a4057888b12121d4c112c0bd1d79087620285f32af60a3c05c929b0d821bb432781e5051e0aec2e984ef009a08a433f8225037a096c31e821d163a072460344ef817a13ba202c0b9057655ec2e9920d03ca1bb4ab7938f056e5c841f781a90bc6300c67b81bd0c7a55fc11481490e0a2eb21f7c3ef20090fa605c847c843b087409c43e59f26178c287847f2dca1c8c7c143c18be61fba1bbc1a906ed02e602386ed04ba598c1e083e9054e464c17782e92ff20f9462596f7056e161405c845f0b9e10147c68f932ce63e6a2e7d001202259cc80c45858096503a202c255080a40141db900c880b12d402a95c1121e223405781a920561c643c5852687d31bb410f83c1acc60974023847b2442594402f821481eb1a6423380f4843f01f412e8047051e079433f931d05de0ba439c8367043e10149d04225a0123fc48068fbb078240120b1d02d200e40947fc8fad019b127c23f401180221bb406682251f1e3ac409483e91f1a12dc2c284752af6592c7c98f9b1f162024237816310063e140de81a50afe30220b1ceb11f1e3e2c2378d9f1b363e0c099816316421ee434d4585844a03347c78eb107d23e3425b812923261a847c98f871d623e541218f8f0dda3e6c38c878b10120e3c946926318bd0fa623491931f26143c8c5890b125a25142c283c71f0a3e2c2798f83261a1a840d0967f1f35089619280bd04490dde0d18fc0844b033411296611d8a1d5c1129193096e0ddc9b58ec51d861bb476587190f1620241c7955124c6207c6ad43779d8a3adc8c98ec3035212dc25a8ebb0bc6076c9b58ecb0e321e2c1f44225817a54dc75b8ebd23263b0c3ba8ebb2822106c0208907090223ecaa340cd8dda08947c78f871d623e5c09491931f260ddc25b80cd08ea592c7cd871710120e3caa8881f1f1611bc68240cd844a3e1c7cb8f8f1d62464c7c986ab0066367c7ca84730c263e2c215849f2f2e495c1418287120223e47c489632e2e5dcc0668f8486ef3e4c7588f8f1f1a11a48c5890711f649347c54225844a59841bb43c188561e021c7c57f16910dde8c980bd1d8a35a47638eb71d86184c3558ebb0eae10ac020849f2f2e49341418287120223e41d289632e2e5dcc75a80cd8f860332112c3252326089405e8ec71d7a3aec2d68ec2864b02f475f42bb85763af42399006857711a42338ec4844b02f475b41c39d8a1c54763401d8902106a008c6ed00fa00446cf801d08f65814135808f042a0d2419b8343026100767c38f8f1f2a58147c68467003a3e0c7c580410c2a464c7c98753120e242c47d8945087e0f1c2748f8500f3158c13040758c2a010431e84ad0d56127c38a872f05761bf49e489590df623041ff822500ae01e200ec03d1f1e) (q (ReplayFast.packedGroup 6 0x47ea0d3cfbb29fa08b2061c0a9017217a4070849d09da15c428080c31d663b143438133024a2384a438b2511fe3b0c49685f11bde3b2a061c0a9017217a424e84ed0ae20f7c362960501ea186c394804111f223fc4828895115624b4927842930663eb46e98dcf200e0c3c055812528be036c14c835d21d2154c2a880c3060a0c2401186430c82077c39581a711b510a627684071f4a0494a438def0c765cd480643df87be1c74b02900887bf02a405c85710a0217a431884ed193a343c24e842b096a025435583df306606dc7d694ad024a40940fc85f120610f7e64e86310a02173a07bc4ed2ede1f442cf98a708da06da070c0e124f603dc75d82251b620b0e12e804d051e0794b6082c3175e5ab421440e181ee1bb428a85711c8a038475d82251b62011423d826b244231fc26a839580be0c3411bc99d30a601141dc82c52bd20bb4c51860108060e52070c0f71c8a145475d8e451ff236c41128fcd0bd20384b028295281e19bc7f880f50ed6101c1d196770c66241c7fb837d0e8a227c25c82372b2615a47dc40e1808a39147fc8db1044a1bb47fd83df1fe20184b1e95b304ea0bc431b851b23da00acb1d8fb901c23f7a1efcff91ff61c542b880a907be18bc2678291084a2f2a312c16103465f344b240e18c261c5407043b98772267207bc0f70c4a49ec75d86ed008e0974b31862b0e4b11ec91087772ca118ae93d85711f460494b3198510e491896054927b002103de05485150ae218ac09985011d763bb42f484f1024a05cc4e18b2515ce03dc594872f314a0ab4915801b1dda35f478b86b9281e19bc33c827f0c4a3d041e78c57064e06a40ff8f288e5f12d404a86ab09461c5ca568f490be23d0207bc0a91e860c441568b0716521c647a497351e8206a45798bdb037a05240c48b151e525dac07b43119e8618c41888b268e4f17a47bb81071e6518aea3f85710a0261440408fa3024a18acb028ff10e4a11ecb1b826b09aa12e4047869d1fee5f14155850f033e2eda392cff11ff203d420383a312163fdc49697351bde3ffa315cfa3024a17a47e6857130a214047fd84a3020e07e47ef8fff084a18ac135985c8c573fec7e686311ff254f42e741f982e61aac38b87c931aa24ec49b896311265e3436981f901b51456054801107ca51fc79f433dae5e1aac27684b5067a1864a4885191202240c2aa968b0c56258c04890df0a2a4b84386823f22921c946ed4723808e099413ac47700c258f4ad982f104ea0222389c6b91ad51c1614197908d3f1ae40c186df0d3d02de14f80b68de700c4a544519893e146233cd8170cf11206c0b84808de301043ae429982fe0a62332c4a30e25167e1438664805300a42cf465f808e197a377c4ab2e991b5e2aa8e4283e712ec0f944fba4c613ea34fc29b30f1198e24e86628a431264290410bb046042a131c33704c5095630482548d3b12ecbc042bf89460afa053c4ab014d14be29786e48d3712eca21452989ea14a234cc4ed093a10ac48988d70c2223e4a82869c8d0f1d5c3ac46858aea3442293c7190a4d146621584b5012a1aac28c46838d72503c14a86ee8cff5cf4ba38cd48cf312e4a0786b903060f8496946578ad205a231fd59709a5175e3e4865d0c26580c6a7458d8a9e3aec020858c8b633aec761842b09da175a1efc055080e16c44838ffb12ba184c38a83de8b673fe407a8505204a01042d9463ba00a3fdc303c0550b61175e2a789128b9f1c5468b45b1893a4f222c6c4ed0ce231f22c3c49d0a4914fe287890b125a56fa100c4a530bd050e4439213015e08040a14519abbe524200ac095018a00549dc44818d720a54b12942f273902ae2c684810b0d005605580148a231c643c58686842b0114910826b08f6581402f8215011d142e2c7816889f725ecb1480fe871f1c5c404838e89df11840654473894e175a202c46d01810fbe14595e082bf00441f2947d06e2062c93c91712cc2464c4d080bd1e0e3bc47a58f5b02be031444482b724620a4cb8d8bfb04f10f96008947d03160dc493c81332cc2464c8b883e4876f0ed44d480bd1e2e3ba401f83b687cb0a4c91382fb014a00b40ac83e5017a0fa409283ef1e523cd41948f0087df0c1c1f784f301b6225447f918f1e1e1d847b843ef837a3d1427c828715d50fa67738eed1dd63bbc1e48ef487cb0ed44d480bd076f3c5c7748f1f0ece3bfa1dac129024a3ba21b8c18b0dda0d6e8c0847b0ef10ca68c792970229062e93d818a8637127cb7042dd88da11cc76a42bb82520494766421d808204940b8830709e610fc94b80da83170ca40c541ff824a0c1c576418b831651fc15d9171043a3b6484790b120fe42bc019847103fd0876a3f8b7f22e251f4722821d1dbe4254842905f209204a423782dc843b51fc15d863116fe45c4722813328fa0874094824308e62c0c58d95a52b2e2c449b586f524de2d043c586f11e72413c16ec15f0ef90876770831b1daa0a1c10e42bba8fe06dc8368ed11c8a04a4239903b22e226a40b88b7f20d251f43be9050843b1c54020846d0a31062ea3f91710c62062c032821d017a3d7210ec9a1044e0a4c10e4227817a3d7a10ec7150c260a1c64f418ba8fa45c47228133031618c47228293043a089c05e8f76844f02f47a18ef71e665dbc09282871615087611380bd1e1e3d1410e8ef8844f) (ReplayFast.packedGroup 6 0x17a405e8eed1e2e3d2479d812502e613c4083803d0f9210b45738b2d01563ca41f18933126e24f40c48b072426224c00a8f0286eb02ec22441e78ad25a9c641837503cd112605e8eba885302ec10c440789461f441bc83b31e550f9677783a31de90ed677b8727036d0e566f793a331a90de63e887c902850d161d18ebc867b376c1d18fe0861702f47b5430980460c1605e8ec8823f596c08f42e1817a3c2a166c6d9024a3bea15fc449121624b42a4404990f201248c084b708ee01843ad4299896e11dc030872c8087010c185887885231274215946b26750a360d496e884f312e436f425583ca516c0c386290451008e05d80228483097c1538627304a546c62993db2f3e133211bc06d1af508b6b968f3e843f0a441c394fd030a1264a45827f00360a4406494fd2b2a0e2c0c28387093215ac16291ff272e09fc1a694a2842b0a44120408da42202320e3ce212d5d070e23d84d504d601f4022899d046e0bc416641c1af36023a08fc21506f1038613f870304f1030e12e80c305c102b62b5856d2b3652f2011c0bd0045022e0938517160d00ae2f88ffe8047008c01586bb004600ac04580e1015249ec0088687052e3ad42f4927b281e56743378609060a3ae2015c0ad004649ec0458d69015200442f480e1093a13b403684b51d8e1aac3128eb5023e097c0e08771009a0a3c0f2931d00562ebcbaf41c18046047c93d808b015200440708ec7015a097c02685e92efa4d3c75c860902f21f44c53411f804649ec04584b5015200442f480e109da127476386ab0c4a3ad4056809503861a1c76286990c220dcc2d8890111fe258c92792e1057e1b4c7658eb90af217c42c040ad811602a4011927b002217a4070849d09da15c40f784b5012a14040998eb3024a05cc573819f07260a8c58380ad1d8e0a34c03853911762ca43438ec50aa6268c38883230e3254aa056c0e10152008c93d801109da17a404581330ae214047598125164a05cc24e842b096a025435594ad1d8617c476587171651022e054802324f600442f480e12cc602b404591872f7a09742b8806d2b6a0b0cb60866f0c122d943e198a6811702b4011825d01c201b404580c388f64fdc16140ad8046598c12e804701c202a493d8011093a13b437680ad2f7a022c14b82a72ff20bbc0e397670b0a197c12a8309087102b6b31825d008e1c92045c21f004500a60b98125007e17a424e84ed08c2198c388832311fe1f243e8892d03820d72011c0e10dda00a432c808b2cc20d6c05684ed0bd2008c156922b014a00b40ac825880473914061811f1df2008c2308f52823f17a424e84ed0ae2391425a86ab29221464312890111fe153c4b1924f017208f406782a9014a062419e97351e25033ec5896ca818715c428084ed02663ba41da8f231e322ca42c3871705323c7a05cc61925c102b60458e450dda00a41ad81332cc2038405483e51de65cb478e8501024a13ccc338b291e1202b415680a503123cbca9c821c815b3da43c187172e6a3db2045c02901c202a405c85e909da030c0458eb70082033c763822d1d7235a403680ad0d9a047a116c0e10052030c04580a9017217a42768eb7019e3b1c0208179023f35a424e84ed0cf2503c7618609274e24e422040cf893a12d435594910a32189447f854d1d6a493c11e822c811702a405c857100da1bb423d826b008a135463f93f7072a022a061c0e1015202e424e84ed0ae217a4014865900da10ac25a80950a02030c75b8d691d6604cc0928173164a2b9c0cf8199023e3b1c01182ab0ee214e425b854d0a9e055c76186b7019e4b4c584411f82e6049425a80950d5607e4a568ecb0be23b0a061c47b04d6135404780c32c0a58dc14a869c818709ac23d808f023e135405480b909da17a432c80c3080e3ebc01181730ede58f40898b972e7a0bbc353860905220d145ea440784d611ecc29808f2ed2135424e84b50d561864a4885190c4a240447f854f12c6493c970823d0286069cbae83b130b9069e7e085f11f91050eb7e8f38818702a405c85710a021274276842b096a02547cf8fd902e61aaca568fd50be23f7438b87c91a424ba4ba340b7a426569c0a140ad830a02da011c173024a010424e84ed0bd212d421d84090e220c8c48088ff0916154c183896f115624b41ae80232846209441c81df015a1bfa014c0e1018639140d384ed28fe00a4156922b014a00b40ac85e904b10a66b9a8f26805304cc2b8850109da18c41ef80291dee3ddc0928298805304cc30a8b270b9e00a21efc631076a3c8c14cd76f164d069e0618e4501c202a41f2850128fe04cc7798f671e3a0494279846d0c2a0874c338b271e5e3c24bf886308187038405480b909da12742f480c3034e3adc762868727ce0a5c47c8eb5120a101c75e82990b1a12fc76142999d8e14642d7854d045b53f475c41a7815202e40d3960501ea0a5c14c81b70b6608b47e14299815202e40d3960501ea0a5c24e829927ce1854184c8f9120a101c7dd80f50bd2503c198866f1fc20c163e18179314d0a6605480b91f6a3f3c1d18fd5045b12e432b41a7815202e42f484ed034e06dc8168519292215342aa88ff1f86493c11e94fd1fd1069e64e8631008a02a405c849d09da15c4376846d052e10e447c8905080e08b48048fcf0a3215340d3422d88ee56cc1788cef3142))) (q (ReplayFast.packedGroup 6 0x176438d878b095e106c2878559057e3ee40e9818709f62f82101c375002a02ec054811f09763fe49b5919309a658147d180f51ffe3fdc2ec8ca11fe204943c584b30387143c15f41af817a3b0c75e8eb5019f156420d408989760d62015c0bd1d85005600a80bb004600ac04480cf28fe4082067c02b28fe00ac06796052005033e80f802b019e596c80e935f0c2212ec1d082190905038e16486bf2ea2181492c40cf88c211b42d09002811302ec00a802b28fe02ec00a802b004602a40449033019e011407b82971f8e038c81483a3201631fc14c40f788c211b48058c7f205d038e6ef903309da17a4071902f06e623fc927823d043e3fb2071c2770385033e011849d0bd23ec406790290a9e1494242900b0c32598c7ed40cf9f62033c22f846108da402c81796632c7a09acc328fdb0b7a614c2e283292f4a3f1a067c5e90e224f943e187d10f9223fc7f69037125a17c421288690f0e0d72044c015017601b406784ed0056596c044902d08da038c81381a907464024b3184772c7a18c464e84d519de138c60240e3acb640b423682971f8a376425d84ed093a17a44c09605206a402433080f71e6a05e413e84190f9a24ec49998a7125e2414071884e81ef15a40648045030a125464184fb28de53843188c9d035e4de469b80c701aa1af2044c02b2cb6011407b826f08be11b407a90252cc656cc03082f10406022413385a5025a48241c18fe884df03dc015965b008a13b42f4826f051a069c1b988ff249e08f419e84252e890a36b3184772c7a0184bb7863119de4a4c044426f897613b42fa84d508ee069c1b988ff249e09bc802841f2019069e05490250746141207bc02b2cb612ec4c096052f7a13b42f481a701ee0dcc47f892d249e08f41468f3881ef17a47f4817926be03da0d3c29709da02a40d3837311fe24b4927826f201a0a366f781d331a909be1b9821991f2241457441a7843e3f0a067c015093a02ec01580cf034e3ebc8138173007e14942a784510c6a40220d3c0cf0176005401581a708be118423684d50bea09bc22f84d508da12ec2f482192f7a09ac164934505da25fc9414219acc647bcbb787212049069e0d38fab074658147d241a7852e17a4a4387111f821f446918dda819f02ec00a802b019e3ebc0d3876f08da18d20d3c49d0bd25b8c9f2850911f223fcb1e8905125a4024874835d0c721e1c0d38661130240d20d3c47b0d49033e2d480150a0213b42f480cf033e0fb45dc85f106f21ffc5e040cf8176005401580cf08be118423684d50be2069c10c826f9f4a47bc7d6421988da13b40b9803f31aa24dc44988fd231e3494304820305462fd2101c76923de06da0d3d00d23de40c2067c5a9002a140427685e901760a5c691861d1f3a06643888bb90f92069a015c02b0432033c011830a819f391493d921b08be02f47b48ef31e3a619c30c8f09043a573c797402b804602f4015826f040639140998023017a09bc25d921b09a6117c2fa829710460a34ae7867b019e3be4a438f70819f02f414b828d2b9e49ec28084ed0bd20d14b3080f707be0ed477580cf091d0d1605e85e907ca101c388428d9dce521c785426f89da3df493d8e451e4a04cc2808efb059a1c3419481731e6e3c440c48ae68407391426285a9017a17a490d898109a6117c14b82031df23c3c7bf87112b9e0dba101d27b0bd2079cae7867b06f21c44c5386191dd1079e77387071e2500ae05e8023012a02a47638ec900563b0c25981e704065cfc3438ec5052e0dcc75a88ff249e087cac283a484071dc41a241e78a9e13b424e85e9085604cc2808eb3024a05cc2428b290d8e52b2015c0bd00463b2476384ed0bd200ac13786871d8a0a5c1b98eb511fe080c9278eb7047a079c1d2426f817a008c764973f017a008c76485e90ee20a5c75a820326be3ada101cec70b5e348c1d2402b89da17a409985011d66049459285f11d961f2439e8710802b02ec00a802b28fe3fd2015c015017600aca3f8ffa8057005403e80bb005503a623383a2810313c40b98125072900aea3f80231b623ff41d9845f00560114b2d80f52cc656ccb1e806105e20f3432584c304ce260409680c708b6083440a80e88057117c25185e901026144137802b01ea3fdcb1e81a909664f4428489331232080a137d8510102008c7fe84a323de3fc41378ff7051a51dc9e8426f84d6614c04798510a02020426a97692ada3ffcc6a893711264d7c7d185e91f9a041c1378fdf1f725d740d785c9076219fa1d9c0231ffa12ec1d9965b07c626047fb83a30ab50f8e7fc8fff0f921c6c3c583cd04ba197c6ac87ff03761fe43b59588879b3f343188ff907c63ffa1d9c4a30bd23e8c040850130a20f340158ff707663fc4b3184770c626154677402bb0a21404040802b04ba12fc2f88247033e2ee225fcff91ffe197c38d8d1e80573fe431898551a2e343c38d802a879b3e8c09298510a0202040118ffd08f609ac8f78b192ed213545d58cf130a63fc40cf819907465e947fb81af2c260ec42e4956d2e7a559c6668fff2e8e0f3200ac01501526292188c0bd1d8d005600a80bd1e7d00561ba927b1c8a04cc28084bf2436117c00a80bd1dda3d0409284f107460c44b308f3a897f008c224c0bd1e8d0056722927b13020054b308631017a3c5c7a48f4307c71c6c2eb40158a02) (q (ReplayFast.packedGroup 6 0x56ca19ec0a9005606f404f850117a6066400a86b330861fb414182b10dc61824197965b0266486c34b8497034606a41bb84f921be4b7489f432f8056027c00a84bb0d660cae1d5815685bf12a41c094d2813f464c00a84bb0d6600ac5f18197060a027c184921b2106055c11585210dc619248b142d598560b7c16a430988ea0caa04fc09f09765eb400a802b013e2f8c0cb830516d204cc18484bb0d66055c11585210b2a0cb6baa9156861319bc00a40cf8ac212ec35980cf0dc6164484140cf819e12a2182c2d70fd617cc15fc5a30b4e1f9c26f8502819f207429083432569027e00a84bb005602a405d965b23264dacb0280f506ee033c25d936b16d2464c0de80f52106486c3599685025e065c5b081570456074c29086e315f25e6c8b1402b813e523404f802b057e0c141848023017a547cb9a8f471df63dacae785d91f02098438887cd1e6d0c4688984ed21fd0c2601180bd1e8e3bec7b98f6b04c2521a182d47d013d0afe00a93f5013f00ac011809f01d1095605d830881d302ec182409f8056027c07484b709720954133c04501ef008c05d90211ffa40a480580f70745095607484b9096e027c01580bb004640847d88ffd2052161c80540e9802a027c011802b01764084b1b9605205e402c0748657205108f601180bb20423ec47fe98512c6e5814092823d093a00fc81780f511c2521447f9029125a5cd409f9036813f00ac054856306220e4c15f82670192061c986804528de12e404f8bdb2cb20d3412a941e84cf12dc25c801d804602ec7d88ffd2052402c08f8267003a1492188c02b002a0afc2498023061702ecb428fec857f158c111c1690029075601180bb1f623ff4b1b96052326088c133900b003a40a2015c02b09760cba0d3c5e907321024020832c815f4fd400a402b834e005435984bb02ae153410482bf015e075405d802a83ab005410486b30976055c2a681a7057e158c05d8015015e05e47fb84ed093a4cec49b88fd1fee596c0ea872908723f543049218815f05e42f484bb035212cc05e80bb06163aec99d8933110e24642dc880509a20b5422f82b707320004057430b82f20c2cb2d96051ff203a47f8430b896606a42f484bb0d66127499d8933126e241448c88fd25ea16e4402965b2c0a12a480380f524324f9c7e742bf802a082435984bb02ae15342b1842909765814268845f01760afa0d3c30b291a069c1858345002a1acc25d81570ad615b410480a9030a522c35984bb22de0f5c1558b090a4253543b59496834f005435984bb02ae158c2a68209034d0c2e00a86b30976055c2a6830b06220cf4ae7921b055a48ac052845f005a056405e83991e510cf635984bb02ae158cae798ae86230c2c19e8310868b02f405d8eb8867b005435984bb02ae17a42a684bb064702ec05e84d11d663aec22f817308110c4618580150d6612ec0ab8563315e005435984bb02ae158c1048133002a12ec359850107ae0aac2fa852124761334346847d16d25d52185c0150d6612ec0ab85630a9a08249fa81a6859b17d484141a7802a12ec35980bb2cb65814268908308be17d415f81a707ae376c0748fe0857f406c20d9002813f061c4cf948b013d0a3623b93ba84fb09f40b081771f8d09f6755902084df13c427991b2847b0dfc0b990208407068c0d4914683ff0de41b741d5a04a11b47fb40c795ea2ff40ea8b5a802b00548c98203018e008c0ff947f089107fe10180c7002a008c054823d24f639148b8947d059a04cc0de83b704c207fc05e8f7c84c311bc2368f552cc23de20ffc6191c8a49ec01181ff2cc218c405e8af703463c4211ec02324f621e493c9171291205641ad960504ce08f488b9867229508f60118267093e5dbc11e826084cf118423691d084c3008c88191150b5a43b211ec12509e61df41919129060e447a101c0c7002a02ec01190332326080a111c4f3024a047c9b5902f206e11b410cd27711c1080e0118ffd004640a4054849f017a3b2408f902f08da18441018fb100fe402c20d95070a9a15644838fc711f65ae41304203804602f476485e30a4a5b8c06c900a818f21c406341ff8c32493448088ff115e225405e83e930ce1a3c78040c7802a464c063801503fe02ec0548089037a080cb308771035d080e18883770ba6080c0968162840712ec9b54163817a3b2a096c78b0405031e00a84bb02c607fc05d80a9023e4dac90d91932c0a117c1ac81bd06ee031c067812f025a080c79a9027201203447e242038c221c6c60e925d182904b67e18b6d025a4092097d3550f163f0c5b6812d81a21412067d02b201a033c7e440c780de01b40c984fb040632743188c1516ba305c0e981d715ee2ffc096812f010a2fbc33e8dd517de107460a80c7069e0ba41118b9907b23062101c25d0e01058e0ff8015017612ec10c811f26d6486c8c984d32c0a117c2ec8163040608f47d58fa5019e3e7211ec12530ce08f43088fc4847b00fc279843f11fe24b409f85452056143c806421983fe005405d8203232602f47618eb50bfe3aca101c089002907fe00a820324f2080ca3f80150406464c25d936b22e249ec054813328fa13e40de83b7017a3ca47a48eed1e8a1f2c20c812503fe2bec5778367259d080e00a80bb06ea080c054811f09763fec7fc936b09a258148c984d31ffe117c6508ff11fee) (ReplayFast.packedGroup 6 0x80e00a910483ab51fc00a8fa703aa005480790150d9e05ccb2d97bd27ca521c47f9011249e2604c6a901883ab005490d965b2326117ca3f8fa7007e005480a90132022127c308843d11f2484ca3880891f7906be04a855503461fa20d3c54f0865064611980151e7a064405481978e7a03020c8c8710466058e00a8ebe828724e4c6a412f89da135a089c4a9070202ca07fc48b01fd03b692880ec821b167c6ed40ff8f924caa07bc40517f103d625d864708ea1154384916927c503be02284772c7a0a340898b8a81d312ecb1b84bb0592581414a92590c0a589206bc5e7061d033e056823a815f1f2438d86d280570974b31804709761acc2699545054e4864653876b05de188c1cf928307a60e6c1ea9247042d008e43c819125ed00762b18156802b00747228015005602bc25c80232326134422f80cf01763ff2067c0bb00463f1c14b9020802b007472280ef015e008c07480cf0932124400a802b015e008cb0284d301fe17d4b4280d6819f007472280ce81df02bc01180ef01ed033e06780f5015e008c07bd65501d103d606780ef815e0954b02811f01fe17d2067c0cf1c8a0072067c0cf002a00ac00e80af004603a4022960501ee5814011968901af02ec7e38fed2052402c07a80d0819f007472280af004603a406b80150056007405780a9037a4d5c011820301521354269845f0926099cb4286a124ba033c2f68c13017604ba06bc01d1c8a035c01180af01d1035e00a93f5002a03bc9db80af2b5e008c015801509a2124c07f85f524ba5a1408686e10ed61f7c2cd80d729ca59da06bd68505d60bbc9e180d7075e0c2a086c0cf09a2124c373832118d6206415e82e3021a02ec81740ff815e007402285f301ed03be2658222819f02ec81b40afa106007472280cf0bde02bc015921b08be02ec05e84291d6a0a5c75d40cf802a0074c4780cf015e00ac90d845f017606ba067d73f2106033c0578015003a03bc2fa84bb0d6603fc11586e281ff17d425d80ff0b2607aa07fcb690bea12ec3598157045615842c7852129aa0b54325953f0ee603fcaa8881d057a02ec0b140ef815200ac0de80af002a008c2f982e126a6067425d86b302ae2d7c2f988230d8a1c7c4b98979131623d40a183ab0dc62d74430885d16a603bc5b0414389761acc0ab88232a8a0a9c275886110ba2d3c5a88b5316c20d7c1cb821a819f420c00a80cf17c617d2067c02b015e005435985f30fda610c37182b124360eaca0240afacb6420c00a80af019e26040cb81a709761acc1b781430dc5069eb1e93570b7a4e220cbc015019e581435984bb0556420c0a1923a819f0054057802b059a596c25d86b3069a0c8419586e2818f12ec35982df07fa0ac4a6a409f89761accb1b809e815f005425d86b32cb6464c04fd60526d6033c0ab401d8056027c00e8023017a3c447a38efb04c2619a00ec0af013e008c0748015005600740cc81970726027c01181d509260c2a00ec015286a027c01180e9002a027c00e80c7097208f2063c4b90aba031c2f7876c803b00ac04f8023015206f410181a704aa09bc25b801c84df075412a41a797a614045ab826f0621031e3f585f30b460afca55409f802a1acc25d809f02ae45bc01581a70aba0f84280832f03360ad4c2293d70266031cc0f852e818f535491d86b30976055c5b480c70e1249ec14fc76b0bfa18ca063c5bf018d069e00a86b30976027c0ab802b0646069c125819b056a611491d85f50a421a348ab424b8d6612ec14f8156834f005425d83232c6e04cc3598157060a14040d385f50a420c248ab869106c22cc20d3c0a9002a027c19184bb2c6e04cc1828501005606f435981570a9a611412581a70dc6108c1ac856f09c20cb45728b590a5a2d5a196c02b0152068c0d484f9227e437cb97803f0731069e00a809f064612ecb1b8133060a611412586b302ae15340d3832d22ae215c345424b89760c8cb1b802b04950cb630480a9002a0c8c25d963702660c14280802b037a1acc0ab854d034e125c8ab81a3035213e42ec913f1bb6116486f43058d6612ec0ab855f060a1484184851d065a08ac2ca83bd22ad0cb635986e30d1a486a191c0150d6612ec04f815700560c8c280832f03360ad4c22923b27ae53542fa8b690a420b7c099832c865f0054a1a809e849702f41254323802a1acc25d8157053e005404f802b07890a7e2c99082818f172c598409f802a027c063965b0679031e84180c7002a027c19140c7a106005404f80c713020cbc1a28015247612ec3599605053e0dbe28381f731190d1600a80c7013e1acc371832f067b420c191c4bb0d66055c2ec854d064610a2197c6b3210612ecb02814383ee12a2063c09f059a005406386b309b60cbc0998345067a208c054802b037a027c2808bd30332486c841845f10ba125c0d181a906ee13e486f911b07e6050a1acc4bb0d66619432388530e110d1606380150d661b8c197921b026602a401581bd013e14045e981990d2e0b8424b41a7802a189c054802b037a1404362802308be1a5c24b81a3035213e40d3913e865f596c063c02b013e140400a84bb0d660cbc1a280a9005606f45e9819902660b8424b8ae516ae2174b048537018d0b860d181a905c10d3625d86b3068b58148418853186e1c241c28156865f005435986e30aae0cba106d63d041a))))) (q (q (q (ReplayFast.packedGroup 6 0x3cf477884f5060e2c3c0ee825881df569418f836705dd025600a8155012a089c00a80b722ca1bb4025960506b6471c8d4860723c1025625a86ed016e012c00a809501de060cb02835b22b6454c16a81b68307005405b806481df1aac25184b50096005404a95cf13421f4407781830a9e0b8405e82d08307012c7228015220e1c348d240ef802a012c72280ef09725cd40c1910d21ee08bc3784183850e1f44251870d060e46b4be1975a82ab02dc0258015223244e472290db22562e2417285191202153c4b1913701725cd489e40ef82f205cc878404980924bda05bd27b00950186175895f24ad012e05d8015064a005405d8ff3002a02ec030901308f603bc808804b0086405c80a86ab094636f46dc842b0d0224cc13595852d4a3f8c1dc8fa680c3005405d80ef2022153c0258043202e40543558571017a3afc0aa8fd11fe6146405b86cf2002011403041558176005405e8ebf0096010c80b901501de40442a786ab03ca011c1069001016e3fca077c01501763fcc00a80bb038e3f4405d801503063e9c025901502aa36f46dc81ed0a9a15542b98fbd29fa0e347f185af08be02f475f80ef133a09acbde41ed8176005402590150086405c21584b50d56128c04a88d712b623e405c924d10d640620e3c0150176060c7d3804b1b72030c19241af89461554a35836282ab005405d81831f4e012c0219017202a1aac25181af20321c5c3e4815531aa24ec4b180b905d61b4c7e897f32025055600a80bb03063e9c0258043202e405435584a3096a06bc80c85eb0c4a3ef4064842b0f920254a58854d02b205e40aa83871fc506be00a80bb03063e9c0d7817902c23f8cba78fbc835f005405d81831f4e012c0219017202a06bc7e885190b3e15342aa8fe329fa3ef20d7c0150176060c7d3842b0096010c80b84b5202a1aac2518095035e3f8c3e897850aaa3ef419280bb002a36f413a41af8176005405e824704ba3afa0c1c42b017600540258043202e12d480a86ab094615c404a80d302e613d4280818311ae146447c89331fa234942c587d10da21b2c7f182a3190d060e00a80bb0306404c0258043202e40540d78717203217c4b2a8324835f005405d8183202615c406985010856012c0219017202a1aac25184b5035e13d401f81731b6e36ec0e390190f9263540a1865b1276117c304861912c63f44bc6828303cf020c12f94070d4d071e2a9855109ea034c2b885f11a222ef42ba819f0cb634841c983cf0c2e18341ed8cc111da33441f892e6830715c4069850109ea10ac05d80150096010c80b84b5202a1aac25180950e2a184432d8d250f9223e480c88d70be21a12080c6b907ad012e02580bb002a033e0219016816f10b425a8095093a523c648404b8cde060c3f68295009604040f6857126a61f643e1940f0ed61ae4c0b84b5017600546de8fbd0e9615540d180b707c224cc80881c72c5d012e33781830fda503c3b582950d72605c05d801504f236f44d0901102f2153c2ef804b04ae079c80084b7019e3fcc3ab8fd100822df212bd40f302e1ae414a866f0ed6060c3f68015134205e405d82792022153c2ef804b096a10b412b890719223fca12bc0bb002a025459a81c7893a3fca025c0bb002a36f402590130c3e59747f981c704ae1dd45be41838cde503c3b582950d721bb42b880bb002a40646de82f9202212e40c182790cf21ff47de9013318a59dc1e183cf02c21c6420783f485f302ec00a90190bd60a5437685710b52202418e85f5017a34fc75f87192caa404a137c6ab04dd0b86215949305c10bae308977285cb18646924145828a050415b93a485c30a1cba042d588c632442bb8906859b01b472f428fa3e65c6213ac07d051e0794b5682e480c301849108274857f44d411e429f802a010c8d5429789ea349449c80aa851b61fc060426f8e2e4dfa133d5af24d23102130d66508c60da212ac6210acd092e33880aa847b00e4046423b830203b2046c2890c26023404d4233a52e276a111c3ef24a20daa10dc5e90cd906a609384690a7e462a076c0ed07dd04560b98115112e58fa071c18910f1010e05d80e300860054722832481c708cc05d80431c8a038c00a81a881c7038c722804281c7038c00a8ff3093e02f475f965b20265ef44c091930c224064807822304363ef2111c0152026406438d900f0f923fcc362935f1a461ffc32240e38086005472280e30353405405e80e91d7d038e00a80431c8a40447f984bb017a3afcb2d97bd0352403c2ef935f1fa216bc07189a0835300540218e451fe61b1480880bd1d7e596c8098611035212ec054808926d606f490d90190e3630549af81e8825704ac24580ae84370d8c4998937242623f417c9586842b48ec14f94d483f74d141648383042a20720b1c42b093a246a021c0bd0086005479e8043002a058c05d8ff282c74fd40b141d5854e02b2021c0bd0176010c0b180151de24fd47d340438176058c0ea8209002a07ec10d80431eb23c1c21b81a31d0a21ac7b1421b8412005480789811f7a10dc80c41fb83ea058a0f3d60527ea40020eac16303aa02ec00a921b08be07ec00a93f52022521c80741d58176005404f8ebf049650d20a1c49f028610ea0b1c0bd0176058a0c8cf130bd6079a0b1c19110e2058a0c8c1910176005416880151fe5064605d819103a9) (q (ReplayFast.packedGroup 6 0x242c0e2892d0e1d002628784ab08c213b42ed854f093a23e447f8905123224b49279411088e1bbc2da85430e1e160c004800b00ae016420087a90e9e0d94a53842f11b617ec395452d8a9e17e418744c9ad4a09d2244c469019d0b7635f81fa829f132416382632726489408580b50042053a0a0c0130912050200ac01505b90aee00a82ba8a4b005437a4521802a19a21fbc01507ed0d5e00a835686ab00541aa42f7802a0bda28ec01518e9146e00a8c8e8a330054c2b4517802a570a28ac01516fd04ee00a813a8a0f00546ff4505802a367227dc0151f0513ae00a905889c7005483244e1802a3b8226ec0151dc5136600a90ba899f005482d44c5802a4292261c015212d12fe00a8f90896b00546fe44b3802a37ea257c015209d12a600a904a892f00546f34495802a4112247c015208d122e00a9038890b005481e4483802a3792239c0151bd1116e00a8dea88b300548534455802a4222224c01520a510de00a9054886700547c24429802a418a211c0151d9d107e00a9056883b0054828441b802a417a20cc01520b9103e00a8f88881300548404407802a3e321ffc01520810ff600a8ed687f3005484e43f5802a427a1f8c0151db50fb600a8ed287d300546b743e5802a41a21f1c01520cd0f7e00a8ed087b7005483643d9802a40ea1eac0151f310f4e00a8f9487a3005475843cd802a3e6a1e2c0151f1d0f0e00a8d9e877b005483043bb802a42aa1dbc01521710ed600a90be876700547c543b1802a40fa1d7c01520910e9600a904c87470054821439f802a3e5a1cdc0151f250e5e00a90c4872b00548694393802a42ca1c6c01521790e1600a907e8707005483e4381802a42121bfc01520f50de600a908e86ef005484d4375802a42621b7c0151da90dae00a90ac86d300548504367802a43021b0c0151db90d7e00a909286b3005485b434d802a430a1a3c015218d0d1600a90a2867b0054854432f802a433a196c0151d990cae00a90ae864b00548654323802a3b7a190c01521990c7e00a9094862300547c3430b802a41da184c01520e90c1600a907885f3005483542e1802a41ba16dc01521610b5600a90d085a30054864429f802a3b9214ac0151db10a4e00a909084eb0054838425d802a42d212cc0151c29095e00a8d6c848f00547074227802a381a106c0151c11080e00a8df883e3005470841ed802a36620e3c0151b3506ae00a8e04807b17a4092803d09e219b20d1c80909621794bdc418382ea349a0bdc47310f62414441896f12c600dc0bd828b094e119c04986ab0dfa12b431e98010e2a11e498b9431284e4be437d87ab09b2182c30783ff03e103ee00f801701f5057e04984a3013612ac28784a30bb6153c43d88811232529c92786ef0b6a1ab435793a707a2162420083f929bd051616d84c705a6482cadd8fe7016a25dc30182ed28ba09a432940658062019209ecb47104a2d12072cd5b1a0a15045a440df8afe34ca067c015211902f62a6816881770054054946706ae424405d846d08c242e4b30909e81770054054946706ae4244705807d28fe3e44c1f80c10942581484f863d016e0d1c9e58615120223e44378905286242dcb9a90bf0e325f4a05bc25d008e0a9c177931d05864b2433740a9816e3da40548f3f002a3b6cb96802523fa3b0205bc0151db602dc0109400816f00549148eda815300549c98eda80ab12f40339835136a098c23a95570236147c5ca927d23e61ccc3a0879b05de219cba182a31001012e28797e72821010e37685a90bca137200ac055016e010c02580bb002a033c05491db23aa0394882927b2e6a04f48ee91a30e2e186447589a12b0602f47ac40a98152012c05d814501be033a0a2c055008600548c991de80ab015472280ce80ab033c0c1947d00a9037e93d815e80ab068c0c180cf01be12cc021804b01760054054927b22e24dac24984b71342057c09e91c9227600f42168055035615640628165052605120d1c0cf030651f48b8927b01be02dc021804b0176005405489a102be04f40b8913b23d20c1c143954b11ca0eea013c02712be51e20c1c0cf016e010c0258015017a068c0c191db1eb24f5c97b828323825b0c8d141a38086012c00a835b1eb1060e025801523ad001e143800681bf012c10180bb002a3e9c93d804b017602a40af8043002a442a05bc0cf03064fd406f80430346005402580a903de02ec0af80b6834702f40c180cf009600549fa8f588307037c0f7804b0176005405491d90086057c8f240df81be49ec067c04b017600540548011019d04f602580bb002a02a48b0815f22cd037e02580bb002a02a48b0815f0086459a04ad5cf0ffd019609180de8097012c7228043012a019400a80b7817a3d8204ac065016e012c00a8879012a04f44d0804327ea459c885829f0e1a479209ec0150312010c89d4095809621e49eb8571027a61da032c04b0ae2019409e8e450306025443c41838096019472281a302c212d405b80150306128c3559323017a23e479e8f1b05ca3bc20c1c183002a089a0c1c5710096019409e866b245650d4156801b01dd05562fa84d481df422c35c866f07f609fa04ad5830335019604a80b7009600549fa815501de01920aac015017a3c1a077c095009650d40ac922b005a39142b8850127ea04cc15680b7002a573c4d080ef017a) (ReplayFast.packedGroup 6 0x108a026c48506fe0ca422440498d5600cc215849f0c32493410e88f909165c5c2474033819e10dc068835e804f4f5c14186ed009201bc35583710176128c72280270066560c0268d25273e240438a89630db61f441ad8380809b128c1ff8485074611843e8813b2e0a10e2019c4a327ae0de41d8803306fe0abc07183e5007a10da019c4a327ae0a0c3e886db12c2493c2f48664804f39149eb86c5004e11ec1528514804f5d4c0378371017621e43768049004e49ec0084027894618641bc83b10bd200f4083843703120dfa00fc6ab06f20fe41d1836b09d610ac24f84ad2d51004617c83e504ea0f6406683da80030004b9a801f080e00cc00883d4800300cc1ea801f080e0004008c39b00b20eca000c0ad073e004425f83cd0f9200cc1ea8717078a007c20386ab0946000402683d1038a03fc12f83b3006a54142768027120223e41418963120a1b4cabe86090c72597c041404d8066000413b80fe803f0ecc056839f00660f5400884bf0946000400f83d3078a13b41b9890111fe258c92782eb24aa1f0c3e88283081e01341cd8057062e17a44b284330ad20a640c296a72f064a1a02bc011097e0f1427d8057022a10ca02bc0110a0213ec056839f003e0f4c308803307aa1aac25f84a3078a0dcc4808963015e0f34026839b0be20bac3e8840f24aa0a0c276800103ca0e1c07085e9024a56cc0998b24809b02b41cf8011097e0f4c251803307aa0f141b9890112c60bac3e8840f24aa0a0c3e188ff249e23e4276861108561aac00097172e024e9c2198159070e55fc02683eb0d82140418c862d1541007e00f850908ea06ec1e2806907a2078402b839a80d30994000405780ae004425f803509da02b41cf84a30bce04a493a401f88ea06ec25b803307aa004425f80ad073e128c00081c7078658f422b83d1003e01a401a81dd079a1c5c3e481e107360f1427695050bce009c48088ff18fa0a0c4b1924f0aaa5dd405584330c1205649829343036a08820eed63d07a211d40dd81dd0736078600884bf0a9e00d421580ad073e00cc1ea86ab094600041e284ed2a0a176c47c8c7d2e2e5c043e884331522103c333850083bb11d4ab641bb87660f140e283d1037600020e2c46f076506ee236826507a503fe1e283d3002212fc056839f09460f341d9861106e613b448088ff12c6493c07f80ae82d306ec83940fd92720dca056c0fd07aa12ec00081c7078605a40f2829b2b2207ac2ab923b015a536c00c821682d30ecc07e83d50976004425f8001038e0f0c0b4829b2b2207acc6481bb247602b41be94db079e1fcc304820f0c46566c21982fd09be24fc08184fa82d31acca6a820b0dc503f600086bb01fa071c1e18001016e18fc1d983c5038e0f0c0008011016e0f4425f950511fe493c276849d01fa132c2ec8965086607540b440fd838e0f0c0008011016e0f441e284bf04820f4c1d9950511f22414b0f9237080d03c625581c2817333d4be29787023901ae07882d6802315c400883d500674d7c00040138d66136a000c3b300d60e7c1e28013080e00cc000839b09720c44020866309da17a424e88ff249e259432b843280eb18f4288406b8622004c20383c508c200cc2f4800107360104331890109da127447f924f12ca01ac1ea8903012224b44b181ed0a0a1aac03a85af01720f4c20783cd0be21094b2a83d100a604a42a580770f0e08fc43482ef0f861c12035c43304120e7c2d78d23081d00ce1e28013080e0c4425f801107aa12ec01983d1023e4dac8c983d3079a0e6c30a850f00d6027c1cf406b8d8a1c6c3188d2d2bb61972019c4bf0026101c1e28461062201ac1cf924d11f224148c5803280d700441ea84bb097e0f1400984070d66226400e840f08660f240194059878a00040084057aada0f32019d1930735004eb0283d100b20c44b0283d10766004c25f849d2cc20f4c02b839f00d60a0c9e38903012223fc496824308e200cc25b8077009e134c2ec83c509da1514284845d042a1a0a035d3c712060244121847100664904006807700b304a41e24057893a4f1c48180911202258c30a824308e200cc02b843300b2490498b800d03c20f5403b978b03ba16bc20740598c2a12749e3890112c60a0c143840f1a46087c1c383d509f64b84030812302e62f541e687c30606606202bc0570789004e2b8801107aa5cfc18883b307a61854b0283d10ae200441ea83c5025212dc009806b079a01643c585ed24de4a2c9468b41167618c40fa938901661644b4a8b4b05c63392035c4b726d501662b8801107aa0c441d983d30c2a58141e88243078a04a41e183cd0f1617b45808059160a314409995510c624e2427281f32aaa164415e4059a4c649745814013862258141e883d3048615c400883d5078a04a41d9846f2e660f343c5805924c649c457e400f8946004c007970080b3311c9468b1e80af15540b0804108a101360648001080e176c2a785a90ae2071c1e1804d00ae103c02c9287093215b42b580fd23ea58f41e8803508de17dc3e187d10aca0e7a02cc057081e03240268001080e01ac2a785a9038e2f6c0bc949f07a258f41b6946f1729015e0268001080e176c2a785a92d4e0c5c27e963d07a200d423785f70f864b1c99a83e7081a5962000c4ed0bb6153c24e81ed0a0a1184287852d001210ec0009411243a))) (q (ReplayFast.packedGroup 6 0xb4416d84050985074601d802f0009073e14f979507d9073614f8361101213720e4c1c91eea02fc81591fd068d0726a338346838f006c0e2c0bf000106ee0dd9539077d06ee19e825d064223e4482943123260d1a0dcc4ed0bb6052c296964d000105060a0802709b90646287846128c5053614f84dd06c2068c196414180361382026c04d246a108a088c067136a555cc1a811b029901360a08f0f009a050478781111e123c1c2f4800509da117c21184bd17ee00ec05e830e8283001422f8141004a3ad20a0c1111e12117c0028e451dce0644a4397351e15044621198371e26117c25e8f07028217bc78581b908ea3c14088920f016a013c03181a103c61054a0882ed12161a544a2870b2cfe3c42088cf07028217bc7858423097a60dc0dc84751e0a143c2ce8f13059e0b4caff8f11101204440df8c0f039e072466c927f166d044621184bd00c604440588b3703a6076c0928bc919b23b9c0c9955a83733c2c7838f1308463c3423e805b0f164fccadd84532bfe3c4419c871910121e946ad404d809a3ad20a0d54d084504d621684ab2959001609a8f4102823c0c2ac81a5026a3d040028f4706de56ec451921b1e76013c22f921d1e7905060a080051a463d1a0a0c0051e8e618c1b7413586de00147a3811d85b212f4b5a814e807b00147a3836f04120932002c03d2a3e0dbc25e803d2736001201ec36f097a48941b784bd09a60dbcbea836f00ce3cec0278f41097a024c01e8f450d56129c08e85f31e7a02ec268845f014d047601e8f451e921c5c7a08f4910120dbc0338f3b0042005c37684bd1e7a047406fc50f01bd00f6010940106dd00162ec836f1e0600f475d815d000a02ec2f785f31e823d2479e84b110125bbc4a08943113e2424a29800b026a4e4c79d413586de12f41179410800b00f475d80050be23d24781815d0bb21bb41b784bd026a24cc0a084ad1e76019c9f989b50b8a170422e95572f5614d20a0c36f1e061554252809702823d14355847926465c3479d414186de12f40da949d04c60bd40a041b583725a4a0a0c36f1afa35ec1a78141269656e20a0c36f058e108209acf030aaa04d4b4b86711e89001601e8ebb0dda3d042588f031e8206942aa84a502ba025c79e81b51282251443e8935113e04f4a2981410f860014246809b0d521b2414186e71e8906d67a08f030aaa15c42ec836f097a16dc1e385091e76019c9f995c908ba11d41ce403d9e0606d405d8e451e7a3c0c0b08eed02661404278812515ce066cae6804d1e2e3d14251803c836b17bc2f992791e823d240d18eec834f006c1e841858b7216ec2a685090b3250120a5c0091cd9012e230804a827b1294b1740c7b086031c91d40ff81c24912007c3ff07061314007845881c312f425c85df0bd20daa057c01b004e0d32056cfc5204e3b1c81a90332012074480a408386ea145498b831e809712ac025404d809a1adc00d8083097a055c2b682fa81071adc3a187410e6e0ad43f086e9056614bc635404d8036013417f962d0e250196a658821082602d2026c6b90099015e02b8071027a2d2202bcc6318be2094630404d809a0f8402b801b056a5534b3386e6809b006c25e8157009a015e00d84bd02ae0a84916827f0e26052c052404d803612f4ac58fef0312005c2b780b10b82547a020c0bb1ed500b672283b080370ab472293f5245650d4016801b02b21ae4337827b04fe0b143db83cf29ae0feca90827902964edc026832d0762125424783ff0bbe153c020404d8d7250d4915801b055a09fc337827b058a0fec13c83cf0f6e535ca9087c3281e18240ac804d06fe10246528dda809b49eca0786090cde1f0ca1a922b00360ab435c827f079e09ec16283fb0f6e535ca908279009a05649fa830700ca015c1ac836102462f52032d27b281e19bca1a922b00360ab435c827f079e09ec16283fb0f6e535ca908e450ed60c9c9fa836f0526048c280813306f213c45874057a4f6503c304866f0f8650d4915801b055a1ae413f83cf04f60b141fd87b729ae548413c804d02964edc0ac93f5194a0fc41fa8465043a0eea026c3e507c60b840d38274808311945be40279c8a01041d88041009a004425180272b9e10dc01e8378804f003c020837e801f009c008804d00820dbc0918173050e0c1c007835f2e6a0ddcbe1978c801f56144998937001e224cbe340419c8a013400880270c320104196870d039a0fb4ae784228083013400884a300ae573c0208173024613d438682e503f223fc79c924f2e6a4f446ed404180ae573c02686190082391400884a30d5612143e8828700c25c1c1d7846500b359841ff4057809a1864722801100ae05842aa81cd293e0e8a02bce450022122c0b98e45009a004425180270916048c27a81f900ae1064b9a84e2809b0044013804d00ca49ec02c83e480cb49ec03240698bd22272032c027009a004425183e51c8a573c4d483d90fa201840db966105f200a41ed4059883a05842aa949f07b5015e25193d1126624dc909800f1126514c21180650915013693d83de809308cc2e8401f8bc617b41a340119c8a49ec00891712b9e0a4c1708495099e0ca41dd4011a4f6391400880bb05260b841dd8409092a11bc9214011a4f63914013947d031659848c9801f00220134024805908de015c196405989120dba02bc46f0652) (q (ReplayFast.packedGroup 6 0x6c1978e4524f6542c1d2830b08aa1c341ba40df8726000c06f83a500620154000801b065e049c93d917128fa0c2c22a8429060e03140b280dd112a23fc2e8837481bf015404ece450001019693c800080ab02fc001404d81fa56a2009c809166d00262a784b10d56129c049842b0076058cb809785110a23e404d86d1088100160bb812e8007004c0a080031d8e13846c68d91097a00247bb8005009a3da402a8f71293a06d40bb91f31ebe13b4032979309ad0196009800309c201547b88f5f000a12f422f846109aa03bc7a940558026000c0268f6902823b1c27080051b1e362c7af814b27263d4a026c1410026000c76384e100123ddc002983723263dfcb308f5f0bda3dc47a981911e1e0224009800309c200247bb8f5f2cc23d4c8c98f71000a050476384a108fe3be4c1b8f7f0bda064478784bd28b64acc2b181870a1e16747be8809179205d41a940098026000c27086590012012e25e97ac80835cd425e826305a602d426986bd0b9221b2004c01300064e4c2704003809a4e4c02680df0006042402040038012000a00cc02101f6052499f40038006013404e81091ee5000e001809d028200647618f4f1ede1f5c002401981be02ec004c0050006050400c8d671ac63b1475f8ebd00120dca001c04d01be02740098005046e012c0018093004a117c02a972f045a03940bb854f0d5612c4148816a80ab135425e96912b7626d4aab805518b21d0403240e5809a037c0028003004a117c26a85d903a208b40bb854f01da03940858f6081cb037c0028003004a012c116817709da054443f8f2b04a63c62001c04d01be12f404e81411d863b0475f854f00063b2416995bb114602d475e8775009e068490e400381be013400281411d82012c75f84ed013a3b0c6b18d6700061f4475c82531d6e5244004857c80071aac002814101be3b04276809d1d86176c2a7842b074201345b580030bee4e4c3b8404b81be013400284bd013a05040728ec31d963b042a785dd01f23b2435588090e2e4e4402780671d7a012c75f40f982160132072c0df000a0274012845f02a9037e026809d028248d422f80df1d86009400240df809a60dc0848141009a48d422f8005004a3afc76584bd09a6176404e8ec910121c5c05e8ebd0b3a037a05ec809096212f403389b527e659840d082b7030a25ac137404d809a0c8c0a08001002603e4002404d823a040c1f893d9023a040c1f881410002027414f804d02b21b540b78563065a02244cf945b09ba073414a83392d664acc38b97a901c90136002842b02060fc405e814100020274026829502a25cfc1fe404d86c20a7c2f281410002129c26e81cd0d5612c438b804d0ac606345f293df18ce5a7a026c1410002024c02685c70ab2316a08ec6590282117c1fb4103813a0d840a08001017a196400283f702060a7cbbf84dd09760b72081c005028200040bb80bd04a60a5433a83de817b050400083ed05161964253809d06c200140e883f708be05d41f788831102258c927958507e202f40e7921b09b902f60a080012c9612dc1fe815105290276b9a80bd013a0fc40028141017a0004009828c81f3101414a409d813a02f426e829f0e2e1aac0a08001094e004c3e485eb01f20a0c145828907da0f7c08186d30c12001406082eb08be079c1914103828200040bb8961249e02acb4b804d043e0cb4278829481f31f240a0800102ee1c5c35581d125f103beb738110817b07848c98141017a5d8476540bd813a01040a08ec90d5612e41639393016a3af40d9842d095a0134054c097035d027608e80050282000439e802480333d440124013813a4f4c04e95910536079412b83e9017a004c337940f00321dac3db86232b3602a424881d505fa137cc64804d01de536c0818101029902a6a0786090cde1f0c05e809d0d761a0c191800505361ae426e801306c2069c05493b702ae0ff4b398463053e0efc080941511fe145c1f8924f027902f604e86ed0e8e0bda054c09d00264f7cac8409d81521d241ef4013815212e400986b107bd004e00984b90d3d004e05e80f90562004c04e40bd8972069c1f482570d721a7c9a49193020255fc0ab837d07e20a7c0268c4509ee00142f596b703dd027605e809d052902f63a382948027004c3a3809da46a1aec05e847c8027069c1f881770bd2027490c95450026001430487c3064607de23698a6813b5cd414f83f1034e1374002809d09fe0c8c236878b0e3200f4681844308f9027632c809d048107be36b832c815302a432c80050e92069cb30829509de0ff2054c0a903f21d2408083ec81531d2414f820b03ee02a41b086ed064607e41f681ef05560c74a0786832ce60ff49db8331075502a63a4820b01520c8c01e844309725eb20fbc1f90e920fb426e86b30976420c9a281f703f5082e3a481f917c60fb20fcc05b064607e41428175000a10c414a41f98282000402dc4bd09a212f402d922483e712f40ab41ed807605dc1cc4141a3fa21c40a0416b82d63d7a082c2d911461afc082949882d70a540b58ebf03c30014c3e802482d747f414a40bd898e553413184c700ce26d42e285c108ba5ff4a02403d838e006c00084b902ee02f41fe8295007a00ec228854d276d02f600d800102ee581406783f9007602f422840d78076122c1d184af0aaa05ac27680d683bb) (ReplayFast.packedGroup 6 0x33606f80030ae2071400d801105b502360078003024604cc8c9808d06d603340de95e509d6056ca388ae51142224c05f8001032a0e14090927b07b50336001947d038902360078003018a464c04480bf0002006c23784bb019a17fc1de849f08fe107cb30936b022d003e0629193001e023404f84bb032e0004a4480232cb64dac08b846108da0d1208bc0cd0bfe0ef420d84e3093e0372066c34d06361062046c36b013e0b6c04681970001023624f803f2912008cb2d84eb06561464a3886112cd1003e03780c52326047c04680010036008c8b8818b001e0cbc1cb80cd06a9023608f806f018a464c250816f011a581408e80d508c6050400f814901ba0dac0d184eb022e13a4b2b89a108221d541ed411786d6118c26b8283063a1a0cb3940dd89e6049410c40d589de1472046c06f007e03040ee808d0a3a13bc279834510fe598c0db408d894211b41c98519011a598c1ed40c5818a130c00d800123260ec402a84c306be0de404f81250bc6047c18f801b000205bc1ba9605019e143ca18896908ce242c21b892d0a8a2f7427483770be61fac10840c581aa0c7c08f83b106f204948c9835f0bc6000c0998031017e000409880c481ab035400083b123260d7c1bc85e3024a045c001813301ba04c60b8917106fd037601880c5a8fa0d7c21b81bd09f20314a388ae515ea228490981950b36224c453837f15f603741d681de822f522443c8023086e05644b480ce81ab0ec410184b523260d7c0b780d506ea26341f28379024a015439180cf0a1e50c44b4846702f6242c21b837f125a0f045ee837681ab129c1d8919306be0de4092805501aa24ac43e81d901cf0a2429040d589764dac90d83772c0a117c5ee850f019d01a60bc8068805f00bc11d403380660dfa059c15d02ea1122047c367068a106c2f18190808f011c0228231046a017c043808f0002039c43c408f808e017c118804505e2033c11a8445086e04c418f815d12d20d7c25c93150262011c1a58343067e08c44ce804505e2017c18f8235088a10dc067815d12d20d7c0c18087046208e41a1833705da555417482a30556265c0f48388808f08c4bcd804708ee023a023d79b0462023c0b5813102aa011c06a979b06860d2408b81530bde132c29180b302ae13cc0b283af07fe123c257864d0a7a1c641d24157863e0ec4067837706be1e2c09283a681ab0cdc1a487a50f46055c06a97330e661cc4a2c864f0a3e58f20b5c2312f36023c023979b02aa04c402f8343067e0d2c1a4847701aa045c0a985ef0996148c059825102ca180c2fe822b0dc6145468c8b270a6634220b2c64f0d7e62320a9c47706922cc4a8f8522822f11dc1a485f31662533429140d588ee0cdc3d287a30be61cc4841864e80f704ec0b28292808f08c409881552f36023c23b8349008e125414983f5024a04ec03d81830a460d642878b2280f7621c1db404780be08c409881552f36023c23b845f04720d240a98483075e0ec423983ff0bd204ec0dc848f030605ac2f898870a62344c6248117089e19dc06a87330e8a343c023807a82d70d0c19b84af0f162cac0ed81d319a62efc4cb82e882a711dcbcd8155026208c431c833702a605aa0c1c239066e0d243d287a30e661cc422789830c9d054e22f93e511fe493c496889511f2241401f84f10bd204940b9824906ba054c0058787090e112cc43834482d713c418f812515fe2ca4c4386730f461d94593416589e20ec20b1c367076e09640f8831f02960d120abc7630f450556118823500be055402280eb010d0556098815508ee14040ab864f0976420c2c781ea82af1d14398850282ab05541188343067e0d2c4ce979a82ab08c40474131846211ec098414d81760e32098c343067e0d2c1a4826d038102e61a18337067e0d2c1a48131011d007e32c846302920e4c3c5801b000201542509193072e143c2f094632dc6007c21483a5281e01141e5925d099602e200fc01f0cb2118c0a4878b00360004250814d00aa0e5c287847f0322134c1d28429092601e4c6296211a51053632c863d0e3234e469d864f0e621e720a4c01b000206ec1ca411d8036000406783f9038e000c8c9811f068a11b408e8141a6d61fac2f99415092204f6141840a823b0fe41b485e3068a11b400d80010942116419e878b0e32202408e82f90c2a4f9c480890310de24bc4428689109a060c11f841717da0e0a097c32b06ce34ac190411d854e13fc18e92f08217128443e88fb077e560430484e927b653249c040e581de039408e810b0cb2006c008818b09b1047607780e5000604748c984d905260eec00d8bf90001047601381c4821700048c986a2821317c412e4107894a15c414182ab0a2e4542070c5d901c21332081c1c7000503f602a800081f3146c195846f063d03be00181c501de4a0407280ef0036009c26184a909ea000c2b882db0a02049c09996f881df006c072802701de391425440ef81ca03bc0ac801b004e130c27a80030246034c2b882db026614042f4949f08de2c942a7871103fe02bcb9a82d481df009c00d818f031212a41de82db004e006c08a84c281cb000c02a800100360cbc06f838d09460e4c077803109e2049c07280f908aa062410d842881f3006c19785e9020e03b2072c0550002037c072838c81df01540008e45074903b693d830a81cb)))) (q (q (ReplayFast.packedGroup 6 0x2c007806f029a002424a83bb052600ac1db846d004e000425080dd13020ed2013c00b001e0a4c1dd802b076e11b4037814d0012125400d84d91302127c06e83b4801b01bcb2d814c8017002425c931500120164001800f00160e8c03d802708ee0ffc1d8845f0a0200a4006804d095e006c00080d7041209e403e83a480170164001802708ee117c004800f0a0200a4024800d007e17a403d9735006e127408a80dd28be1c44271833d001601d41048261072900de09285e906ee033c09f8081125624a4261887d126a2244482801b015600043e18037272a0924141800b29aa4bcc1ba403f897201241bc84f527ca00fc47c88ff24262254927852909d6023498a825c811b0fe40a182db041209e41c9807d8d6a1c6431e864f1a3900a6006832b00b2000c006800900fa000400d82d12e6a00a203ec00d001212e4117851a80b302fc000800900de21c40724029809a13c4076800d00520ddc18f85e9024a6354040878b126e119c48e80cf01b2151a014c00d009a01d407680590bce0a5c28a86110c3200a4b31834480b30c8402c85e903ed01d603a849d022a01f43e482f30642138c071846d01170094000407d85a20b5423680dc80eb03fc261405986420b543088376809b00341d784a9095e0ec430887c90bd601240fb83a2809305640bb80e6806355b41bb400d801a00ae23d8027aea60022006c0092a3e003c28080090bb203f400d80e5001a009c08482db0f92486c22f871106f1009e00684f100060024072813301fa05cc2f885d9003649ec90d845f004e0ddc16a8305093a022c38882a905e5009e93d84f1024605cc00485f10bb2006c01885a9001e009c2618309093a022c38882a903fd009e0b9801b09461f240a1866d165a025421b400d8746002425c800d002358dc001400d817e00041d8801b0952128c2f4800f0276541403488ff090a493c4b295cf09150026004808d001a0044000801b0056012424784a9004e0e94b2d800331a20162024c02b0022000400d808d001a002401f80490a9e176c02696d1086a11bc23080032cb64bdc06680de809b05fc0b380ed000603bc0d484bb03d61afc07a841f2b9e0e0a024c01b015e0d341cb965b0006012420c804d02fe0b02026c01b069a012420c80af072e12ec26985d9113a0b02015c00f0012023409d800d002200040158173009a000c00d927b2b06145469288ff249e56a4264810d06990136037887101dd00ae0088001003600340078009011a04ec24783af095201341b9815911fe493c2cb950b0909004602a800d00120234008848f090611cc0a583ff2cc20044004808d001a123c2a783af08da07b2008c08d001a0024007801100fa05f401d802b2da211b4b02816280571274123836708da1014b43802b016e09d2015c367080a58141b488e112062214480886f08da0b9c6ed80c702020e5c03a834680230044230802b2c0a0da2015d6550bb209ac23d817d0a9e5c0c21a82830c120bbcc5186a680231964065400d8012003c046849506b2004400683b70056000425080a5000647bc23f83f4814b02340158001001a2fe4004402b8022003c00683b709760d6424a808d0012006cb1b84d90006174447c8905231659841fa400d802202340078495001204ec0528113001a000c2368659041a00ac06040a5801e0024046813b092a0044006800308da196417080a500020fcc20480c78182581415580c6814b0024046800f02761254006947f00050036236803f024e045c1708615048610fc48088ff120622bc44a809100ee003400581fd0de60a0c0ac8099014a000208bc0bf022749ec0004011801e0042046c00f011a0a4a076c15902fa039e43c8000811b0024007807b076202341ba80ef06be176c258854f01da0004252817d2a2a24cc48c80db0b6a24dc4498905006e024cb0280cf026a092437b844c81b71424287963d019d0236004835f011a128c1d8800f0a0201ec092817327a224cc49b9213112651c406d843701ce0004089927b0a49044e071818902662b9a073c0e72e050236004835f0762003c280807b0986006c00084a502fa5c0ca8a8283126e53548418893011a610c430819f06fe2e9c09283a901b502361af84c300360004252817d2436023418f845f2a2a24dc48e97030506535491d86b309760ddc16f8def2c0a049c001408d88ea11ec06788c300050026046836b07460de4004873d290d03fe3e483768013003c0048011829a00440e2400986d60e8c004837881db006c01384c28013153c076800100120e4c25880ff02fa024c12a40ed8036002206fc32f0c3203b2004c37907260b6c27a8027000205f400440cd804e1312062c2c930ea4d12046c00f0775004600d838d00221362011d60500a9003e00780c50746008c0008055004600048c9848f0bc6023424581912c0a0ffa046c11f011a12a4a9c83af08da158c04684a900460004250803b2326123c24b845b087a23e4482960502820ffca1883a509761acc089869a811b008c00086c5023e10141d74023a326123c00d84a9004e0e94046948910f2008cb2d848b02b20ffc4b483ae811b006c2549193091e178c0018133057611bca3e81bd091615640d28c6915e22bd41ff85f308ea12bc09683ae801f03148c98571001e000c04680df019a02fc000801b002202bc2ff947d0779) (q (ReplayFast.packedGroup 6 0x1e422f8011005600b400e81bd0016008c195836b2bca027c00f831d10121c6461040238046464c0028443001a11f4004802700f200ac016802908be004400e800f0016006c000808f0f1600c42cd94d50dd6149c00f40318f16464c002844300162f8438c809f003d00b60058009032604da015c00b05560a0c0119193000a110c006847d0012009c03c85d908be002c00d8001005200b4047843100560a9c20e402d85060034005801b00020cac0a382a707b500ae0148283001a0014221800b00360004047843103220a9c13a40298016006c0598000804f008c265850b0015008e006845f0022003c8c980050886002c00d80012106134c0a480230fbe1fdc965802709ce02640148c85098100a68c9800b2106003422f801109a6008c965800508860524007802709261b9424d87f10012547429d9676804f003400284430016117c00890830292464c269801b00020a0c013938102b2032c153801f0e32051c0218274804f002c006845f09a6008c370800f000a110c00890830292464c965849b0036000401d810b120e002423e80452c42009c00f92f3009e00a40758085072100a61718086804f0014097832480471244005801b000204f4b3540118016006c0a08000801f003400284430016006c000800f08be11f40a095eb0012498cc6b400f8016135426885f309266312006c00f2326003c008831f000a0de423383750c7a110c005801b000200241af850f017e178ca318003086e003498683cb28d233cc2658948803b001412e834709c6034479c401180161acc007800508860de400885ed0bc60ddc035835e80230c7c002837908ce12ec005800f0d66007421b801103ea0d7a008c379000a002c00d95110001003e007800b004603a4001400f863e0014005800906ea0a4c2838379096618f4077800d002202dc1f2800f06be12e42f884d106ee1e2c38c8d552c5249bcaf592632935003e007800b003600042528005095a0de421680930a9e143ca188907121621f4488894504021aa42da837f10120f5c1bb40118526003c00580ef00360004252800506ea18f425684b306f2141c21680931a721c641bb80b709a6547c1f2849306be0f5c287837f0d8606042bd400f8bd20de2006c0050886011c32a4005800a003c18f800f0016001400d8001001a0edc00880290005004600780050016006c07c8000801b002c00d800102ee003c002800b001a0cac2768011083608241b3801b000200ec39e96d08023002c00d80012106486c2ec845f0595003e007800b001a1acc07a9388801f002c0028345019e0fe400684bb003600045fc8010801b0014005801b0002024c006800f07ea0fe41a2845901de033c23d803b09da03840bb80272ada0da42a784b105221aa41eb81072cb9009e006800f07ea03bc00283452caa4854b1b400f801a0014b3083b72c0a03ba006c027023a002a002c015001e0034002809f0015003e006800b03ea0012006c00d000b003c005801b000200141c6839306ea00f4236803b072e05dcb684005800a009c0674005800a0fe4013c0232c0a000a002c02708da002c00d800109da560447f924f0bd205dc00280ab05061f0ca6a40278016006c00083f52c0a1a8a011c1c70015003e007800b0036000401180bf0175008e01184b70dda1964005800901de00f402282b88047003c005801b00020fd41fc80cf02ee00f4276803b08da52141b440158206002a007c6ed001b1964005801b0002002402a807f0239002e00682db00160de40078001077600540048025023e117c0118518802b002c00680fd001f009c1dd400d801200340328015001a003c02a811f005301bc004851b01aa117c0118344802b0034007800901a600b4000831f023e0152006c00b05261364006800308de0024722808a801b003c005800d076d003e32c800b0012003c22f846d08ce005414980cf0047486c03f400f8046003a013d2790011008e00480c10139003e005829323260024069802d0002003c1bf8175004e008c01940278986129c00582930cb200242b18089261a03240c3899f28de0dd4b2c8bdb023208f41f2825b045259e40b684b70c0a57ac1098b62801f0d7c00480d3005a000400582930cb2064c05f800301b6003c044930d0782267c2e1838b06ea20641bb811b0a2a18c44048d2e801f0d7c21b84f9037a05744b48b5508ee033a005c009013a15c4252800b05b6003c02a802700520fe43eb837880530e4c32c80092cc60a6415f83da804f065c1bc400f80160cac00783f9004e002c16d81ab0656003c113857100125954911826b08f60b0c2ec80b9077226740bb83db048a0c341c282c50072088c17684eb0806628a007c0092e7e003c07740278006081c1bc400b804e002c01480550966030c0044029804e002c004806d01ee030c00140278012130c0ee80c101ee118400184c5001f011463f400b801e01541f28039094a05dc144809b1106258c43d80932c0a033c21680270016596c1ba97012f1a00c41af4027894a0f9401c828902ee026c44189632c0a033c440924f040612d418f8515010608f4095815f06ee26041af400f801213b420280f702a2000c022817710fe0be463f81b6801711ec02a40098012009c072800f0016125400182930052000400d84d90776127c23796e10396133a014c055004f) (ReplayFast.packedGroup 6 0x8fcb764027a002400c1398ff0804b000425e8007058e489405a802100c65a8c140401ba02e178c000800728ce000c7e3900b3112405a00cc555012e1f24251800308d601847f84015800214d430198a903e5001672280070009004e90782ed016a018c0f1401186725152005c7a51689001e0008037002a001c00891fd2029001e0008015002612f4024803904c6519c00191fd058e001c05f802b202636f414740078002005425e922500425fac4d0939323fa004cc1b800b28ce000c00d85d90052001c80091c30a9e00ba003c00128ce000c25e82630092004cc1b801523fa0b1c91280212fd62684014802b001600e405f8dbd202249f4ac282ed127624cc11f85d5049e61ac45789051fa2587c3099017000e009c00084bd05a602d400c88a280470004a33927f0baa0bb200ac001272600040218013097a012401c826328ce000c00a845f08de11a436e85cd1cae47cc9a3830c802b000400a8013097a0124a3385d50272109c93240158002010c0099837001612f402480370072098ca338003002a3914012803f017e0004a338003044a409c8148dcd20363fdcbf1927d069e01a401182690f360c4c6ed40258002004cc1b8043002a3914a338003004a0044810900b31a23ff2012c00128ce000c05f8001006e002c0099837002a39142f19467000604a425e859d009200e413182250062014c287918b004a271c483890f0f0e23ec048803b040a3fd41d086ab014d00ee0009467000600d4a828077171a407c11f927d069e49341bd83151fa500c600094670006400c7f897f7006100560009467000604a4000800b002660dca33804508fa12f4024803904c647f42808011044a614401d927d069e47cc58b879b05de0dec0eb801507ba067a022d2350001010e0008013306e002c25e80490072098ca3395bb05a602d407981a1008649f493597ac807f00fc8e740438002519c001806d1cae0b3473085e32fb1004e000800b002612f44518021018900ce00095bb28ce012a012c05301e1008e0009467000646d4c0190248027004c000800b097a134c2fa800128ce12f4024927f02661754a2d82ed04e20bba009c001008a00e4005881f097a012401b803306a209a40238023008651f491a84d32cc2148c0098025007e0004a338003025202fc6e590291b8e1c5c5a48b331016201c2868513009a2d14a0386910d2e2c4c5a18b3f0ebe62d2026c7870a56015c0b48b28807f0004a3380032332600c8024025800248d422f8013097a134c2ec9467000601340948025233e600c805402580a612ac28781c3166620b459b40138002519c0018025025202fc80480132065009605f90268047002c01f8001008e011401982690072002c40f803728ce000ca3e8023000248d422f9467000601440269011004a4692028d017004a46aa026c001097a20241c7871700e2318a023c001006e011c8d691e7008651f491a98492031011e0058045039200cc023803f807e0002023c001006e519c001947d246a598422f954f0002519c00180472342600c80640478002519c001918b120e23ec02380bf1ffd011e00094670006600c2e8924d1f663f740648315030e3432019c001006e002c01c881f008e12f4024826328ce000c1a796910066072473a8eaf1d063a4cc0198d11bc651f474d4033800212f401980498002018c0d680b08067000401b800b0072207c02384bd04c6519c00192b1069e5a440248e8d1cf23a1c7488e5d0e2e179440484651a7e009401985f4809300043bf87850072002c40f803728ce000c09485ed009a01247518e9f1cc61c5cc018b391b9a51f42fa404980025a443c2804908de202474080530956143c18081c2809b2d249308b4b167a20e48398b4c809300043c28e6b0b9a39c438b850f1665011e000946700060d04199806d005639bc09c8e691cc239cc09497d6808b016c00040438002002c01fc4bd268100f61638000807737140398db08027143c0094039800212f416781b1016900de3a48000806751f46de4031806a6344b6881791fc100b67fb97d91fe100ae0368e5a8053403c05f8356804f00040078fa6804702fc80a401f9b7a36e41a74005800a028a00ed1fd0001006eaa68000801b0004006800b03322f4c008801528ce04ca006c0010252003200ac50130a22b9a008c001001f02fc006d4670005002ea3a80008013044426a40058552066c0504001801a0054b2d80110b52002c006801508f60024022806f000a110c00e814d0002089cb2a9221244609ac02e805f0bea0c343cd84808003001400884ab0016006c000800f00a21184736814b11f2241414e401d801a047c00a4011801e00540068659000a002c00d80012c6e13bc25c836a801f002c004800d0966141c00a847b008a4884911826b00ba267419a8480801b004400680050016006c000801d001e0154037814d1cda23fc92784ed02ee17a412540118022007600284430016486c074847c8023003c1dd822703560014006801108c6002c00d8001094200240778177016e0f6c9f3841111fe0e14927866f0202087c3e1825d09d617acb4b4011801a0014005801b00220002007c00d000a002c00d8001001e0046277832a801f004426a85f30016486c007800d000a110c231801f029218f438c826719fd00468c980050886003423e8009004e))) (q (ReplayFast.packedGroup 5 0x12f416980b50e8e03cc004800706660cd400881450036464c935810f000a555480a801f0019002e00091fd0016464c0008009006e12f4005936b000e519c9c980ac801700040048007006e3f1400594670006407c2aa8ffb2a0a23fc92796ba801700048fe8001001212f435890148013000425e84d30002007400a8013001617c400c82c7000200340048225097a06d4a4e8263000e02d401181a1003e5174bdd8dc504e636c200fc001241e12f41318007067609a408782ed033a4bfc07d401980020054b30801d0012002c1d08225097a004c0da949d04c6001ca3380031b7a40047de8ff3201e406400f80970aaa0d8c01a8933126e11e447e9017087a493416988a324d618247e8801700422e8a004c001097a001ca33845f00121dd200ac0012726004cb9a801300360054355800b003a001c00c842d095a00947e1901d015240c2012c0010032004c00d801528ce000cbf1802480330004009801b002a002c00e800728ce3eec80690070032400a012c0010026006c00a800b003a001ca338fb91fea3fe400c8ffe80370004add8040802b0004005801d000e519c0018fc72042405c2aa827d293e3ff2009c0010016005400e800728ce000c80d8fc1202205842aa949f1fed002e0008015003a12f49b5919309a2134c005801b20520b4c05a80130d2a1af200dc001002a464c00e8007097a1344005901128ce000c094936b03921bb438b857f007a02d400997650d2a2d2458686f91685004e00084bd000e004a005c001003a00548c994670006404409484bd26d607246e68dc909a2098c003935500664094814871508fa00044da93f3002216ac00540158002007425e8263000e519c2d4801b00ce56ec4da84530022046caab91f108ea18e4c1897fd0ca21cc43d1801526d6134ca0285d90a9a009481790171ffa30a481b4025800211d49f982b7000e519c25880bd20623f247ff8715012e10ac24f88d8802b000400385a9003626d425e806708a6046caab95bb23e200549f9401b800200740158ff1093e10ac01481a50ab2025c25e800728ce1dd480080270bc64dac806814f004a12c400d402b800200a42ac801d28ce000c029877500563fcc0d2921c8057000424f9467000600ac00e87750956014c21680290ab2025c25e81a5243a403c9b584d320321764012c0010b52001c0a7802500361aa44048c5a8057000400e94670052025c2d484bd000e000c01598d1058e053c91280b5003600840318c4f037e58ec7f1402b8b523fcc0d285df005900a6000801d000e3eeca3380031f72119424f803500a63ef4094918b120e243c47d8091087a493403b86091f6a) (q (ReplayFast.packedGroup 1 0xe0008005097a002c16980b50342228c02787472b7603cc0048263000e519c00190151f8a375c804945d08d21a4c81340058002002c4518063002e) (ReplayFast.packedGroup 0 0x1001e000c00081050015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39856 : (runProg 6 (evenMask 217) (s39856,get4 s39856 0) p39856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h88 h98 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3209,(R Z7002 u108 108),(R u1 Z3 1)⟩,⟨Z909,Z4220,Z909,Z909⟩,⟨(R u27 Z1572 27),Z5269,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),Z6133,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z182,Z3376,Z7122,Z182⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4524,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1875 37),Z5470,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2667,Z6596,Z2667,Z2667⟩⟩,⟨⟨Z509,Z3639,Z7259,Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4945,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5780,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2831,Z6768,Z2831,Z2831⟩⟩,⟨⟨Z691,Z3840,(R Z7696 u98 98),Z691⟩,⟨Z1470,Z5097,Z1470,Z1470⟩,⟨Z2348,(R Z6002 u108 108),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6883,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3263,Z7025,(R u65 Z26 65)⟩,⟨Z935,Z4292,Z935,Z935⟩,⟨(R u88 Z1641 88),(R Z5309 u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2571,Z6165,Z2571,Z2571⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3445,Z7140,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1131 85),Z4597,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1912 37),Z5496,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R Z2696 u120 120),Z6682,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z574,Z3713,(R Z7343 u98 98),Z574⟩,⟨Z1355,Z5020,Z1355,Z1355⟩,⟨(R Z2220 u108 108),(R Z5812 u120 120),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6802,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z724,Z3877,(R Z7740 u98 98),Z724⟩,⟨Z1507,Z5135,Z1507,Z1507⟩,⟨(R Z2377 u102 102),Z6036,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3101 u108 108),Z6906,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3279,Z7044,(R u1 Z45 1)⟩,⟨Z1004,Z4368,Z1004,Z1004⟩,⟨Z1737,Z5376,Z1737,Z1737⟩,⟨Z2606,(R Z6374 u108 108),Z2606,Z2606⟩⟩,⟨⟨Z406,Z3539,Z7163,Z406⟩,⟨(R Z1173 u24 24),Z4664,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1996 101),(R Z5676 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6725,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z640,Z3752,Z7384,Z640⟩,⟨(R u91 Z1385 91),Z5044,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2243,Z5850,Z2243,Z2243⟩,⟨(R u121 Z2940 121),(R Z6843 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4084,(R Z7776 u108 108),(R Z774 u80 80)⟩,⟨Z1529,Z5163,Z1529,Z1529⟩,⟨Z2412,Z6078,Z2412,Z2412⟩,⟨Z3155,Z6927,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3306,Z7065,(R u65 Z118 65)⟩,⟨Z1029,Z4448,Z1029,Z1029⟩,⟨Z1820,(R Z5413 u120 120),Z1820,Z1820⟩,⟨Z2651,(R Z6550 u98 98),Z2651,Z2651⟩⟩,⟨⟨Z482,Z3593,(R Z7205 u98 98),Z482⟩,⟨(R u88 Z1232 88),Z4728,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2102 121),Z5737,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2797,Z6745,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z675 16),Z3814,(R Z7546 u108 108),(R u16 Z675 16)⟩,⟨(R u27 Z1402 27),Z5070,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),Z5882,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2956 57),(R Z6867 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z830,Z4140,(R Z7827 u108 108),Z830⟩,⟨Z1545,(R Z5187 u120 120),Z1545,Z1545⟩,⟨Z2441,Z6098,Z2441,Z2441⟩,⟨Z3193,Z6983,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3219,Z7006,(R u1 Z8 1)⟩,⟨Z920,(R Z4240 u120 120),Z920,Z920⟩,⟨(R u91 Z1586 91),Z5276,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6146,Z2541,Z2541⟩⟩,⟨⟨(R Z189 u72 72),Z3384,Z7126,(R Z189 u72 72)⟩,⟨Z1114,(R Z4540 u120 120),Z1114,Z1114⟩,⟨(R u37 Z1882 37),Z5478,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2673,(R Z6638 u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u27 Z522 27),Z3645,(R Z7275 u108 108),(R u27 Z522 27)⟩,⟨Z1327,Z4958,Z1327,Z1327⟩,⟨Z2170,Z5790,Z2170,Z2170⟩,⟨(R Z2853 u120 120),Z6773,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z705,Z3859,(R Z7712 u108 108),Z705⟩,⟨(R u85 Z1482 85),Z5105,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2353,Z6016,Z2353,Z2353⟩,⟨Z3066,Z6890,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3267,Z7029,(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z4308,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1655 u80 80),Z5321,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2582,Z6198,Z2582,Z2582⟩⟩,⟨⟨Z300,Z3470,Z7144,Z300⟩,⟨(R u88 Z1135 88),Z4612,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1958,(R Z5503 u120 120),Z1958,Z1958⟩,⟨Z2700,Z6702,Z2700,Z2700⟩⟩,⟨⟨(R u16 Z583 16),Z3725,Z7351,(R u16 Z583 16)⟩,⟨(R u27 Z1363 27),(R Z5025 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2225,Z5820,Z2225,Z2225⟩,⟨(R u57 Z2926 57),(R Z6829 u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z733 16),Z3882,(R (R Z7751 u98 98) u108 108),(R u16 Z733 16)⟩,⟨Z1511,(R Z5144 u120 120),Z1511,Z1511⟩,⟨Z2382,Z6048,Z2382,Z2382⟩,⟨(R u57 Z3106 57),Z6911,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3283,Z7049,(R u65 Z66 65)⟩,⟨Z1013,Z4400,Z1013,Z1013⟩,⟨Z1787,Z5383,Z1787,Z1787⟩,⟨Z2627,Z6394,Z2627,Z2627⟩⟩,⟨⟨(R u65 Z437 65),Z3566,Z7167,(R u65 Z437 65)⟩,⟨(R u88 (R u85 Z1178 85) 88),(R Z4680 u120 120),(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,⟨(R u101 Z2000 101),(R Z5698 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2762,Z6729,Z2762,Z2762⟩⟩,⟨⟨Z647,Z3757,Z7391,Z647⟩,⟨(R u91 Z1390 91),(R Z5053 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2248,Z5855,Z2248,Z2248⟩,⟨(R u121 Z2944 121),(R Z6847 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4092,(R Z7780 u108 108),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1533,Z5171,Z1533,Z1533⟩,⟨Z2418,Z6082,Z2418,Z2418⟩,⟨Z3172,Z6931,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3316 u120 120),(R Z7085 u98 98),(R u65 Z129 65)⟩,⟨(R u88 Z1033 88),Z4464,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1827,Z5432,Z1827,Z1827⟩,⟨Z2655,(R Z6558 u98 98),Z2655,Z2655⟩⟩,⟨⟨Z488,Z3603,Z7211,Z488⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z4915,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z2117,Z5750,Z2117,Z2117⟩,⟨(R Z2804 u102 102),Z6750,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z679,Z3821,Z7553,Z679⟩,⟨(R u91 Z1422 91),Z5076,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2317 101),Z5956,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),Z6871,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4160,(R Z7832 u108 108),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1550,Z5191,Z1550,Z1550⟩,⟨(R u16 Z2448 16),Z6103,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3197,Z6988,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3239,(R Z7017 u108 108),(R u1 Z15 1)⟩,⟨Z926,Z4256,Z926,Z926⟩,⟨(R u91 Z1596 91),(R Z5294 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2553,Z6153,Z2553,Z2553⟩⟩,⟨⟨(R Z193 u72 72),Z3413,(R Z7131 u98 98),(R Z193 u72 72)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z4553,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u101 Z1895 101),Z5485,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2681,(R Z6648 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z546 91),Z3661,Z7280,(R u91 Z546 91)⟩,⟨Z1344,Z4985,Z1344,Z1344⟩,⟨Z2177,(R Z5798 u120 120),Z2177,Z2177⟩,⟨(R Z2857 u120 120),Z6777,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z715,Z3863,Z7722,Z715⟩,⟨Z1496,Z5115,Z1496,Z1496⟩,⟨Z2358,Z6020,Z2358,Z2358⟩,⟨Z3074,Z6895,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3271,Z7033,(R u1 Z37 1)⟩,⟨(R u91 Z971 91),Z4332,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5325,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2590 u98 98),Z6222,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3508,(R Z7155 u108 108),(R (R Z348 u69 69) u72 72)⟩,⟨Z1139,Z4628,Z1139,Z1139⟩,⟨(R u37 Z1972 37),Z5507,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2714 37),Z6713,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z612 u80 80),Z3739,(R Z7360 u98 98),(R Z612 u80 80)⟩,⟨(R u27 Z1377 27),Z5029,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2230,(R Z5832 u120 120),Z2230,Z2230⟩,⟨(R u121 Z2932 121),Z6834,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z764,Z3887,(R Z7756 u98 98),Z764⟩,⟨Z1516,Z5152,Z1516,Z1516⟩,⟨Z2394,(R Z6064 u98 98),Z2394,Z2394⟩,⟨(R u121 Z3132 121),Z6915,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3291,Z7054,(R u1 Z89 1)⟩,⟨Z1018,Z4416,Z1018,Z1018⟩,⟨Z1801,Z5405,Z1801,Z1801⟩,⟨Z2642,Z6510,Z2642,Z2642⟩⟩,⟨⟨Z455,Z3572,Z7171,Z455⟩,⟨(R u88 Z1183 88),(R Z4696 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R Z5721 u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,⟨Z2771,Z6734,Z2771,Z2771⟩⟩,⟨⟨(R Z666 u69 69),Z3780,Z7518,(R Z666 u69 69)⟩,⟨Z1394,Z5061,Z1394,Z1394⟩,⟨(R u37 Z2281 37),Z5860,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2948 57),Z6852,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4108 u120 120),Z7792,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1537,Z5177,Z1537,Z1537⟩,⟨Z2430,Z6086,Z2430,Z2430⟩,⟨Z3178,(R Z6952 u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3327,Z7090,(R u8 Z158 8)⟩,⟨(R u85 Z1070 85),Z4488,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1834,Z5446,Z1834,Z1834⟩,⟨Z2659,(R Z6564 u98 98),Z2659,Z2659⟩⟩,⟨⟨Z498,Z3615,(R Z7241 u108 108),Z498⟩,⟨Z1254,Z4927,Z1254,Z1254⟩,⟨Z2130,(R Z5757 u120 120),Z2130,Z2130⟩,⟨Z2811,(R Z6757 u108 108),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z683 16),Z3826,Z7563,(R u16 Z683 16)⟩,⟨(R u91 Z1426 91),Z5082,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,Z5962,Z2329,Z2329⟩,⟨(R u121 Z2980 121),Z6875,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z888,(R Z4176 u120 120),Z888,Z888⟩,⟨(R u27 Z1554 27),Z5205,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2469 104),Z6116,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3201,(R Z6992 u98 98),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3258,(R Z7021 u108 108),(R u65 Z21 65)⟩,⟨Z931,Z4272,Z931,Z931⟩,⟨(R u16 Z1622 16),Z5301,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2560,Z6158,Z2560,Z2560⟩⟩,⟨⟨(R u8 Z261 8),Z3432,(R Z7135 u98 98),(R u8 Z261 8)⟩,⟨(R u85 Z1127 85),Z4580,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1901 101),Z5491,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2688,Z6670,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z555 91),Z3668,(R Z7313 u108 108),(R u91 Z555 91)⟩,⟨Z1351,Z5012,Z1351,Z1351⟩,⟨Z2207,Z5804,Z2207,Z2207⟩,⟨Z2864,Z6797,Z2864,Z2864⟩⟩,⟨⟨(R Z719 u80 80),Z3873,(R Z7736 u98 98),(R Z719 u80 80)⟩,⟨Z1503,Z5128,Z1503,Z1503⟩,⟨Z2368,Z6029,Z2368,Z2368⟩,⟨Z3093,Z6899,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3275,Z7037,(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z4352,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1733,Z5358,Z1733,Z1733⟩,⟨Z2594,Z6290,Z2594,Z2594⟩⟩,⟨⟨(R u8 Z354 8),Z3515,Z7159,(R u8 Z354 8)⟩,⟨Z1168,Z4644,Z1168,Z1168⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5602,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6720,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3746,(R Z7380 u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1381 91),(R Z5038 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2237,(R Z5843 u120 120),Z2237,Z2237⟩,⟨(R u121 Z2936 121),Z6838,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z770,Z4068,(R Z7763 u98 98),Z770⟩,⟨Z1524,Z5158,Z1524,Z1524⟩,⟨Z2406,(R Z6074 u108 108),Z2406,Z2406⟩,⟨(R u121 Z3142 121),(R Z6922 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3297,(R Z7061 u108 108),(R u1 Z104 1)⟩,⟨Z1025,Z4432,Z1025,Z1025⟩,⟨Z1814,Z5409,Z1814,Z1814⟩,⟨Z2647,(R Z6536 u98 98),Z2647,Z2647⟩⟩,⟨⟨Z475,Z3578,(R Z7178 u98 98),Z475⟩,⟨(R u85 Z1190 85),(R Z4712 u120 120),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u57 Z2076 57),Z5731,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2777,(R Z6741 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z671,Z3799,(R Z7528 u98 98),Z671⟩,⟨(R u27 Z1398 27),Z5065,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),(R Z5869 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),(R Z6863 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4124,(R Z7820 u108 108),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1541,Z5181,Z1541,Z1541⟩,⟨Z2435,Z6092,Z2435,Z2435⟩,⟨Z3186,Z6956,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z175,Z3359,Z7094,Z175⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4508,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1854,Z5453,Z1854,Z1854⟩,⟨Z2663,(R Z6576 u108 108),Z2663,Z2663⟩⟩,⟨⟨Z504,Z3632,(R Z7251 u98 98),Z504⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4934,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2140,Z5774,Z2140,Z2140⟩,⟨Z2824,Z6761,Z2824,Z2824⟩⟩,⟨⟨(R u16 Z687 16),Z3832,(R Z7691 u98 98),(R u16 Z687 16)⟩,⟨(R u91 Z1430 91),Z5086,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2339,Z5976,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6879,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z901,Z4192,Z901,Z901⟩,⟨(R u27 Z1564 27),Z5219,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),(R Z6129 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3205,(R Z6997 u98 98),Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3210,Z7003,(R u1 Z4 1)⟩,⟨Z911,Z4224,Z911,Z911⟩,⟨(R u91 Z1580 91),Z5270,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z6134,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z183,Z3378,Z7123,Z183⟩,⟨Z1095,Z4528,Z1095,Z1095⟩,⟨(R u37 Z1876 37),Z5471,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2668,Z6600,Z2668,Z2668⟩⟩,⟨⟨Z510,Z3641,Z7263,Z510⟩,⟨Z1307,Z4946,Z1307,Z1307⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5783 u120 120),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2845,(R Z6769 u98 98),Z2845,Z2845⟩⟩,⟨⟨Z702,Z3841,Z7701,Z702⟩,⟨(R u85 Z1475 85),(R Z5098 u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2350,Z6006,Z2350,Z2350⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6884,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3264,Z7026,(R u65 Z27 65)⟩,⟨Z936,Z4296,Z936,Z936⟩,⟨(R u88 Z1643 88),Z5312,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2574,Z6166,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3446,Z7141,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1132 88),Z4600,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1913 37),Z5497,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2697,Z6684,Z2697,Z2697⟩⟩,⟨⟨(R u16 Z576 16),Z3715,(R Z7346 u108 108),(R u16 Z576 16)⟩,⟨Z1356,Z5021,Z1356,Z1356⟩,⟨(R Z2221 u108 108),(R Z5813 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6803,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u16 Z726 16),Z3879,(R (R Z7748 u98 98) u108 108),(R u16 Z726 16)⟩,⟨Z1508,Z5136,Z1508,Z1508⟩,⟨(R Z2379 u102 102),Z6038,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3102 u108 108),(R Z6907 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3280,(R Z7046 u108 108),(R u65 Z62 65)⟩,⟨Z1005,Z4372,Z1005,Z1005⟩,⟨Z1765,Z5377,Z1765,Z1765⟩,⟨Z2613,Z6386,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z408 1),Z3543,Z7164,(R u1 Z408 1)⟩,⟨(R u88 (R u85 Z1175 85) 88),Z4668,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R u101 Z1997 101),Z5693,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6726,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z642,Z3753,Z7386,Z642⟩,⟨(R u91 Z1387 91),(R Z5047 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2244,Z5851,Z2244,Z2244⟩,⟨(R u121 Z2941 121),(R Z6844 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4087,(R Z7777 u108 108),(R Z775 u80 80)⟩,⟨Z1530,Z5164,Z1530,Z1530⟩,⟨Z2414,Z6079,Z2414,Z2414⟩,⟨Z3158,Z6928,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3309,Z7066,(R u65 Z125 65)⟩,⟨Z1030,Z4452,Z1030,Z1030⟩,⟨Z1821,(R Z5414 u120 120),Z1821,Z1821⟩,⟨Z2652,(R Z6552 u98 98),Z2652,Z2652⟩⟩,⟨⟨Z484,Z3596,(R Z7208 u108 108),Z484⟩,⟨(R u88 Z1238 88),Z4732,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u121 Z2106 121),(R Z5747 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6746,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z676,Z3816,(R Z7548 u108 108),Z676⟩,⟨(R u27 Z1403 27),Z5071,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),Z5953,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),(R Z6868 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4144,(R Z7829 u108 108),(R u65 Z859 65)⟩,⟨Z1546,(R Z5188 u120 120),Z1546,Z1546⟩,⟨(R u16 Z2442 16),Z6100,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3194,(R Z6985 u108 108),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3220,Z7007,(R u1 Z9 1)⟩,⟨Z922,Z4244,Z922,Z922⟩,⟨(R u91 Z1590 91),Z5279,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2542,Z6148,Z2542,Z2542⟩⟩,⟨⟨(R Z190 u72 72),Z3385,Z7127,(R Z190 u72 72)⟩,⟨Z1115,Z4544,Z1115,Z1115⟩,⟨(R u37 Z1885 37),Z5479,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2675,(R Z6642 u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u27 Z531 27),Z3647,(R Z7276 u108 108),(R u27 Z531 27)⟩,⟨Z1329,Z4960,Z1329,Z1329⟩,⟨Z2171,(R Z5792 u120 120),Z2171,Z2171⟩,⟨(R Z2854 u120 120),Z6774,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z706,Z3860,(R Z7715 u108 108),Z706⟩,⟨Z1483,Z5106,Z1483,Z1483⟩,⟨Z2354,Z6017,Z2354,Z2354⟩,⟨Z3069,(R Z6891 u98 98),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3268,Z7030,(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z964 91),Z4312,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5322,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,(R Z6206 u108 108),Z2585,Z2585⟩⟩,⟨⟨(R u8 Z305 8),Z3472,(R Z7152 u108 108),(R u8 Z305 8)⟩,⟨(R u88 Z1136 88),Z4616,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1969 37),(R Z5504 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2703 37),Z6704,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z589,Z3726,(R (R Z7355 u98 98) u108 108),Z589⟩,⟨(R u27 Z1364 27),Z5026,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2226,Z5822,Z2226,Z2226⟩,⟨(R u57 Z2929 57),Z6830,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z739,Z3883,(R (R Z7752 u98 98) u108 108),Z739⟩,⟨Z1512,Z5148,Z1512,Z1512⟩,⟨Z2388,Z6058,Z2388,Z2388⟩,⟨(R u57 Z3111 57),Z6912,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3284,Z7050,(R u65 Z67 65)⟩,⟨(R Z1014 u24 24),Z4404,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1788,Z5400,Z1788,Z1788⟩,⟨Z2632,(R Z6494 u98 98),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z441 65),Z3568,Z7168,(R u65 Z441 65)⟩,⟨(R u88 Z1180 88),Z4684,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u104 Z2042 104),Z5700,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2764,Z6730,Z2764,Z2764⟩⟩,⟨⟨Z654,Z3763,Z7395,Z654⟩,⟨(R u91 Z1391 91),Z5055,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2249,Z5856,Z2249,Z2249⟩,⟨(R u121 Z2945 121),(R Z6849 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4096,(R Z7781 u108 108),(R u16 Z783 16)⟩,⟨Z1534,Z5172,Z1534,Z1534⟩,⟨Z2420,Z6083,Z2420,Z2420⟩,⟨Z3173,Z6948,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,Z7086,(R u65 Z130 65)⟩,⟨(R u88 Z1034 88),Z4468,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1828,(R Z5439 u120 120),Z1828,Z1828⟩,⟨Z2656,(R Z6560 u98 98),Z2656,Z2656⟩⟩,⟨⟨Z489,Z3604,Z7212,Z489⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z4922,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2118,Z5751,Z2118,Z2118⟩,⟨(R (R Z2805 u102 102) u120 120),Z6753,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z680,Z3822,Z7557,Z680⟩,⟨(R u91 Z1423 91),Z5078,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),Z5957,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),Z6872,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4164,Z7849,(R u65 Z872 65)⟩,⟨Z1551,Z5192,Z1551,Z1551⟩,⟨(R u16 Z2451 16),Z6104,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3198,Z6989,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3245,(R Z7018 u108 108),(R u1 Z16 1)⟩,⟨Z927,Z4260,Z927,Z927⟩,⟨(R u91 Z1597 91),Z5295,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2554,Z6154,Z2554,Z2554⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3415,(R Z7132 u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u88 (R u85 Z1124 85) 88),Z4568,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨(R u101 Z1896 101),Z5486,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2682,(R Z6652 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z548 91),Z3663,Z7281,(R u91 Z548 91)⟩,⟨Z1345,(R Z4987 u120 120),Z1345,Z1345⟩,⟨Z2179,Z5799,Z2179,Z2179⟩,⟨Z2858,Z6778,Z2858,Z2858⟩⟩,⟨⟨Z716,Z3864,Z7726,Z716⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨Z2359,Z6021,Z2359,Z2359⟩,⟨Z3075,Z6896,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3272,Z7034,(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z4340,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5326,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2591 u98 98),Z6225,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3509,(R Z7156 u108 108),(R (R Z349 u69 69) u72 72)⟩,⟨Z1140,Z4632,Z1140,Z1140⟩,⟨(R u37 Z1973 37),Z5508,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2729 101),Z6714,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3742,Z7365,(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1378 91),(R Z5032 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2233,(R Z5834 u120 120),Z2233,Z2233⟩,⟨(R u121 Z2933 121),Z6835,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z765,Z3888,(R Z7757 u98 98),Z765⟩,⟨Z1517,(R Z5153 u120 120),Z1517,Z1517⟩,⟨Z2401,Z6066,Z2401,Z2401⟩,⟨(R u121 Z3136 121),Z6916,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3293,Z7057,(R u1 Z92 1)⟩,⟨Z1019,Z4420,Z1019,Z1019⟩,⟨Z1811,Z5406,Z1811,Z1811⟩,⟨Z2644,Z6512,Z2644,Z2644⟩⟩,⟨⟨Z459,Z3574,Z7172,Z459⟩,⟨(R u88 Z1184 88),Z4700,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),Z5722,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,⟨Z2774,Z6737,Z2774,Z2774⟩⟩,⟨⟨(R Z668 u69 69),Z3784,(R (R Z7524 u98 98) u108 108),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z5062,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2284 37),Z5861,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2949 57),Z6853,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4112,Z7793,(R u16 (R u8 Z788 8) 16)⟩,⟨Z1538,Z5178,Z1538,Z1538⟩,⟨Z2431,Z6087,Z2431,Z2431⟩,⟨Z3180,Z6953,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3337,Z7091,(R u8 Z160 8)⟩,⟨(R u85 Z1077 85),Z4496,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1838,(R Z5450 u120 120),Z1838,Z1838⟩,⟨Z2660,(R Z6566 u98 98),Z2660,Z2660⟩⟩,⟨⟨Z499,Z3616,Z7242,Z499⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4928,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2132,Z5763,Z2132,Z2132⟩,⟨Z2813,Z6758,Z2813,Z2813⟩⟩,⟨⟨(R u16 Z684 16),Z3828,Z7564,(R u16 Z684 16)⟩,⟨(R u91 Z1427 91),Z5083,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2330,Z5966,Z2330,Z2330⟩,⟨(R u121 Z2981 121),Z6876,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z894,Z4180,Z894,Z894⟩,⟨(R u27 Z1558 27),Z5213,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u104 Z2475 104),Z6125,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3202,(R (R Z6994 u98 98) u108 108),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3259,Z7022,(R u65 Z22 65)⟩,⟨Z932,Z4280,Z932,Z932⟩,⟨(R Z1628 u24 24),Z5305,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2563,Z6160,Z2563,Z2563⟩⟩,⟨⟨Z272,Z3437,(R Z7136 u98 98),Z272⟩,⟨(R u85 Z1128 85),Z4584,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5493,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2689,Z6672,Z2689,Z2689⟩⟩,⟨⟨(R u91 Z557 91),Z3670,Z7315,(R u91 Z557 91)⟩,⟨Z1352,Z5015,Z1352,Z1352⟩,⟨Z2214,Z5805,Z2214,Z2214⟩,⟨Z2870,(R Z6799 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R Z720 u80 80),Z3874,(R Z7737 u98 98),(R Z720 u80 80)⟩,⟨Z1504,Z5129,Z1504,Z1504⟩,⟨Z2371,Z6030,Z2371,Z2371⟩,⟨Z3096,Z6900,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3276,Z7039,(R u1 Z42 1)⟩,⟨(R u91 Z982 91),(R Z4356 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1734,(R Z5359 u120 120),Z1734,Z1734⟩,⟨Z2595,(R Z6362 u98 98),Z2595,Z2595⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3534,Z7160,(R u16 (R u8 Z355 8) 16)⟩,⟨(R (R Z1169 u21 21) u24 24),Z4648,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5624,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u101 Z2738 101),(R Z6721 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3747,(R Z7381 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1382 91),Z5039,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2238,(R Z5847 u120 120),Z2238,Z2238⟩,⟨(R u121 Z2937 121),(R Z6839 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4072,(R Z7764 u98 98),(R Z771 u80 80)⟩,⟨Z1526,Z5159,Z1526,Z1526⟩,⟨Z2407,(R Z6075 u108 108),Z2407,Z2407⟩,⟨(R u121 Z3143 121),Z6923,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3300,Z7062,(R u65 Z115 65)⟩,⟨(R u88 Z1026 88),Z4436,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1815,Z5410,Z1815,Z1815⟩,⟨Z2648,(R (R Z6542 u98 98) u108 108),Z2648,Z2648⟩⟩,⟨⟨Z478,Z3579,(R Z7181 u108 108),Z478⟩,⟨Z1193,(R Z4716 u120 120),Z1193,Z1193⟩,⟨Z2086,(R Z5734 u120 120),Z2086,Z2086⟩,⟨Z2778,Z6742,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z672 16),Z3810,(R Z7532 u108 108),(R u16 Z672 16)⟩,⟨(R u27 Z1399 27),Z5066,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2299,(R Z5870 u120 120),Z2299,Z2299⟩,⟨(R u57 Z2953 57),(R Z6864 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4128,(R Z7821 u108 108),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1542,(R Z5183 u120 120),Z1542,Z1542⟩,⟨Z2436,Z6093,Z2436,Z2436⟩,⟨Z3187,Z6957,Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z176,Z3372,(R Z7118 u98 98),Z176⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4512,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z1863 104),Z5458,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2664,Z6582,Z2664,Z2664⟩⟩,⟨⟨Z506,Z3633,(R Z7253 u98 98),Z506⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4935,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2150,(R Z5775 u120 120),Z2150,Z2150⟩,⟨Z2827,Z6762,Z2827,Z2827⟩⟩,⟨⟨Z688,Z3833,(R Z7693 u98 98),Z688⟩,⟨Z1446,Z5089,Z1446,Z1446⟩,⟨Z2341,(R Z5990 u98 98),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6880,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z905,Z4196,Z905,Z905⟩,⟨(R u27 Z1565 27),Z5233,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2499 57),(R Z6130 u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3206,(R Z6998 u98 98),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,Z7004,(R u1 Z5 1)⟩,⟨Z914,Z4232,Z914,Z914⟩,⟨(R u91 Z1584 91),Z5271,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),(R Z6142 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z187,Z3380,Z7124,Z187⟩,⟨Z1112,Z4532,Z1112,Z1112⟩,⟨(R u37 Z1878 37),Z5473,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2670,(R Z6630 u108 108),Z2670,Z2670⟩⟩,⟨⟨Z511,Z3642,(R Z7272 u108 108),Z511⟩,⟨Z1321,Z4949,Z1321,Z1321⟩,⟨(R Z2168 u98 98),(R Z5785 u120 120),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2847,Z6770,Z2847,Z2847⟩⟩,⟨⟨Z703,Z3854,Z7702,Z703⟩,⟨Z1476,Z5099,Z1476,Z1476⟩,⟨Z2351,Z6008,Z2351,Z2351⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6885,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3265,Z7027,(R u65 Z31 65)⟩,⟨(R u27 Z941 27),(R Z4300 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u88 Z1647 88),Z5315,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2578,(R Z6194 u98 98),Z2578,Z2578⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3449,Z7142,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u88 Z1133 88),Z4604,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z1914 37),(R Z5499 u120 120),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2698 u120 120),Z6690,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u16 Z578 16),Z3716,Z7347,(R u16 Z578 16)⟩,⟨Z1357,Z5022,Z1357,Z1357⟩,⟨Z2222,Z5816,Z2222,Z2222⟩,⟨(R u57 Z2915 57),Z6804,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 Z728 16),Z3880,(R (R Z7749 u98 98) u108 108),(R u16 Z728 16)⟩,⟨Z1509,Z5137,Z1509,Z1509⟩,⟨(R Z2380 u102 102),Z6040,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3103 u108 108),Z6908,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3281,Z7047,(R u65 Z63 65)⟩,⟨(R Z1011 u24 24),Z4380,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1773,(R Z5378 u120 120),Z1773,Z1773⟩,⟨Z2616,Z6388,Z2616,Z2616⟩⟩,⟨⟨(R u1 Z411 1),Z3563,Z7165,(R u1 Z411 1)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z4672,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R u101 Z1998 101),Z5695,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2753,Z6727,Z2753,Z2753⟩⟩,⟨⟨Z643,Z3754,Z7389,Z643⟩,⟨(R u91 Z1388 91),(R Z5051 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2245,(R Z5853 u120 120),Z2245,Z2245⟩,⟨(R u121 Z2942 121),(R Z6845 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4088,(R Z7778 u108 108),(R u16 Z778 16)⟩,⟨Z1531,Z5165,Z1531,Z1531⟩,⟨Z2415,Z6080,Z2415,Z2415⟩,⟨Z3160,Z6929,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3311 u120 120),Z7067,(R u65 Z126 65)⟩,⟨Z1031,(R Z4456 u120 120),Z1031,Z1031⟩,⟨Z1822,Z5428,Z1822,Z1822⟩,⟨Z2653,(R Z6554 u98 98),Z2653,Z2653⟩⟩,⟨⟨Z485,Z3598,Z7209,Z485⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4904,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u121 Z2109 121),(R Z5748 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6747,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z677,Z3817,(R Z7549 u108 108),Z677⟩,⟨(R u27 Z1404 27),Z5072,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),Z5954,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),Z6869,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4148,(R Z7830 u108 108),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1548,(R Z5189 u120 120),Z1548,Z1548⟩,⟨(R u16 Z2445 16),Z6101,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3195,Z6986,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3233,Z7008,(R u1 Z10 1)⟩,⟨Z924,Z4248,Z924,Z924⟩,⟨(R u91 Z1591 91),Z5286,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2547,Z6150,Z2547,Z2547⟩⟩,⟨⟨Z191,Z3390,(R Z7128 u98 98),Z191⟩,⟨(R Z1121 u24 24),Z4548,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u37 Z1888 37),Z5480,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2676,(R Z6644 u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u91 Z541 91),Z3649,(R Z7277 u108 108),(R u91 Z541 91)⟩,⟨Z1330,(R Z4975 u120 120),Z1330,Z1330⟩,⟨Z2172,Z5793,Z2172,Z2172⟩,⟨(R Z2855 u120 120),Z6775,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z707,Z3861,(R Z7716 u108 108),Z707⟩,⟨(R u85 Z1487 85),Z5112,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2355,Z6018,Z2355,Z2355⟩,⟨Z3072,Z6892,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z35,Z3269,Z7031,Z35⟩,⟨(R u91 Z967 91),Z4320,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5323 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2588 u98 98),Z6210,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u8 Z308 8),Z3489,(R Z7153 u108 108),(R u8 Z308 8)⟩,⟨(R u88 Z1137 88),Z4620,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u37 Z1970 37),(R Z5505 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2706 37),Z6706,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z593,Z3727,(R Z7357 u98 98),Z593⟩,⟨(R u27 Z1371 27),Z5027,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2227,(R Z5824 u120 120),Z2227,Z2227⟩,⟨(R u121 Z2930 121),(R Z6832 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z761,Z3884,(R (R Z7753 u98 98) u108 108),Z761⟩,⟨Z1513,Z5150,Z1513,Z1513⟩,⟨Z2389,Z6060,Z2389,Z2389⟩,⟨(R u57 Z3112 57),Z6913,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3289,Z7051,(R u65 Z69 65)⟩,⟨(R Z1015 u24 24),(R Z4408 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1791,Z5403,Z1791,Z1791⟩,⟨Z2633,(R Z6496 u98 98),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z443 65),Z3569,Z7169,(R u65 Z443 65)⟩,⟨(R u88 Z1181 88),Z4688,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z5708,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨Z2766,Z6731,Z2766,Z2766⟩⟩,⟨⟨Z660,Z3775,(R Z7512 u98 98),Z660⟩,⟨(R u91 Z1392 91),Z5056,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,(R Z5857 u120 120),Z2276,Z2276⟩,⟨Z2946,Z6850,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),Z4100,Z7783,(R u16 Z784 16)⟩,⟨Z1535,(R Z5174 u120 120),Z1535,Z1535⟩,⟨Z2421,Z6084,Z2421,Z2421⟩,⟨Z3174,(R Z6949 u98 98),Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z139,Z3321,(R Z7088 u108 108),Z139⟩,⟨Z1035,Z4472,Z1035,Z1035⟩,⟨Z1832,Z5443,Z1832,Z1832⟩,⟨Z2657,(R Z6561 u98 98),Z2657,Z2657⟩⟩,⟨⟨Z496,Z3613,Z7213,Z496⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z4924,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z2128,Z5752,Z2128,Z2128⟩,⟨Z2806,(R Z6754 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z681,Z3823,Z7561,Z681⟩,⟨(R u91 Z1424 91),Z5079,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),Z5958,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),Z6873,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4168,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1552,Z5193,Z1552,Z1552⟩,⟨(R u16 Z2454 16),Z6113,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3199,Z6990,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3246,(R Z7019 u108 108),(R u1 Z18 1)⟩,⟨Z929,Z4264,Z929,Z929⟩,⟨(R u91 Z1598 91),(R Z5299 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2557,Z6155,Z2557,Z2557⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3417,(R Z7133 u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u88 (R u85 Z1125 85) 88),Z4572,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,⟨(R u101 Z1898 101),Z5488,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2683,Z6658,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z550 91),Z3665,Z7285,(R u91 Z550 91)⟩,⟨Z1347,Z4993,Z1347,Z1347⟩,⟨Z2193,Z5802,Z2193,Z2193⟩,⟨Z2860,Z6795,Z2860,Z2860⟩⟩,⟨⟨Z717,Z3866,(R (R Z7734 u98 98) u108 108),Z717⟩,⟨Z1501,(R Z5123 u120 120),Z1501,Z1501⟩,⟨Z2361,Z6026,Z2361,Z2361⟩,⟨Z3076,Z6897,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3273,Z7035,(R u1 Z39 1)⟩,⟨(R u91 Z977 91),Z4344,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5334,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2592 u98 98),(R Z6254 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3510,(R Z7157 u108 108),(R (R Z350 u69 69) u72 72)⟩,⟨Z1141,(R Z4636 u120 120),Z1141,Z1141⟩,⟨(R u37 Z1974 37),Z5574,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2732 101),Z6715,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3743,(R Z7377 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1379 91),Z5033,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2235,(R Z5839 u120 120),Z2235,Z2235⟩,⟨(R u121 Z2934 121),Z6836,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z766,Z3891,(R Z7759 u98 98),Z766⟩,⟨Z1518,Z5154,Z1518,Z1518⟩,⟨Z2403,Z6068,Z2403,Z2403⟩,⟨(R u121 Z3137 121),Z6918,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3294,(R Z7058 u98 98),(R u1 Z101 1)⟩,⟨(R u88 Z1021 88),Z4424,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1812,Z5407,Z1812,Z1812⟩,⟨Z2645,Z6528,Z2645,Z2645⟩⟩,⟨⟨Z471,Z3575,Z7174,Z471⟩,⟨(R u85 Z1186 85),Z4704,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z5723,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨Z2775,(R Z6738 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R Z669 u69 69),Z3786,(R Z7525 u98 98),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),Z5063,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),(R Z5863 u120 120),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2950 57),Z6854,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z789 16),Z4116,(R Z7818 u108 108),(R u16 Z789 16)⟩,⟨Z1539,(R Z5179 u120 120),Z1539,Z1539⟩,⟨Z2433,Z6088,Z2433,Z2433⟩,⟨Z3181,Z6954,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z161,Z3339,Z7092,Z161⟩,⟨(R u85 Z1079 85),(R Z4500 u120 120),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 Z1850 104),Z5451,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2661,(R Z6568 u98 98),Z2661,Z2661⟩⟩,⟨⟨Z500,Z3619,Z7247,Z500⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4930,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2135,Z5765,Z2135,Z2135⟩,⟨Z2815,Z6759,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z685 16),Z3829,(R Z7688 u98 98),(R u16 Z685 16)⟩,⟨(R u91 Z1428 91),(R Z5084 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,Z5968,Z2332,Z2332⟩,⟨(R u121 Z2982 121),Z6877,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z896,Z4184,Z896,Z896⟩,⟨(R u27 Z1559 27),Z5216,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6126,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3203,(R Z6995 u98 98),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3260,Z7023,(R u65 Z23 65)⟩,⟨Z933,Z4284,Z933,Z933⟩,⟨(R u88 Z1634 88),(R Z5307 u120 120),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2565,Z6161,Z2565,Z2565⟩⟩,⟨⟨Z290,Z3441,(R Z7138 u108 108),Z290⟩,⟨(R u85 Z1129 85),Z4588,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1910 37),Z5494,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2693,Z6676,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z558 91),Z3697,Z7316,(R u91 Z558 91)⟩,⟨Z1353,Z5016,Z1353,Z1353⟩,⟨(R Z2217 u108 108),(R Z5807 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2881 u24 24),Z6800,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z721 u80 80),Z3875,(R Z7738 u98 98),(R Z721 u80 80)⟩,⟨Z1505,Z5133,Z1505,Z1505⟩,⟨Z2374,Z6031,Z2374,Z2374⟩,⟨(R Z3099 u108 108),Z6901,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3277,Z7042,(R u1 Z43 1)⟩,⟨Z985,Z4360,Z985,Z985⟩,⟨Z1735,Z5360,Z1735,Z1735⟩,⟨Z2600,(R Z6363 u98 98),Z2600,Z2600⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3536,Z7161,(R u16 (R u8 Z358 8) 16)⟩,⟨(R (R Z1170 u21 21) u24 24),Z4652,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5641,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u101 Z2740 101),Z6722,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z618,Z3749,(R Z7382 u108 108),Z618⟩,⟨(R u91 Z1383 91),Z5041,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2239,(R Z5848 u120 120),Z2239,Z2239⟩,⟨(R u121 Z2938 121),(R (R Z6841 u98 98) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4076,(R Z7765 u98 98),(R Z772 u80 80)⟩,⟨Z1527,(R Z5161 u120 120),Z1527,Z1527⟩,⟨Z2409,(R Z6076 u108 108),Z2409,Z2409⟩,⟨(R u121 Z3144 121),(R Z6925 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3302,Z7063,(R u65 Z116 65)⟩,⟨(R u88 Z1027 88),Z4440,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1817,Z5411,Z1817,Z1817⟩,⟨Z2649,(R (R Z6544 u98 98) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z480,Z3589,Z7182,Z480⟩,⟨(R u88 Z1228 88),(R Z4720 u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2093 121),Z5735,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2779,Z6743,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z673 16),Z3811,Z7535,(R u16 Z673 16)⟩,⟨(R u27 Z1400 27),Z5067,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),(R Z5871 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2954 57),(R Z6865 u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4132,(R Z7822 u108 108),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1543,Z5184,Z1543,Z1543⟩,⟨Z2438,Z6094,Z2438,Z2438⟩,⟨Z3188,Z6958,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z177,Z3373,Z7119,Z177⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4516,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5467,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2665,Z6590,Z2665,Z2665⟩⟩,⟨⟨Z507,Z3635,(R Z7254 u98 98),Z507⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4942,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2162,Z5776,Z2162,Z2162⟩,⟨Z2829,Z6763,Z2829,Z2829⟩⟩,⟨⟨Z689,Z3835,(R Z7694 u98 98),Z689⟩,⟨Z1447,Z5090,Z1447,Z1447⟩,⟨Z2342,(R Z5992 u98 98),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6881,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z906,Z4204,Z906,Z906⟩,⟨(R u27 Z1566 27),Z5261,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R Z6131 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3207,(R Z6999 u98 98),Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3213,Z7005,(R u1 Z6 1)⟩,⟨Z918,Z4236,Z918,Z918⟩,⟨(R u91 Z1585 91),Z5272,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R Z6144 u108 108),Z2537,Z2537⟩⟩,⟨⟨(R Z188 u72 72),Z3382,Z7125,(R Z188 u72 72)⟩,⟨Z1113,Z4536,Z1113,Z1113⟩,⟨(R u37 Z1879 37),(R Z5477 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2672,(R Z6636 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z512,Z3644,(R Z7273 u108 108),Z512⟩,⟨Z1324,Z4957,Z1324,Z1324⟩,⟨(R (R Z2169 u98 98) u108 108),Z5789,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2850,(R Z6772 u108 108),Z2850,Z2850⟩⟩,⟨⟨Z704,Z3858,Z7704,Z704⟩,⟨(R u85 Z1481 85),Z5100,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2352,Z6014,Z2352,Z2352⟩,⟨Z3052,Z6887,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3266,Z7028,(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z4304,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u88 Z1650 88),Z5318,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2580,(R Z6196 u98 98),Z2580,Z2580⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3469,Z7143,(R (R Z298 u69 69) u102 102)⟩,⟨(R u88 Z1134 88),(R Z4608 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1915 37),Z5500,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2699 u120 120),Z6696,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z580,Z3722,Z7349,Z580⟩,⟨Z1358,Z5023,Z1358,Z1358⟩,⟨Z2224,Z5818,Z2224,Z2224⟩,⟨(R u57 Z2916 57),Z6805,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z732 16),Z3881,(R (R Z7750 u98 98) u108 108),(R u16 Z732 16)⟩,⟨Z1510,Z5139,Z1510,Z1510⟩,⟨(R Z2381 u102 102),Z6046,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3105,(R Z6910 u108 108),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3282,Z7048,(R u65 Z64 65)⟩,⟨(R Z1012 u24 24),Z4392,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1786,Z5379,Z1786,Z1786⟩,⟨Z2626,Z6390,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3564,Z7166,(R u65 Z434 65)⟩,⟨(R u88 (R u85 Z1177 85) 88),Z4676,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨(R u101 Z1999 101),Z5696,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2754,Z6728,Z2754,Z2754⟩⟩,⟨⟨Z644,Z3756,Z7390,Z644⟩,⟨(R u91 Z1389 91),(R Z5052 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2246,Z5854,Z2246,Z2246⟩,⟨(R u121 Z2943 121),(R Z6846 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4089,(R Z7779 u108 108),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1532,Z5170,Z1532,Z1532⟩,⟨Z2416,Z6081,Z2416,Z2416⟩,⟨Z3167,Z6930,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3312 u120 120),Z7084,(R u65 Z127 65)⟩,⟨(R u88 Z1032 88),Z4460,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1826,Z5431,Z1826,Z1826⟩,⟨Z2654,(R Z6556 u98 98),Z2654,Z2654⟩⟩,⟨⟨Z486,Z3599,Z7210,Z486⟩,⟨(R (R u88 Z1249 88) u120 120),Z4912,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2112,(R Z5749 u120 120),Z2112,Z2112⟩,⟨(R (R Z2803 u102 102) u120 120),Z6748,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z678,Z3820,(R Z7550 u108 108),Z678⟩,⟨(R u91 Z1421 91),Z5073,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z5955,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),Z6870,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4156,(R Z7831 u108 108),(R u65 Z866 65)⟩,⟨Z1549,Z5190,Z1549,Z1549⟩,⟨Z2447,Z6102,Z2447,Z2447⟩,⟨Z3196,Z6987,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3234,(R Z7016 u108 108),(R u1 Z12 1)⟩,⟨Z925,Z4252,Z925,Z925⟩,⟨(R u91 Z1592 91),Z5291,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2552,Z6152,Z2552,Z2552⟩⟩,⟨⟨(R Z192 u72 72),Z3412,(R (R Z7130 u98 98) u108 108),(R Z192 u72 72)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z4552,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u101 Z1894 101),(R Z5484 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2677,(R Z6646 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u91 Z544 91),Z3651,Z7279,(R u91 Z544 91)⟩,⟨Z1331,Z4982,Z1331,Z1331⟩,⟨Z2175,Z5796,Z2175,Z2175⟩,⟨(R Z2856 u120 120),Z6776,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z714,Z3862,(R Z7717 u108 108),Z714⟩,⟨(R u85 Z1493 85),Z5113,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2356,Z6019,Z2356,Z2356⟩,⟨Z3073,(R Z6894 u108 108),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3270,Z7032,(R u1 Z36 1)⟩,⟨(R u91 Z970 91),Z4328,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5324,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2589,Z6218,Z2589,Z2589⟩⟩,⟨⟨Z326,Z3495,(R Z7154 u108 108),Z326⟩,⟨Z1138,Z4624,Z1138,Z1138⟩,⟨(R u37 Z1971 37),Z5506,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2708 37),Z6708,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z605,Z3729,(R Z7358 u98 98),Z605⟩,⟨(R u27 Z1374 27),Z5028,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2229,Z5827,Z2229,Z2229⟩,⟨(R u121 Z2931 121),Z6833,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z763,Z3886,(R Z7755 u98 98),Z763⟩,⟨Z1514,Z5151,Z1514,Z1514⟩,⟨Z2392,(R Z6062 u98 98),Z2392,Z2392⟩,⟨(R u57 Z3118 57),Z6914,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z88,Z3290,Z7052,Z88⟩,⟨(R u88 Z1016 88),Z4412,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1799,(R Z5404 u120 120),Z1799,Z1799⟩,⟨Z2641,(R Z6506 u108 108),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z450 65),Z3570,Z7170,(R u65 Z450 65)⟩,⟨(R u88 Z1182 88),Z4692,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5716,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨Z2768,Z6732,Z2768,Z2768⟩⟩,⟨⟨(R Z665 u69 69),Z3776,(R Z7515 u108 108),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),Z5058,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2278 37),(R Z5858 u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2947 57),Z6851,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4104,Z7788,(R u16 (R u8 Z785 8) 16)⟩,⟨Z1536,Z5175,Z1536,Z1536⟩,⟨Z2429,Z6085,Z2429,Z2429⟩,⟨Z3176,Z6950,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z141,Z3326,Z7089,Z141⟩,⟨Z1039,Z4480,Z1039,Z1039⟩,⟨Z1833,Z5445,Z1833,Z1833⟩,⟨Z2658,(R Z6562 u98 98),Z2658,Z2658⟩⟩,⟨⟨Z497,Z3614,(R Z7238 u98 98),Z497⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z4926,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z2129,Z5755,Z2129,Z2129⟩,⟨Z2808,Z6755,Z2808,Z2808⟩⟩,⟨⟨(R u16 Z682 16),Z3824,Z7562,(R u16 Z682 16)⟩,⟨(R u91 Z1425 91),Z5080,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2325,Z5960,Z2325,Z2325⟩,⟨(R u121 Z2979 121),Z6874,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z883,Z4172,Z883,Z883⟩,⟨Z1553,Z5202,Z1553,Z1553⟩,⟨(R u104 Z2463 104),Z6114,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3200,Z6991,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3251,(R Z7020 u108 108),(R u65 Z19 65)⟩,⟨Z930,Z4268,Z930,Z930⟩,⟨Z1606,Z5300,Z1606,Z1606⟩,⟨Z2558,Z6156,Z2558,Z2558⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3420,(R Z7134 u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1126 85),(R Z4576 u120 120),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1899 101),(R Z5490 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2687,Z6668,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z554 91),Z3666,Z7290,(R u91 Z554 91)⟩,⟨Z1350,Z5003,Z1350,Z1350⟩,⟨Z2194,(R Z5803 u120 120),Z2194,Z2194⟩,⟨Z2861,(R Z6796 u98 98),Z2861,Z2861⟩⟩,⟨⟨(R Z718 u80 80),Z3868,(R Z7735 u98 98),(R Z718 u80 80)⟩,⟨Z1502,Z5127,Z1502,Z1502⟩,⟨Z2367,Z6028,Z2367,Z2367⟩,⟨Z3089,Z6898,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3274,Z7036,(R u1 Z40 1)⟩,⟨(R u91 Z979 91),Z4348,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z5357,Z1726,Z1726⟩,⟨(R Z2593 u98 98),(R Z6256 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z352 u69 69),Z3512,Z7158,(R Z352 u69 69)⟩,⟨Z1148,Z4640,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5587,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u101 Z2734 101),Z6717,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z615 u108 108),Z3745,(R Z7378 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1380 91),Z5035,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2236,Z5840,Z2236,Z2236⟩,⟨(R u121 Z2935 121),Z6837,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z768,Z4052,(R Z7761 u98 98),Z768⟩,⟨Z1520,Z5157,Z1520,Z1520⟩,⟨Z2404,(R Z6073 u108 108),Z2404,Z2404⟩,⟨(R u121 Z3138 121),Z6921,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3296,Z7059,(R u1 Z103 1)⟩,⟨(R u88 Z1022 88),Z4428,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1813,(R Z5408 u120 120),Z1813,Z1813⟩,⟨Z2646,(R Z6534 u98 98),Z2646,Z2646⟩⟩,⟨⟨Z472,Z3577,Z7177,Z472⟩,⟨(R u85 Z1188 85),Z4708,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u57 Z2067 57),Z5724,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2776,Z6739,Z2776,Z2776⟩⟩,⟨⟨(R Z670 u69 69),Z3787,(R Z7527 u98 98),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),Z5064,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),(R Z5865 u120 120),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2951 57),Z6855,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4120,(R Z7819 u108 108),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1540,Z5180,Z1540,Z1540⟩,⟨Z2434,Z6090,Z2434,Z2434⟩,⟨Z3183,Z6955,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z165,Z3341,Z7093,Z165⟩,⟨(R u85 Z1086 85),Z4504,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u104 Z1851 104),Z5452,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2662,(R Z6574 u108 108),Z2662,Z2662⟩⟩,⟨⟨Z501,Z3620,(R (R Z7250 u98 98) u108 108),Z501⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4931,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2138,Z5769,Z2138,Z2138⟩,⟨Z2817,Z6760,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z686 16),Z3830,(R (R Z7690 u98 98) u108 108),(R u16 Z686 16)⟩,⟨(R u91 Z1429 91),Z5085,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2335,Z5974,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6878,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z898,Z4188,Z898,Z898⟩,⟨(R u27 Z1560 27),(R Z5218 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2488,Z6128,Z2488,Z2488⟩,⟨Z3204,(R Z6996 u98 98),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3262,Z7024,(R u65 Z25 65)⟩,⟨Z934,Z4288,Z934,Z934⟩,⟨Z1636,(R Z5308 u120 120),Z1636,Z1636⟩,⟨Z2568,Z6162,Z2568,Z2568⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3443,Z7139,(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),Z4596,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1911 37),(R Z5495 u120 120),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2695 u120 120),Z6680,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z565,Z3708,Z7318,Z565⟩,⟨Z1354,Z5018,Z1354,Z1354⟩,⟨(R Z2219 u108 108),(R Z5811 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6801,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z723 u80 80),Z3876,(R Z7739 u98 98),(R Z723 u80 80)⟩,⟨Z1506,(R Z5134 u120 120),Z1506,Z1506⟩,⟨(R Z2376 u102 102),Z6032,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3100,Z6903,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3278,(R Z7043 u98 98),(R u1 Z44 1)⟩,⟨Z989,Z4364,Z989,Z989⟩,⟨Z1736,Z5361,Z1736,Z1736⟩,⟨Z2601,(R Z6364 u98 98),Z2601,Z2601⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3538,Z7162,(R u16 (R u8 Z364 8) 16)⟩,⟨(R (R Z1172 u21 21) u24 24),(R Z4660 u120 120),(R (R Z1172 u21 21) u24 24),(R (R Z1172 u21 21) u24 24)⟩,⟨(R u101 Z1995 101),Z5651,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6724 u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z621,Z3750,Z7383,Z621⟩,⟨(R u91 Z1384 91),(R Z5043 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,(R Z5849 u120 120),Z2242,Z2242⟩,⟨(R u121 Z2939 121),(R Z6842 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4080,(R Z7766 u98 98),(R Z773 u80 80)⟩,⟨Z1528,Z5162,Z1528,Z1528⟩,⟨Z2411,Z6077,Z2411,Z2411⟩,⟨(R u121 Z3150 121),Z6926,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3303,Z7064,(R u65 Z117 65)⟩,⟨(R u88 Z1028 88),Z4444,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1818,(R Z5412 u120 120),Z1818,Z1818⟩,⟨Z2650,(R Z6546 u98 98),Z2650,Z2650⟩⟩,⟨⟨Z481,Z3591,Z7183,Z481⟩,⟨(R u88 Z1229 88),Z4724,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u121 Z2096 121),Z5736,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2784,Z6744,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z674 16),Z3813,Z7536,(R u16 Z674 16)⟩,⟨(R u27 Z1401 27),(R Z5069 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z5872,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),(R Z6866 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z800 16),Z4136,(R Z7825 u108 108),(R u16 Z800 16)⟩,⟨Z1544,Z5185,Z1544,Z1544⟩,⟨(R u16 Z2439 16),Z6096,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3192,(R Z6982 u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z181,Z3375,(R Z7121 u108 108),Z181⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4520,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1873 37),(R Z5469 u120 120),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2666,Z6594,Z2666,Z2666⟩⟩,⟨⟨Z508,Z3637,(R Z7255 u98 98),Z508⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4943,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5779 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2830,Z6765,Z2830,Z2830⟩⟩,⟨⟨Z690,Z3837,(R Z7695 u98 98),Z690⟩,⟨(R Z1469 u21 21),Z5091,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2345,Z5994,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6882,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z908,Z4212,Z908,Z908⟩,⟨(R u27 Z1571 27),Z5262,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),(R Z6132 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3208,(R Z7000 u98 98),Z3208,Z3208⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39856 ok39856)
