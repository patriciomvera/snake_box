import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s38783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 76973196640268) (lf 57349)) (node (lf 8117288054694580748428) (lf 900827139401121836) (lf 999889284209819684) (lf 8117288054694580748428)) (node (lf 1548349) (lf 8265096195010743402526) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 1112479277846396948) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 40134926082057) (lf 3350935) (lf 846754802653691918) (lf 40134926082057)) (node (lf 123708011454617) (lf 1035935129564659776) (lf 108859033976902) (lf 123708011454617)) (node (lf 17114325179) (lf 9298023798844391161900) (lf 17114325179) (lf 17114325179)) (node (lf 134155788370084) (lf 16576790616) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 46732801187861) (lf 3309935) (lf 81370840498196) (lf 46732801187861)) (node (lf 92919941079177) (lf 1144052856904466556) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 9371846811632964010042) (lf 1794255) (lf 1794255)) (node (lf 1859795) (lf 720650713075810312) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 878307490923020316) (lf 846764694902751264) (lf 32437673631771)) (node (lf 103916265447589) (lf 7822194192156302082076) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 9298276031209849946212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558109) (lf 6051198665889813790732) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1597575) (lf 3391773) (lf 6936642382528994508814) (lf 1597575)) (node (lf 105014166282395) (lf 864786795295408174) (lf 108859033698346) (lf 105014166282395)) (node (lf 68723570810925) (lf 8412526037910170271784) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195679) (lf 87968312614944) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 221195) (lf 3227975) (lf 999877191192526862) (lf 221195)) (node (lf 29140078370853) (lf 1135017070347386952) (lf 120953661882460) (lf 29140078370853)) (node (lf 106115557171361) (lf 8412679162496524402732) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273498697) (lf 5460866824533992112136) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117110136283269) (lf 3219847) (lf 720660608680460314) (lf 117110136283269)) (node (lf 33538124898341) (lf 7896071238244798824472) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989263) (lf 9298059838636526469184) (lf 6375989263) (lf 6375989263)) (node (lf 16712114405) (lf 74772696612872) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 1144000076588236828) (lf 8117459193125526880288) (lf 8043618171440365453450)) (node (lf 93696104730989123072213014) (lf 9371783744745506291740) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426865689) (lf 891811141637423112) (lf 66526426865689) (lf 66526426865689)) (node (lf 115457138711704186634747966) (lf 8117261023746805940236) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 693632416530776078) (lf 2483200005)) (node (lf 8191210140627843104910) (lf 900827139937992756) (lf 8590835754) (lf 8191210140627843104910)) (node (lf 106115557138605) (lf 8265096200508301541416) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329689) (lf 122057803939882) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 1171471) (lf 3424599) (lf 720657310145576980) (lf 1171471)) (node (lf 125906229436549) (lf 1026938375871692886) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512367419398) (lf 9150422825756193669166) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8255299691) (lf 6051171642093026263048) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671546515) (lf 878288798956634136) (lf 84669777657882) (lf 10671546515)) (node (lf 1433647) (lf 8412724187497681911832) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 9298167929425630068808) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 891787500392595464) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477261) (lf 1116979578335592478) (lf 999887086797176864) (lf 33537319477261)) (node (lf 1515577) (lf 9298113862040845713436) (lf 1515577) (lf 1515577)) (node (lf 14967087323) (lf 806234502648332300) (lf 14967087323) (lf 14967087323)) (node (lf 14167680482238421467232) (lf 6936714439023520940044) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 8191093037137563779086) (lf 4764917767)) (node (lf 6509830173) (lf 1026922978950807610) (lf 999902478752006204) (lf 6509830173)) (node (lf 4362592315) (lf 9150368781461153497132) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 135802303397948) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214699017) (lf 3318163) (lf 81371242774548) (lf 2214699017)) (node (lf 15503515811) (lf 1144037463741677664) (lf 15503515811) (lf 15503515811)) (node (lf 5973286921) (lf 9297996781644673400884) (lf 5973286921) (lf 5973286921)) (node (lf 110621361574202983892762670) (lf 666607518621007880) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 84628054252200188107210760) (lf 1035935126880305176) (lf 990876587396923418) (lf 84628054252200188107210760)) (node (lf 1581229) (lf 6346436651858344083484) (lf 1581229) (lf 1581229)) (node (lf 1098999269653364884) (lf 9298185950421209350228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523849851) (lf 74775381524488) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386186389) (lf 1008898684836642856) (lf 846766896878944292) (lf 103914386186389)) (node (lf 16711688377) (lf 9298275991627431346204) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 135799082123276) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178765) (lf 7305757406889440149516) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 990868891218182156) (lf 155655)) (node (lf 8117414157133615890572) (lf 1008913530458210348) (lf 90168544313380) (lf 8117414157133615890572)) (node (lf 68723839311931) (lf 9298167906335885885470) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976408625308) (lf 1112510064575086618) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 92919001325701) (lf 3473729) (lf 891790798927478798) (lf 92919001325701)) (node (lf 1008911880453079192) (lf 1135014321366990912) (lf 120953259130968) (lf 1008911880453079192)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 16376438948) (lf 135804450881628) (lf 16376438948) (lf 16376438948))) (node (node (lf 83418980840614172431630340) (lf 3391859) (lf 990873289264693268) (lf 83418980840614172431630340)) (node (lf 101716168319113) (lf 6420178589958019465240) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 8486466146488078221370) (lf 1925315) (lf 1925315)) (node (lf 2007157) (lf 720650714552205320) (lf 2007157) (lf 2007157))) (node (node (lf 50031738740763) (lf 954870333855924252) (lf 999887084515049504) (lf 50031738740763)) (node (lf 134702859460773) (lf 9150359765465805717532) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426882133) (lf 630578718045208584) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566557) (lf 666609716570521612) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1335443) (lf 3178789) (lf 8191020979543525720078) (lf 1335443)) (node (lf 105014166282383) (lf 963877534318641198) (lf 6980042794) (lf 105014166282383)) (node (lf 95509714830349899919622172) (lf 9150422822457658785832) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 122610245099679) (lf 891811143516471332) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1269899) (lf 3162443) (lf 5903651739295679725588) (lf 1269899)) (node (lf 88253503491431971867082756) (lf 1008922874092453972) (lf 122054381469790) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 57731273269289) (lf 630578717441228808) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 720660611364814874) (lf 7822230218758660702340)) (node (lf 4094009387) (lf 8412616101106624823320) (lf 4094009387) (lf 4094009387)) (node (lf 1695887) (lf 9150593972437638709312) (lf 1695887) (lf 1695887)) (node (lf 16980549845) (lf 74774173007880) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143888236557) (lf 783713205909569566) (lf 891800695740088352) (lf 18143888236557)) (node (lf 1515671) (lf 7896107269240841109532) (lf 1515671) (lf 1515671)) (node (lf 66526426767385) (lf 74774173081608) (lf 66526426767385) (lf 66526426767385)) (node (lf 1148555360443547838) (lf 693631317019148300) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 7305631307199385174030) (lf 10000343173)) (node (lf 18144022470681) (lf 1026919680415924276) (lf 891816087292264508) (lf 18144022470681)) (node (lf 139101174472877) (lf 8412724196293774934056) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555800609) (lf 7382392874) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 5301854223) (lf 3227993) (lf 720657312829931540) (lf 5301854223)) (node (lf 8412526037914533249156) (lf 1135024766928781398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093634) (lf 9371846805035894243374) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181475885) (lf 639585919782993928) (lf 7181475885) (lf 7181475885))) (node (node (lf 14429642887) (lf 878297595049787416) (lf 8191201130125690634266) (lf 14429642887)) (node (lf 11142112669538808283150) (lf 9371954879332323426328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8043744303020015894674) (lf 9298185943824139583560) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66527500640313) (lf 74773770731528) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237020685) (lf 1144001176099864606) (lf 846766893926006820) (lf 51129237020685)) (node (lf 8120639541) (lf 8412724189696705167388) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 846775145632071692) (lf 14967070931) (lf 14967070931)) (node (lf 3227907) (lf 8191093036038052151308) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 846754799298101262) (lf 11208302727)) (node (lf 53330676293657) (lf 1135009370007896122) (lf 103362683846716) (lf 53330676293657)) (node (lf 4228341807) (lf 9150395803058917769260) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 135802303545404) (lf 15369789603) (lf 15369789603))) (node (node (lf 1204243) (lf 3211625) (lf 8191201126827155750932) (lf 1204243)) (node (lf 8486285992611741450374) (lf 1117018065000661092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490503816) (lf 9371846808334429126708) (lf 13490503816) (lf 13490503816)) (node (lf 2023669) (lf 6051225685288554807304) (lf 2023669) (lf 2023669))) (node (node (lf 88520954929289) (lf 711654512359882780) (lf 999883788262293530) (lf 88520954929289)) (node (lf 434227) (lf 7822176177757792567324) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 9371954913417183887446) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 6051171644292049518604) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 1116985075893731368) (lf 8117459195324550135844) (lf 121508719730843)) (node (lf 9150449853405299277976) (lf 7379472335485979164702) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861204) (lf 135799082172428) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3293453) (lf 846753702739410956) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3473689) (lf 999876091680899084) (lf 1106053)) (node (lf 18144022421519) (lf 1116999921515298860) (lf 999902477677985834) (lf 18144022421519)) (node (lf 68723570860077) (lf 8264916056523206393896) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 135800021696538) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 756688309476966532) (lf 3178821) (lf 78072305614862) (lf 756688309476966532)) (node (lf 2885984291) (lf 963880284506996808) (lf 122053173428312) (lf 2885984291)) (node (lf 96718788228421268288241696) (lf 9298059827641410191404) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 61029942616135) (lf 7382827059) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516339626131) (lf 3375481) (lf 999880489727410196) (lf 99516339626131)) (node (lf 32438613270563) (lf 8412471985918548705304) (lf 32438613270563) (lf 32438613270563)) (node (lf 1810637) (lf 9298167921729048674362) (lf 1810637) (lf 1810637)) (node (lf 8121131061) (lf 738665111585325064) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590957988797898440714) (lf 1008913529384468508) (lf 7305757417884556427296) (lf 85232590957988797898440714)) (node (lf 9002857885867424759972) (lf 8412499009715336232988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 639585917299965960) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664395965) (lf 666609718046916620) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3326245) (lf 5903651735997144842254) (lf 1089541)) (node (lf 122606218076311) (lf 1026927929101942830) (lf 120953259130922) (lf 122606218076311)) (node (lf 106115557187757) (lf 9371810772940340330536) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161194654) (lf 98417297391652) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 9887652997285959254020) (lf 3293515) (lf 7305604288900155785236) (lf 9887652997285959254020)) (node (lf 88255274414894044227608580) (lf 1035944475614822484) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 178127595274312) (lf 9298185928430976794668) (lf 178127595274312) (lf 178127595274312)) (node (lf 66527500509225) (lf 8117197971152999383048) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1677910035) (lf 3408255) (lf 8117306067439661121562) (lf 1677910035)) (node (lf 3020201997) (lf 8265096191712208519192) (lf 3020201997) (lf 3020201997)) (node (lf 1695945) (lf 9150620994035402981440) (lf 1695945) (lf 1695945)) (node (lf 16443416757) (lf 8191201120230085984264) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537051025429) (lf 878307491057238046) (lf 87968312918048) (lf 33537051025429)) (node (lf 1466519) (lf 9150485866255372320796) (lf 1466519) (lf 1466519)) (node (lf 103972048137830297584074776) (lf 806222408020246540) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 70927023841345) (lf 7305631306099873546252) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 720654012684435470) (lf 11074183301)) (node (lf 35736342749209) (lf 1144021519816441908) (lf 103361073053756) (lf 35736342749209)) (node (lf 139100905971869) (lf 9298185926231953539112) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450662432) (lf 16576938026) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 783713206178758790) (lf 3244381) (lf 8117306064141126238228) (lf 783713206178758790)) (node (lf 3154452519) (lf 1035951066443415563) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 9150593962542034059310) (lf 1646665) (lf 1646665)) (node (lf 200118230614060) (lf 5903624711100845686792) (lf 200118230614060) (lf 200118230614060))) (node (node (lf 18143619751945) (lf 878307490654584856) (lf 891797395594592282) (lf 18143619751945)) (node (lf 104465350049934) (lf 9298275989428408090648) (lf 104465350049934) (lf 104465350049934)) (node (lf 5973385237) (lf 9372062992111659581512) (lf 5973385237) (lf 5973385237)) (node (lf 113643491687329514818043960) (lf 990866691792273416) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663781805736280084) (lf 878300894658461736) (lf 999889283538305060) (lf 85837127663781805736280084)) (node (lf 3825541145) (lf 9371954881531346681884) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 76971719942156) (lf 16846119067) (lf 16846119067)) (node (lf 3326211) (lf 846753699786473484) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 78072305238030) (lf 13355835527)) (node (lf 106113677910173) (lf 900827140743299136) (lf 108859033845830) (lf 106113677910173)) (node (lf 8523341871) (lf 7379535393577343860780) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 108859033698355) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3244397) (lf 891794095985967124) (lf 10403094675)) (node (lf 57728185999369) (lf 1144039662764933220) (lf 57728185999369) (lf 57728185999369)) (node (lf 876635) (lf 9298185932829023305780) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 693629115311538184) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349897) (lf 774704907143184412) (lf 738678302637850656) (lf 101715631349897)) (node (lf 1482931) (lf 8486258964412544385052) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151126) (lf 9150621011627589025888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114816731) (lf 639588118806249484) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914654638221) (lf 1144021519011135528) (lf 999889283538681892) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 9150359766565317345310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 666610818162524174) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3293455) (lf 8117459182130410602508) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 5682263785514463297550) (lf 1597573)) (node (lf 52228882915343) (lf 1144021519279570988) (lf 108857557303338) (lf 52228882915343)) (node (lf 68723839311925) (lf 9297933724652820332584) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664186958) (lf 1112492472791433248) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 900812294652502148) (lf 3293509) (lf 990869990729809934) (lf 900812294652502148)) (node (lf 15235080355) (lf 1035937878545055816) (lf 8590835800) (lf 15235080355)) (node (lf 12953575613) (lf 8486457131592242069548) (lf 12953575613) (lf 12953575613)) (node (lf 1108012517094375590) (lf 16576938088) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 99516071190661) (lf 3473785) (lf 6051252716781923729434) (lf 99516071190661)) (node (lf 90068884532267570048622602) (lf 9150359763266782461976) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 9371972912422530613306) (lf 6375989319) (lf 6375989319)) (node (lf 7852564565) (lf 738665113061720072) (lf 7852564565) (lf 7852564565))) (node (node (lf 120409073901723) (lf 1116978478823964700) (lf 846764697855688736) (lf 120409073901723)) (node (lf 516153) (lf 8264979100320919928860) (lf 516153) (lf 516153)) (node (lf 53332287332425) (lf 806234502379896840) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139548161054572732) (lf 693631311247785996) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 73733) (lf 3457321) (lf 693632413846421518) (lf 73733)) (node (lf 122608365592719) (lf 1135014320159031342) (lf 122053173428266) (lf 122608365592719)) (node (lf 139100906021045) (lf 9150485872852442087464) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 98417297588260) (lf 1843297) (lf 1843297))) (node (node (lf 918820095354028164) (lf 3375445) (lf 693635715065659412) (lf 918820095354028164)) (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 178127595274244) (lf 9298276000423524368428) (lf 178127595274244) (lf 178127595274244)) (node (lf 1925227) (lf 630578723212591112) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3309953) (lf 846761396367867930) (lf 10268893331)) (node (lf 11611185293) (lf 8265105198911463276568) (lf 11611185293) (lf 11611185293)) (node (lf 1843401) (lf 8265105225299742343240) (lf 1843401) (lf 1843401)) (node (lf 974935) (lf 891787498916200456) (lf 974935) (lf 974935))) (node (node (lf 51131384569883) (lf 1008893187278503966) (lf 990879886334459936) (lf 51131384569883)) (node (lf 1368215) (lf 8265096193911231774748) (lf 1368215) (lf 1368215)) (node (lf 6241869907) (lf 806229005090111500) (lf 6241869907) (lf 6241869907)) (node (lf 70926889590881) (lf 720652913172807692) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764803079) (lf 3473717) (lf 6936714440123032567822) (lf 4764803079)) (node (lf 53330676293663) (lf 954870335869190202) (lf 990895279094595644) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 9371981909726180720680) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321377) (lf 103366106349628) (lf 15101321377) (lf 15101321377))) (node (node (lf 7600842271574514024582) (lf 3162463) (lf 846758097832984596) (lf 7600842271574514024582)) (node (lf 11745435815) (lf 1135030260728823904) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745223) (lf 9298185929530488422446) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438291503) (lf 7305577260705321746440) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48930482233353) (lf 963877532842246168) (lf 84669375381530) (lf 48930482233353)) (node (lf 12953444521) (lf 8264852999531353325596) (lf 12953444521) (lf 12953444521)) (node (lf 121510330785941) (lf 8412724220483030745172) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905708437688) (lf 999873891449683976) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397517) (lf 900812293779554344) (lf 7305757420083579682852) (lf 88521223397517)) (node (lf 12416622761) (lf 9371972895929856196636) (lf 12416622761) (lf 12416622761)) (node (lf 53332555816989) (lf 1112510063635562508) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211529) (lf 999876089398771724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1677795335) (lf 3195197) (lf 846754801177296910) (lf 1677795335)) (node (lf 123708011454623) (lf 1008911878976176192) (lf 990900777055387718) (lf 123708011454623)) (node (lf 12953575583) (lf 9297996777246626889772) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 135804584968280) (lf 7047258149) (lf 7047258149))) (node (node (lf 29138736029715) (lf 3211631) (lf 891794097462362132) (lf 29138736029715)) (node (lf 89464347826474012186542088) (lf 1135043458626453624) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794253) (lf 7896107285733515526202) (lf 1794253) (lf 1794253)) (node (lf 2023603) (lf 6051252706886319079432) (lf 2023603) (lf 2023603))) (node (node (lf 828746454143238280) (lf 878300893853155356) (lf 8117306070738196004896) (lf 828746454143238280)) (node (lf 1482805) (lf 6420241642551826022428) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 9372081019704308629600) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034554964132026) (lf 639588120282644492) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 121506572181645) (lf 837764098019508268) (lf 8191345250811324891172) (lf 121506572181645)) (node (lf 1126004373065261234) (lf 8486340030305348829214) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890928797) (lf 78073312247822) (lf 123709890928797) (lf 123709890928797)) (node (lf 3440913) (lf 891789700623810572) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 76974404599820) (lf 155653)) (node (lf 8117414157133615939732) (lf 954857688331354156) (lf 999889285820432420) (lf 8117414157133615939732)) (node (lf 35738222026805) (lf 8412670147600688250910) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 81371242848276) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 79791760605869319544422404) (lf 3375425) (lf 846754803861651470) (lf 79791760605869319544422404)) (node (lf 864779649745649816) (lf 1116998270033264704) (lf 108860241936454) (lf 864779649745649816)) (node (lf 12819226783) (lf 9371810775139363586092) (lf 12819226783) (lf 12819226783)) (node (lf 15369781412) (lf 1112511168515915868) (lf 15369781412) (lf 15369781412))) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 81371243151380) (lf 83417800140907063963435012)) (node (lf 11342766217) (lf 7379400274593406222360) (lf 11342766217) (lf 11342766217)) (node (lf 1925327) (lf 8412670162993851039802) (lf 1925327) (lf 1925327)) (node (lf 1859763) (lf 8117288043145546956808) (lf 1859763) (lf 1859763))) (node (node (lf 32437539397651) (lf 900805696709787676) (lf 891800691847544864) (lf 32437539397651)) (node (lf 103916265447573) (lf 8264916049926136627228) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 9372063007504822370404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067549) (lf 666609713483513868) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 1204363) (lf 3490077) (lf 7305577264003856629774) (lf 1204363)) (node (lf 122606352326811) (lf 878307492130979886) (lf 108860241657898) (lf 122606352326811)) (node (lf 68723570810909) (lf 7379535391378320605224) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 98417029005344) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 352267) (lf 3260743) (lf 78072708399118) (lf 352267)) (node (lf 55528357437477) (lf 1144024265844047944) (lf 120954869842012) (lf 55528357437477)) (node (lf 12953559201) (lf 9371909854331165917228) (lf 12953559201) (lf 12953559201)) (node (lf 57731273498665) (lf 5682227753418909384712) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 8117288053041151606810) (lf 6641530511650192507012)) (node (lf 24741897609229) (lf 9298023787849274884120) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731087) (lf 9371846814931498893376) (lf 7449731087) (lf 7449731087)) (node (lf 16712114389) (lf 990866690986557448) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618172539877081226) (lf 1144021518205829148) (lf 8191246169420499304480) (lf 8043618172539877081226)) (node (lf 1515699) (lf 7822284264148849655836) (lf 1515699) (lf 1515699)) (node (lf 66526963769417) (lf 98415418212360) (lf 66526963769417) (lf 66526963769417)) (node (lf 115457138711704186634616894) (lf 8191048000041778364428) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 172037) (lf 3260715) (lf 6051252710184853962766) (lf 172037)) (node (lf 8191210140627843072142) (lf 954870335466537012) (lf 891816086218522684) (lf 8191210140627843072142)) (node (lf 106115557138589) (lf 8412670153098246389800) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690018337) (lf 135804584968234) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 2080497671) (lf 3490135) (lf 8117288049742616723476) (lf 2080497671)) (node (lf 6641602578041397330052) (lf 1035945575126450262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736546106405347334) (lf 8412580084404233699374) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7449960491) (lf 639585916695986184) (lf 7449960491) (lf 7449960491))) (node (node (lf 14429642899) (lf 756688309610414104) (lf 84670985617434) (lf 14429642899)) (node (lf 25841409253391) (lf 8486511163792654336024) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698586323) (lf 9371954905720602493000) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 891787501600555016) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 1116999920575774750) (lf 87968313049120) (lf 51129505521677)) (node (lf 4362543157) (lf 8265105201110486532124) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 1112479277309526028) (lf 14832853203) (lf 14832853203)) (node (lf 14167680482238152835136) (lf 7305649320498383061004) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 738668411193950222) (lf 4765048839)) (node (lf 53330676293661) (lf 1026927929907249210) (lf 999902479959965756) (lf 53330676293661)) (node (lf 4362592303) (lf 6862999537914772619308) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 103362683437107) (lf 7181492323) (lf 7181492323))) (node (node (lf 149535728975884) (lf 3375457) (lf 81372450734100) (lf 149535728975884)) (node (lf 11745419399) (lf 1035953267949748324) (lf 11745419399) (lf 11745419399)) (node (lf 7047028745) (lf 8265006135112823734324) (lf 7047028745) (lf 7047028745)) (node (lf 1007733) (lf 666607519023661064) (lf 1007733) (lf 1007733))) (node (node (lf 84628054252200188107194376) (lf 1116999920173121560) (lf 990876587799576602) (lf 84628054252200188107194376)) (node (lf 1581225) (lf 6420223628153316507676) (lf 1581225) (lf 1581225)) (node (lf 134154714497172) (lf 9298194957620464107604) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389615675) (lf 5460875833932270125068) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 1008913530189774888) (lf 846766897281597476) (lf 121506572230805)) (node (lf 12416524441) (lf 9372062967922403770396) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 76973196337164) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195149) (lf 846753701665669132) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286727) (lf 3375385) (lf 990868892426141708) (lf 286727)) (node (lf 1302559) (lf 1026915282369413164) (lf 891816085010481194) (lf 1302559)) (node (lf 33539064504365) (lf 9150611968144450551838) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 135800021647386) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370117) (lf 3506497) (lf 891790800135438350) (lf 110511187370117)) (node (lf 1008911880453062808) (lf 1144019867797536832) (lf 120953661784152) (lf 1008911880453062808)) (node (lf 70922862567457) (lf 8412616112101741101100) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 135804451029084) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371454885892) (lf 3506547) (lf 990873290472652820) (lf 83418980840616371454885892)) (node (lf 12416524425) (lf 7379409281792660979736) (lf 12416524425) (lf 12416524425)) (node (lf 1925339) (lf 8412724206189379584058) (lf 1925339) (lf 1925339)) (node (lf 8389599349) (lf 720650715760164872) (lf 8389599349) (lf 8389599349))) (node (node (lf 85231410240267290920763402) (lf 963856091493089308) (lf 87967909888032) (lf 85231410240267290920763402)) (node (lf 134702859460757) (lf 9297933718055750565916) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106603545) (lf 806221308240166920) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389369917) (lf 8117234002149041668108) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597587) (lf 3227941) (lf 666610817155891214) (lf 1597587)) (node (lf 122606352326799) (lf 1008901983371526190) (lf 7382695978) (lf 122606352326799)) (node (lf 95509714816837451367415836) (lf 9297996775047603634216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699579551) (lf 98417297260580) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1155085) (lf 3195211) (lf 6051225691885624573972) (lf 1155085)) (node (lf 88255274414894044227608610) (lf 1008922877850550356) (lf 122054381518942) (lf 88255274414894044227608610)) (node (lf 1728707) (lf 9371954890327439704108) (lf 1728707) (lf 1728707)) (node (lf 66527500738633) (lf 6936606350433440595976) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957683957892) (lf 3506557) (lf 738675004102967322) (lf 7822230220957683957892)) (node (lf 3020251149) (lf 9150485864056349065240) (lf 3020251149) (lf 3020251149)) (node (lf 14966972615) (lf 9298167925027583557696) (lf 14966972615) (lf 14966972615)) (node (lf 16980549813) (lf 74775380967432) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477275) (lf 878297595452440606) (lf 990879885126467616) (lf 33537319477275)) (node (lf 2023609) (lf 8265042150715703230492) (lf 2023609) (lf 2023609)) (node (lf 103972048137830297584173128) (lf 98415418392584) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 140204243140798) (lf 6051252709085342334988) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 720654011610693646) (lf 11074084997)) (node (lf 2214846493) (lf 1026927929504596020) (lf 891816088902877244) (lf 2214846493)) (node (lf 139101174472861) (lf 9298167911833444024360) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 12013387818) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 5301985295) (lf 3277145) (lf 6936714443421567451156) (lf 5301985295)) (node (lf 8412526040113556504708) (lf 1144031966183538774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 8486457132691753697326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389484589) (lf 8117206978352254140424) (lf 8389484589) (lf 8389484589))) (node (node (lf 1253401) (lf 878300893584719896) (lf 846761399320805402) (lf 1253401)) (node (lf 11142328850567594852390) (lf 9150611964845915668504) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1744981) (lf 9371972920119112007752) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950943320) (lf 74774173384712) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51131384569877) (lf 1144021518340046878) (lf 891802890870800420) (lf 51131384569877)) (node (lf 4362543145) (lf 8486511165991677591580) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 1112492471449255948) (lf 16846151899) (lf 16846151899)) (node (lf 3252619) (lf 738667311682322444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 891790796242894862) (lf 13355786375)) (node (lf 6510092321) (lf 1135014320964337722) (lf 990900775847395398) (lf 6510092321)) (node (lf 4228341791) (lf 9297969755648862617644) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 135802974306374) (lf 15772475619) (lf 15772475619))) (node (node (lf 1543675923) (lf 3309929) (lf 846758100785922068) (lf 1543675923)) (node (lf 1384489) (lf 1135032459752079460) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 8412724202890844700724) (lf 745551) (lf 745551)) (node (lf 2056437) (lf 693629112224530440) (lf 2056437) (lf 2056437))) (node (node (lf 88520954912905) (lf 878288799225069596) (lf 84669778165786) (lf 88520954912905)) (node (lf 483379) (lf 7895963154052764991516) (lf 483379) (lf 483379)) (node (lf 52232775721043) (lf 9150612004428334268512) (lf 52232775721043) (lf 52232775721043)) (node (lf 16980599003) (lf 639588115719241740) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 1116999921246863400) (lf 891802893152731172) (lf 88521223348365)) (node (lf 1531963) (lf 7895981169550786134046) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 98415686975500) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326221) (lf 846753703142064140) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 76973196771340) (lf 1138821)) (node (lf 52229017165839) (lf 1135001673426501676) (lf 103361072824362) (lf 52229017165839)) (node (lf 68723570860061) (lf 8412490009113151242280) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 1112479278651703328) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 900803497552822404) (lf 3195205) (lf 78072708268046) (lf 900803497552822404)) (node (lf 2886000675) (lf 1008916280780783688) (lf 122054381387864) (lf 2886000675)) (node (lf 11806492703664705601568) (lf 9371846803936382615596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 61029942616103) (lf 12013387880) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117110136283283) (lf 3408249) (lf 81371243282452) (lf 117110136283283)) (node (lf 58827831877675) (lf 7379472332187444281368) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679501) (lf 8486529196882861523002) (lf 1679501) (lf 1679501)) (node (lf 8389566565) (lf 8117306057544056471560) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008792731) (lf 1026906486276390940) (lf 846764696781946912) (lf 102815008792731)) (node (lf 9002857885867424759956) (lf 9150368772665060474908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882121) (lf 639585921863368712) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105000128732) (lf 666609719254876172) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 872488965) (lf 3375401) (lf 6051225688587089690638) (lf 872488965)) (node (lf 105014032031887) (lf 1116988374428614702) (lf 120953661784106) (lf 105014032031887)) (node (lf 139101174472891) (lf 7822320299542938452008) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 135800692736036) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 95118293049477) (lf 3342667) (lf 693635712381304852) (lf 95118293049477)) (node (lf 99517145063587) (lf 1117009265149542484) (lf 99517145063587) (lf 99517145063587)) (node (lf 178126521434116) (lf 9371972904725949218860) (lf 178126521434116) (lf 178126521434116)) (node (lf 13282196222757368004680) (lf 8190984947447971807240) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2080579607) (lf 3539327) (lf 738675008263716890) (lf 2080579607)) (node (lf 4094009357) (lf 8412670144302153367576) (lf 4094009357) (lf 4094009357)) (node (lf 1843407) (lf 8412670170690432434248) (lf 1843407) (lf 1843407)) (node (lf 991351) (lf 846751503716155400) (lf 991351) (lf 991351))) (node (node (lf 51129237069845) (lf 900827138461597726) (lf 87969520877600) (lf 51129237069845)) (node (lf 1564839) (lf 9298059818845317169180) (lf 1564839) (lf 1564839)) (node (lf 103972048137830297449857048) (lf 639588120886624268) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70927023808609) (lf 720652912099065868) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 738671712145571973) (lf 3375413) (lf 720654013087088654) (lf 738671712145571973)) (node (lf 53328528793625) (lf 864793392365174842) (lf 103361475706940) (lf 53328528793625)) (node (lf 139100905906333) (lf 9371972902526925963304) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976316444704) (lf 135802303217724) (lf 12987084341976316444704) (lf 12987084341976316444704))) (node (node (lf 927828394254614662) (lf 3277149) (lf 738671709728833556) (lf 927828394254614662)) (node (lf 6912548903) (lf 1035951072684589152) (lf 6912548903) (lf 6912548903)) (node (lf 5973286983) (lf 9371954891426951331886) (lf 5973286983) (lf 5973286983)) (node (lf 200119438622764) (lf 6051198663690790535176) (lf 200119438622764) (lf 200119438622764))) (node (node (lf 48930482233365) (lf 900803497686532120) (lf 891797397205205018) (lf 48930482233365)) (node (lf 11745468585) (lf 6198817663272125448220) (lf 11745468585) (lf 11745468585)) (node (lf 7852499029) (lf 9372081006510169096264) (lf 7852499029) (lf 7852499029)) (node (lf 113643749955258445145505848) (lf 990866692194926600) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736280076) (lf 837761898996252712) (lf 90166933143588) (lf 85837127663781805736280076)) (node (lf 8120639529) (lf 8486529180390187106332) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 98415686647820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 891789696731267084) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 78072707891214) (lf 13355901063)) (node (lf 123705863954589) (lf 954868683447631936) (lf 108860241805382) (lf 123705863954589)) (node (lf 8523341855) (lf 7822257251347178405932) (lf 8523341855) (lf 8523341855)) (node (lf 7047258211) (lf 108863664537670) (lf 7047258211) (lf 7047258211))) (node (node (lf 10403111059) (lf 3309933) (lf 8117459186528457113620) (lf 10403111059)) (node (lf 10920724715757726105608) (lf 1117019164512288870) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1486246157188972554) (lf 9371972909123995729972) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 2056439) (lf 8117261021547782684680) (lf 2056439) (lf 2056439))) (node (node (lf 6789122479188201341064) (lf 878296495806578716) (lf 6936714450018637217824) (lf 6789122479188201341064)) (node (lf 1532083) (lf 9150341751067296202780) (lf 1532083) (lf 1532083)) (node (lf 103367511405016791359471638) (lf 9298194964217533874272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114816699) (lf 8117206980551277395980) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506840682637) (lf 783720902490964012) (lf 90166933520420) (lf 121506840682637)) (node (lf 105016045559963) (lf 9371720695450234617886) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766869) (lf 1112479277443743758) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326223) (lf 8191246158425383026700) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3277083) (lf 5903624714399380570126) (lf 1138823)) (node (lf 86441664369572614550765582) (lf 878300895061114926) (lf 990900775847247914) (lf 86441664369572614550765582)) (node (lf 35738221912093) (lf 9371720700947792756776) (lf 35738221912093) (lf 35738221912093)) (node (lf 105784551419033653416149022) (lf 1112510064977739808) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1138699) (lf 3342661) (lf 990869991937769486) (lf 1138699)) (node (lf 1017911383462019235) (lf 1117002668079775816) (lf 999920070535397468) (lf 1017911383462019235)) (node (lf 106115691421857) (lf 9150539918246993887276) (lf 106115691421857) (lf 106115691421857)) (node (lf 135255433986214) (lf 12013535342) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 117110136316053) (lf 3506553) (lf 720660605593452570) (lf 117110136316053)) (node (lf 90068884532266470469812234) (lf 9297969744653746339864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7449731143) (lf 9150620990736868098106) (lf 7449731143) (lf 7449731143)) (node (lf 7852564533) (lf 738665114269679624) (lf 7852564533) (lf 7852564533))) (node (node (lf 6862900449933387776138) (lf 1116999920441557020) (lf 846764698258341920) (lf 6862900449933387776138)) (node (lf 466983) (lf 8412553052910864777244) (lf 466983) (lf 466983)) (node (lf 66526963769429) (lf 98415417835528) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104597278908) (lf 6936669403027247153164) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1409392645) (lf 3522857) (lf 8117261024846317568014) (lf 1409392645)) (node (lf 7010483411371519295630) (lf 1144021519413788718) (lf 122054381387818) (lf 7010483411371519295630)) (node (lf 103916399599773) (lf 9298059825442386935848) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051161) (lf 103366105989162) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 918828891447050372) (lf 3490133) (lf 6051252713483388846100) (lf 918828891447050372)) (node (lf 99517145063557) (lf 1144030866671910996) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 9372062976718496792620) (lf 1630279) (lf 1630279)) (node (lf 909419) (lf 5460875831733246869512) (lf 909419) (lf 909419))) (node (node (lf 10671562903) (lf 702645114081869848) (lf 891797393312661530) (lf 10671562903)) (node (lf 12684992653) (lf 9150548914451132366872) (lf 12684992653) (lf 12684992653)) (node (lf 123159128408264) (lf 8486466154184659615816) (lf 123159128408264) (lf 123159128408264)) (node (lf 2040055) (lf 8117459179931387346952) (lf 2040055) (lf 2040055))) (node (node (lf 18143888187405) (lf 1008913529518686238) (lf 990879887542419488) (lf 18143888187405)) (node (lf 2023591) (lf 8412670146501176623132) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 1112473779751305228) (lf 6241869851) (lf 6241869851)) (node (lf 70926889590849) (lf 720652913575460876) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1543626759) (lf 3506485) (lf 7305649321597894688782) (lf 1543626759)) (node (lf 2214830105) (lf 963877535123947578) (lf 990895279497248828) (lf 2214830105)) (node (lf 9298023808194401632412) (lf 9298275998224501112872) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101304993) (lf 135802303348796) (lf 15101304993) (lf 15101304993))) (node (node (lf 1006739465) (lf 3211615) (lf 81369766379540) (lf 1006739465)) (node (lf 11342766215) (lf 1135030264486920288) (lf 11342766215) (lf 11342766215)) (node (lf 48933166964745) (lf 9371972905825460846638) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538450182222) (lf 666607517547266056) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 84626873552489231146975240) (lf 1008913529116033048) (lf 84669778034714) (lf 84626873552489231146975240)) (node (lf 1433769) (lf 8412426952121298173980) (lf 1433769) (lf 1433769)) (node (lf 134705007206549) (lf 9150593983432754987092) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905708437688) (lf 999873892657643528) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914654638235) (lf 900827139132686376) (lf 846766895805202468) (lf 103914654638235)) (node (lf 12416622745) (lf 9150620974244193681436) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605909) (lf 999897532962947084) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260681) (lf 76972793610252) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2751668233) (lf 3277117) (lf 8117414147233648443406) (lf 2751668233)) (node (lf 106113677893785) (lf 1008913531800387648) (lf 990900778263347270) (lf 106113677893785)) (node (lf 17114341567) (lf 8265006130714777223212) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 12013338712) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004497941) (lf 3244399) (lf 891794098670321684) (lf 29139004497941)) (node (lf 10920940896786378440712) (lf 1144050654123114616) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1925325) (lf 8486403096093294919738) (lf 1925325) (lf 1925325)) (node (lf 2056419) (lf 720650709988802568) (lf 2056419) (lf 2056419))) (node (node (lf 828750302635278472) (lf 837755301926486044) (lf 738678306798600224) (lf 828750302635278472)) (node (lf 33538661720085) (lf 6862963500321660567580) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 9150621013826612281444) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 639588121490604044) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 878304193461829676) (lf 990882084955062308) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 7896107270340352737310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 98415820996622) (lf 139103322218653) (lf 139103322218653)) (node (lf 3457297) (lf 990868890010189836) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 8191345237617185357836) (lf 286725)) (node (lf 8117414157133615939724) (lf 954870334929666092) (lf 90167336304676) (lf 8117414157133615939724)) (node (lf 35738222026797) (lf 8486466131094915432478) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811278492) (lf 1112492472388780058) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 92919001325703) (lf 3408193) (lf 891790797451083790) (lf 92919001325703)) (node (lf 1008894837821505688) (lf 1116999922857476160) (lf 108860241985606) (lf 1008894837821505688)) (node (lf 17114325167) (lf 7822320301741961707564) (lf 17114325167) (lf 17114325167)) (node (lf 134155788370084) (lf 135804450832476) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 81372451110932) (lf 83418980732527781374738436)) (node (lf 12416524453) (lf 7822122132363240767512) (lf 12416524453) (lf 12416524453)) (node (lf 1695883) (lf 8486457139288823463994) (lf 1695883) (lf 1695883)) (node (lf 1728691) (lf 8191075019440519381000) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 900827138327379996) (lf 87966836146208) (lf 50031738724379)) (node (lf 101716973625493) (lf 8412490002516081475612) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 9372081021903331885156) (lf 53332287348821) (lf 53332287348821)) (node (lf 8658067517) (lf 6936642381429482881036) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 1335435) (lf 3490079) (lf 666610816082149390) (lf 1335435)) (node (lf 88521357582479) (lf 900827139535339566) (lf 120952453791786) (lf 88521357582479)) (node (lf 68723570745373) (lf 8412553059507934543912) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025162911) (lf 135800424349728) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1155211) (lf 3293511) (lf 78073916358670) (lf 1155211)) (node (lf 55528894308389) (lf 1144024269602144328) (lf 120954869891164) (lf 55528894308389)) (node (lf 12953526433) (lf 8412724198492798189612) (lf 12953526433) (lf 12953526433)) (node (lf 66527500755017) (lf 5903588682303826657288) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 720660609754202138) (lf 7822122132367603810436)) (node (lf 3020251173) (lf 7822320290746845429784) (lf 3020251173) (lf 3020251173)) (node (lf 1695943) (lf 8412670166292385923136) (lf 1695943) (lf 1695943)) (node (lf 16712114357) (lf 999873890375516168) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286173) (lf 878294296917508126) (lf 891800694129475616) (lf 1286173)) (node (lf 1564857) (lf 8412580074508629049372) (lf 1564857) (lf 1564857)) (node (lf 53332287234073) (lf 98415418343432) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204511772894) (lf 693631315408535564) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 303109) (lf 3309867) (lf 720654008523685902) (lf 303109)) (node (lf 8191210140077751713934) (lf 963877534721294388) (lf 8117459208518689669180) (lf 8191210140077751713934)) (node (lf 139101174472885) (lf 9298113868637915480104) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329633) (lf 12013338666) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 3154239495) (lf 3539287) (lf 720657311219318804) (lf 3154239495)) (node (lf 8412526040113757855906) (lf 1117010364661170262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 8486403089496225153070) (lf 127008023060679) (lf 127008023060679)) (node (lf 16779141346) (lf 6936615357632695353352) (lf 16779141346) (lf 16779141346))) (node (node (lf 10671546503) (lf 774702708119928856) (lf 846761398247063578) (lf 10671546503)) (node (lf 61026049810447) (lf 9150593950447406153752) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698602707) (lf 8486529204579442917448) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077785) (lf 990866690986934280) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 51131384602653) (lf 1134993976845107230) (lf 87969521008672) (lf 51131384602653)) (node (lf 3825639465) (lf 8486466129995403804700) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 98415686270988) (lf 16846135515) (lf 16846135515)) (node (lf 14167680481138641207360) (lf 738667310608580620) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 9597689991) (lf 3473719) (lf 738668411596603406) (lf 9597689991)) (node (lf 4362346521) (lf 1116994971498381370) (lf 103361475838012) (lf 4362346521)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 103366106546236) (lf 15504023779) (lf 15504023779))) (node (node (lf 149535728975880) (lf 3490145) (lf 846758099712180244) (lf 149535728975880)) (node (lf 15503581351) (lf 1035953271707844708) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 9298023803242437673012) (lf 57730333745161) (lf 57730333745161)) (node (lf 958515) (lf 666607520231620616) (lf 958515) (lf 958515))) (node (node (lf 88520954929301) (lf 1135014318682636312) (lf 990876589007536154) (lf 88520954929301)) (node (lf 105564794618024) (lf 6862945485923151052828) (lf 105564794618024) (lf 105564794618024)) (node (lf 1098999269653364884) (lf 8486511197877514797142) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523833403) (lf 5682236762817187397644) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386186381) (lf 1026913083346157608) (lf 846766898489557028) (lf 103914386186381)) (node (lf 16711622825) (lf 7895963155152276619294) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 98415686828044) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244301) (lf 8117414146134136815628) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3408153) (lf 999876090070286348) (lf 286739)) (node (lf 18144022454287) (lf 1026927928967725100) (lf 103359999082538) (lf 18144022454287)) (node (lf 68723570860085) (lf 9298185920734395400222) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701915) (lf 84669777731610) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 110512261111941) (lf 3522881) (lf 990869989521817614) (lf 110512261111941)) (node (lf 1335331) (lf 1144021520621748288) (lf 120954869743704) (lf 1335331)) (node (lf 11806208975238779568160) (lf 8486403088396713525292) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 61029942616163) (lf 122057804021854) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 83418980840616371656237060) (lf 3539315) (lf 999880488116797460) (lf 83418980840616371656237060)) (node (lf 828755251310133384) (lf 8412426949922274918424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794187) (lf 8486511182484352008250) (lf 1794187) (lf 1794187)) (node (lf 8121131109) (lf 738665108498317320) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590831888008332066826) (lf 963877533110681628) (lf 87968312541216) (lf 85232590831888008332066826)) (node (lf 134702322458773) (lf 7822203199355556839452) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348809) (lf 630578722608611336) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658288700) (lf 8191020978444014092300) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597603) (lf 3260709) (lf 666610817558544398) (lf 1597603)) (node (lf 122608365609119) (lf 1008913530592428078) (lf 8590655530) (lf 122608365609119)) (node (lf 95509714830349899516968988) (lf 8412580081105698816040) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194702) (lf 990890335318802468) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 3020005381) (lf 3244363) (lf 693635709294297108) (lf 3020005381)) (node (lf 88255274378863047984037892) (lf 1026937272601968724) (lf 8590835816) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 8486529189186280128556) (lf 1859779) (lf 1859779)) (node (lf 66527500738601) (lf 7305541231908302716936) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 6936714446720102334490) (lf 7822230220957885309060)) (node (lf 33538124849165) (lf 9371846792941266337816) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893165199) (lf 9371954901322555981888) (lf 13893165199) (lf 13893165199)) (node (lf 16443547861) (lf 846751502642413576) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129505521691) (lf 837756401438113822) (lf 999887084515426336) (lf 51129505521691)) (node (lf 1564851) (lf 8412616103305648078876) (lf 1564851) (lf 1564851)) (node (lf 103971162662587912732344344) (lf 98415418540040) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70927023841401) (lf 720652909012058124) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 8117288046444081840142) (lf 10000375941)) (node (lf 35736342749213) (lf 1116999922052169780) (lf 990895278289256508) (lf 35736342749213)) (node (lf 103915996946589) (lf 8486529186987256873000) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010280481) (lf 16576790570) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 81605370723245044522893318) (lf 3178845) (lf 7305649324896429572116) (lf 81605370723245044522893318)) (node (lf 8412526040113757855876) (lf 1026943869671735392) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 9150539919346505515054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389435437) (lf 639585920856735752) (lf 8389435437) (lf 8389435437))) (node (node (lf 13745439023113) (lf 837753102903230488) (lf 846761399723458586) (lf 13745439023113)) (node (lf 11745419407) (lf 9298185917435860516888) (lf 11745419407) (lf 11745419407)) (node (lf 6241853525) (lf 9150620998433449492552) (lf 6241853525) (lf 6241853525)) (node (lf 113643749955258445950943288) (lf 74775381344264) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569869) (lf 878296496611885096) (lf 90165859401764) (lf 51131384569869)) (node (lf 4362543129) (lf 9150593952646429409308) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 891811141905858572) (lf 14967070875) (lf 14967070875)) (node (lf 3293443) (lf 738667312084975628) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 78071231496206) (lf 10134610055)) (node (lf 87046201075363972919820312) (lf 1144016569262653498) (lf 999907975236354118) (lf 87046201075363972919820312)) (node (lf 8523341883) (lf 9371756731943835041836) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 108863664488518) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812111379) (lf 3178861) (lf 846758101188575252) (lf 1812111379)) (node (lf 57728185999397) (lf 1135032463510175844) (lf 57728185999397) (lf 57728185999397)) (node (lf 876623) (lf 9298167918430513791028) (lf 876623) (lf 876623)) (node (lf 2007267) (lf 6936669400828223897608) (lf 2007267) (lf 2007267))) (node (node (lf 101715631349909) (lf 756690508633669660) (lf 84670986125338) (lf 101715631349909)) (node (lf 417827) (lf 8264898035527627112476) (lf 417827) (lf 417827)) (node (lf 52232775721031) (lf 9298185957018279116896) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980598971) (lf 6936615359831718608908) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 1134999474403246120) (lf 891802894763343908) (lf 103914654638229)) (node (lf 33539064422427) (lf 8264916051025648255006) (lf 33539064422427) (lf 33539064422427)) (node (lf 12839492374438441861148) (lf 135799082319884) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162383) (lf 846753704350023692) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 76974404730892) (lf 1204357)) (node (lf 17044242358287) (lf 1135014320024813612) (lf 103361475477546) (lf 17044242358287)) (node (lf 35738221977645) (lf 8486276985408123666472) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364451415) (lf 98417028448288) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 900812293645844612) (lf 3227973) (lf 78073916227598) (lf 900812293645844612)) (node (lf 11208532131) (lf 1026930675532202056) (lf 7382827096) (lf 11208532131)) (node (lf 11806492703664705568800) (lf 8265096202707324796972) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 135255434215622) (lf 16576790632) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 99516339658901) (lf 3424633) (lf 81372451242004) (lf 99516339658901)) (node (lf 90067113590792198824411146) (lf 7822194189957278826520) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 9150611983537613340730) (lf 14832738445) (lf 14832738445)) (node (lf 8389566549) (lf 8191093033839028895752) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407194837147) (lf 1026927927893983260) (lf 8117414157129253093408) (lf 120407194837147)) (node (lf 9002839869819446395028) (lf 7379535384781250838556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 720650710592782344) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105000128700) (lf 5903651734897633214476) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1409359877) (lf 3408169) (lf 693632410759413774) (lf 1409359877)) (node (lf 122606218076303) (lf 1116999921649516590) (lf 120954869743658) (lf 122606218076303)) (node (lf 103916399665325) (lf 8412616109902717845544) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 90167335870500) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 112711552966797) (lf 3162451) (lf 8117261028144852451348) (lf 112711552966797)) (node (lf 99517413499043) (lf 1117009268907638868) (lf 99517413499043) (lf 99517413499043)) (node (lf 178127595175940) (lf 9150620983040286703660) (lf 178127595175940) (lf 178127595175940)) (node (lf 13282128667113555558440) (lf 630578721601978376) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5838675991) (lf 3178881) (lf 738675008666370074) (lf 5838675991)) (node (lf 11068316684945203691532) (lf 9150539907251877609496) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679561) (lf 9150539933640156676168) (lf 1679561) (lf 1679561)) (node (lf 1040503) (lf 846751504118808584) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025421) (lf 954870333990141982) (lf 8191345248612301635616) (lf 33537051025421)) (node (lf 1564823) (lf 9371846795140289593372) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 1112467182681440268) (lf 1794139) (lf 1794139)) (node (lf 70927023808577) (lf 8117288045344570212364) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1105927) (lf 3391797) (lf 720654014295048206) (lf 1105927)) (node (lf 4362346527) (lf 878307492936286266) (lf 103362683666492) (lf 4362346527)) (node (lf 7084401006900703232156) (lf 9150620980841263448104) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321437) (lf 990895284127760444) (lf 15101321437) (lf 15101321437))) (node (node (lf 927837190347636870) (lf 3293533) (lf 738671710131486740) (lf 927837190347636870)) (node (lf 6912598055) (lf 1117015862219309152) (lf 6912598055) (lf 6912598055)) (node (lf 7047028807) (lf 8486529190285791756334) (lf 7047028807) (lf 7047028807)) (node (lf 1639378441198141484) (lf 666607514460258312) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 31337759285257) (lf 900827138058944536) (lf 990876586591584282) (lf 31337759285257)) (node (lf 12953444525) (lf 6862900449926877265948) (lf 12953444525) (lf 12953444525)) (node (lf 6241820693) (lf 8265105231896812109908) (lf 6241820693) (lf 6241820693)) (node (lf 16712122612) (lf 990866693402886152) (lf 16712122612) (lf 16712122612))) (node (node (lf 85837127663781805736230924) (lf 878304193193394216) (lf 90167335796772) (lf 85837127663781805736230924)) (node (lf 8120639513) (lf 9150611967044938924060) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 76973800620044) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 76971719868428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 78073915850766) (lf 13356032135)) (node (lf 106113677910169) (lf 954870336271843392) (lf 8191345269503022563398) (lf 106113677910169)) (node (lf 12953575611) (lf 8412553061706957799468) (lf 12953575611) (lf 12953575611)) (node (lf 6778806309) (lf 108863664685126) (lf 6778806309) (lf 6778806309))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 8191246162823429537812) (lf 7748434236364146507923)) (node (lf 10920940896786378440740) (lf 1135033563021803622) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695949) (lf 8265006138411358617658) (lf 1695949) (lf 1695949)) (node (lf 2023651) (lf 693629116385280008) (lf 2023651) (lf 2023651))) (node (node (lf 720660063086346376) (lf 783712106397941788) (lf 7305649331493499338784) (lf 720660063086346376)) (node (lf 1466531) (lf 9297915703657241051164) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215052822) (lf 9298276029010826690656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 8190993956846249820172) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 810742500255236140) (lf 90167336173604) (lf 121508719763613)) (node (lf 138001394393243) (lf 8264925058224903012382) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 891811142040076302) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375377) (lf 891789699013197836) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3293467) (lf 6051198666989325418510) (lf 1204359)) (node (lf 88521357615255) (lf 837765197531136046) (lf 999907975236206634) (lf 88521357615255)) (node (lf 68723839311917) (lf 8412499016312405999656) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664121374) (lf 98417028956192) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 106507) (lf 3162439) (lf 999877189581914126) (lf 106507)) (node (lf 1351717) (lf 1117002671837872200) (lf 999920070938050652) (lf 1351717)) (node (lf 12953575585) (lf 9298113870836938735660) (lf 12953575585) (lf 12953575585)) (node (lf 1108012517094375590) (lf 16576938094) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 99516339626117) (lf 3539321) (lf 6936696432321592819738) (lf 99516339626117)) (node (lf 90068884532267569981440010) (lf 9297996766251510611992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302181903) (lf 9298194943326812946490) (lf 5302181903) (lf 5302181903)) (node (lf 7852433461) (lf 846751500763217928) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043492070650799079562) (lf 1134992877333479452) (lf 846764699466301472) (lf 8043492070650799079562)) (node (lf 466967) (lf 8486340029205837201436) (lf 466967) (lf 466967)) (node (lf 53332287332377) (lf 135798813179912) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 7305604284502109274124) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 693632414920163342) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 878304193998700596) (lf 7382827050) (lf 8191075032088930599054)) (node (lf 139100906021037) (lf 9371846801737359360040) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329693) (lf 108863664209962) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 918828892453707914) (lf 3359063) (lf 6936696429023057936404) (lf 918828892453707914)) (node (lf 125906229469349) (lf 1008923977362178134) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 9372080991117006307372) (lf 56630687899719) (lf 56630687899719)) (node (lf 876643) (lf 5682236760618164142088) (lf 876643) (lf 876643))) (node (node (lf 10268893319) (lf 878287699444989976) (lf 84668301262874) (lf 10268893319)) (node (lf 103915460010125) (lf 9298122867041077215256) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 9371909869724328706120) (lf 5839167571) (lf 5839167571)) (node (lf 2089207) (lf 8191246156226359771144) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477269) (lf 1026907585788018718) (lf 999887085186564128) (lf 33537319477269)) (node (lf 2023575) (lf 8486457122796149047324) (lf 2023575) (lf 2023575)) (node (lf 8255168603) (lf 806232303625043980) (lf 8255168603) (lf 8255168603)) (node (lf 70926889394241) (lf 720652914783420428) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 738668410120208398) (lf 2617368583)) (node (lf 35736342732825) (lf 1008908580441292858) (lf 990895280705208380) (lf 35736342732825)) (node (lf 9298010295745849426076) (lf 9372080988917983051816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123709958095008) (lf 103361475477555) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 2214715405) (lf 3244383) (lf 990873288056324116) (lf 2214715405)) (node (lf 15503532199) (lf 1144037459110920203) (lf 15503532199) (lf 15503532199)) (node (lf 57729259986953) (lf 7084387492795500675124) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 8117233999950018412552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84628054144109948558278664) (lf 1026904287253135384) (lf 84670985994266) (lf 84628054144109948558278664)) (node (lf 1581231) (lf 9150296715071022415900) (lf 1581231) (lf 1581231)) (node (lf 134155184283858) (lf 9298167936022699835476) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712122552) (lf 74774173515784) (lf 16712122552) (lf 16712122552))) (node (node (lf 121506840682651) (lf 954855489308098600) (lf 8117414159328276348964) (lf 121506840682651)) (node (lf 16711622837) (lf 9298194926834138529820) (lf 16711622837) (lf 16711622837)) (node (lf 51133398294557) (lf 1112511163147206668) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293449) (lf 76973196263436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899151881) (lf 3309885) (lf 8191201123528620867598) (lf 4899151881)) (node (lf 123705863938201) (lf 1026926277485690944) (lf 999907975907491910) (lf 123705863938201)) (node (lf 12819325103) (lf 8412580083304722071596) (lf 12819325103) (lf 12819325103)) (node (lf 827429) (lf 16576741464) (lf 827429) (lf 827429))) (node (node (lf 46731190542357) (lf 3260783) (lf 990873288056700948) (lf 46731190542357)) (node (lf 10920940896786378424328) (lf 1144050657881211000) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679499) (lf 9150485882748046737466) (lf 1679499) (lf 1679499)) (node (lf 2056403) (lf 6936696422425988169736) (lf 2056403) (lf 2056403))) (node (node (lf 828750302635262088) (lf 878304192388087836) (lf 738678307201253408) (lf 828750302635262088)) (node (lf 93091568025198314593337380) (lf 7084324429206577840156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 9298194966416557129828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615709) (lf 5682263784414951669772) (lf 8389615709) (lf 8389615709))) (node (node (lf 121508719730829) (lf 864785695783780396) (lf 990882085357715492) (lf 121508719730829)) (node (lf 1126003273486450842) (lf 8412616104405159706654) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 135799216341006) (lf 139103053717661) (lf 139103053717661)) (node (lf 3490065) (lf 999876089399148556) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 990868890815528972) (lf 90119)) (node (lf 8117414155484147122316) (lf 1008900883859898412) (lf 90168544264228) (lf 8117414155484147122316)) (node (lf 35738222026781) (lf 9150593953745941037086) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 135800021516314) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 110511187370119) (lf 3440961) (lf 891790798524825614) (lf 110511187370119)) (node (lf 1008911880453079196) (lf 1135012668542779456) (lf 999920069864292440) (lf 1008911880453079196)) (node (lf 17114325151) (lf 7896107278036934131756) (lf 17114325151) (lf 17114325151)) (node (lf 134155788370084) (lf 120953661784115) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 83418980840616371656237074) (lf 3359091) (lf 990873288862040084) (lf 83418980840616371656237074)) (node (lf 11342749833) (lf 7895909108658213191704) (lf 11342749833) (lf 11342749833)) (node (lf 1794243) (lf 9150539925943575281722) (lf 1794243) (lf 1794243)) (node (lf 9224480056518695862450) (lf 720650714149552136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673615379) (lf 954848892238331932) (lf 990879885126090784) (lf 32437673615379)) (node (lf 103915996881045) (lf 8486276978811053899804) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603593) (lf 16576790579) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926889361469) (lf 7305577262904345001996) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1597579) (lf 3211553) (lf 8117234003248553295886) (lf 1597579)) (node (lf 122606352326807) (lf 954870335063883822) (lf 122052099637290) (lf 122606352326807)) (node (lf 95507501207548606221221916) (lf 8486340035802906968104) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862815) (lf 98417296883748) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1171595) (lf 3342663) (lf 78073916407822) (lf 1171595)) (node (lf 55528894341157) (lf 963886881576763476) (lf 122053173510238) (lf 55528894341157)) (node (lf 869299194305118368) (lf 9150593961442522431532) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500754985) (lf 6051162634893771505672) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822230220957885309074) (lf 3416479) (lf 720660610156855322) (lf 7822230220957885309074)) (node (lf 33538124898317) (lf 7896107267041817853976) (lf 33538124898317) (lf 33538124898317)) (node (lf 1827023) (lf 8412724209487914467392) (lf 1827023) (lf 1827023)) (node (lf 16980549861) (lf 74773770354696) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236565) (lf 774706006654812190) (lf 891800694532128800) (lf 18143888236565)) (node (lf 1515687) (lf 7822320292945868685340) (lf 1515687) (lf 1515687)) (node (lf 66526963769369) (lf 135798813687816) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204511772862) (lf 693631315811188748) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 6936696425724523053070) (lf 9463472261)) (node (lf 1318945) (lf 1008913530995081268) (lf 8191246184813662093372) (lf 1318945)) (node (lf 106115557073053) (lf 8265105207707556298792) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313305) (lf 16576741418) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 3154370575) (lf 3211609) (lf 720657311621971988) (lf 3154370575)) (node (lf 8412490009117514285188) (lf 1117010368419266646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 9150485876150976970798) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389484645) (lf 7305550239107557474312) (lf 8389484645) (lf 8389484645))) (node (node (lf 14429708439) (lf 878296495538143256) (lf 8117414153830718210074) (lf 14429708439)) (node (lf 61027123585039) (lf 9298167903037351002136) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430134419) (lf 9150611991234194735176) (lf 14430134419) (lf 14430134419)) (node (lf 70926621024345) (lf 999873890375893000) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 33537050976269) (lf 1135014319085289502) (lf 87969521057824) (lf 33537050976269)) (node (lf 3825639449) (lf 9150548916650155622428) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 135799081615372) (lf 14832853147) (lf 14832853147)) (node (lf 3162371) (lf 8117306059743079727116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 738668412804562958) (lf 10134560903)) (node (lf 6509830169) (lf 1116999922454822970) (lf 103362683797564) (lf 6509830169)) (node (lf 8523358271) (lf 8264952087519248678956) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 103362683920444) (lf 15772459235) (lf 15772459235))) (node (node (lf 149535728959496) (lf 3514795) (lf 8117414150532183326740) (lf 149535728959496)) (node (lf 15503515783) (lf 1117018061242564708) (lf 15503515783) (lf 15503515783)) (node (lf 13490512009) (lf 9298059832039456702516) (lf 13490512009) (lf 13490512009)) (node (lf 111830139851395718072385586) (lf 5903651732698609958920) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84122774184073) (lf 1144021517937393688) (lf 999883786651680794) (lf 84122774184073)) (node (lf 1466419) (lf 7379454319987958022172) (lf 1466419) (lf 1466419)) (node (lf 134155184283796) (lf 9150593984532266614870) (lf 134155184283796) (lf 134155184283796)) (node (lf 17114833147) (lf 5903597691702104670220) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230797) (lf 1026927928699289640) (lf 891802892078989348) (lf 121506572230797)) (node (lf 16711622809) (lf 9150341752166807830558) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556701) (lf 76973800800268) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260685) (lf 8191201122429109239820) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424537) (lf 999876090472939532) (lf 9518673074317735018500)) (node (lf 52229017165851) (lf 1116987274916986924) (lf 990895278289027114) (lf 52229017165851)) (node (lf 33539064438813) (lf 7379472340983537303592) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701911) (lf 98416626352154) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 110512261243017) (lf 3547567) (lf 999877188910776334) (lf 110512261243017)) (node (lf 2617548835) (lf 954873085252239432) (lf 122052770775128) (lf 2617548835)) (node (lf 11806492703664705601592) (lf 9150485875051465343020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731273482279) (lf 135804585050206) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 99516071190675) (lf 3252619) (lf 999880488519450644) (lf 99516071190675)) (node (lf 32438747504683) (lf 7822176175558769311768) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226382986) (lf 9150593969139103825978) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8121131093) (lf 6936714436824497684488) (lf 8121131093) (lf 8121131093))) (node (node (lf 85232590957989897477251082) (lf 1008892087766876188) (lf 87969520500768) (lf 85232590957989897477251082)) (node (lf 6936804533563976614036) (lf 8264925057125391384604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 1112466082901360648) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067049149) (lf 666609717644263436) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 666610818766503950) (lf 7158066364012550996100)) (node (lf 87421577519247) (lf 1026916381881040942) (lf 999920069864292394) (lf 87421577519247)) (node (lf 106115557187765) (lf 9298023796645367906344) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265145767599913156766) (lf 1112510065246175268) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 3020136461) (lf 3260747) (lf 6936669407425293664276) (lf 3020136461)) (node (lf 88255274414894044026257412) (lf 1026937276360065108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6778691657) (lf 9150611975841031946284) (lf 6778691657) (lf 6778691657)) (node (lf 57731139051561) (lf 630578720528236552) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1237015) (lf 3383707) (lf 738675007189975066) (lf 1237015)) (node (lf 4094009381) (lf 7896161310237346398232) (lf 4094009381) (lf 4094009381)) (node (lf 14966972559) (lf 9298185939426093072448) (lf 14966972559) (lf 14966972559)) (node (lf 16443547829) (lf 8117414143935113560072) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944730714125) (lf 864777999202385950) (lf 87967910264864) (lf 15944730714125)) (node (lf 1466535) (lf 8486403079600620503068) (lf 1466535) (lf 1466535)) (node (lf 103972048106303450790821912) (lf 639588116323221516) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 70927023841377) (lf 6936696424625011425292) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074117765) (lf 3440943) (lf 8191075022739054264334) (lf 11074117765)) (node (lf 2214846489) (lf 1135014320561684532) (lf 999902477678215228) (lf 2214846489)) (node (lf 139100905971885) (lf 9150611973642008690728) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738600517664) (lf 12013535274) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 96217938911367) (lf 3195229) (lf 738671708655091732) (lf 96217938911367)) (node (lf 1368103) (lf 1026943873429831776) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 8412724199592309817390) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 200119438622820) (lf 639585921259388936) (lf 200119438622820) (lf 200119438622820))) (node (node (lf 48929945346069) (lf 878304192119652376) (lf 846761400931418138) (lf 48929945346069)) (node (lf 12819226767) (lf 9298194924635115274264) (lf 12819226767) (lf 12819226767)) (node (lf 51133264076821) (lf 9371981927318366765128) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445950812216) (lf 8191345235418162102280) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85835946946058649289785356) (lf 878297596123529256) (lf 990882084149346340) (lf 85835946946058649289785356)) (node (lf 8120705081) (lf 9298167905236374257692) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 1112497969007476748) (lf 14698569883) (lf 14698569883)) (node (lf 3318163) (lf 738667313292935180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 990869989521440782) (lf 11208351879)) (node (lf 88521357631641) (lf 1144021520219095098) (lf 108858631192646) (lf 88521357631641)) (node (lf 4228243487) (lf 7084387488397454164012) (lf 4228243487) (lf 4228243487)) (node (lf 15772442787) (lf 135802974437446) (lf 15772442787) (lf 15772442787))) (node (node (lf 10134659219) (lf 3195245) (lf 846758102396534804) (lf 10134659219)) (node (lf 57727112224777) (lf 1144039659006836836) (lf 57727112224777) (lf 57727112224777)) (node (lf 647179) (lf 9150611980239078457396) (lf 647179) (lf 647179)) (node (lf 2007251) (lf 7305604282303086018568) (lf 2007251) (lf 2007251))) (node (node (lf 101715094446217) (lf 878294296783290396) (lf 84670986174490) (lf 101715094446217)) (node (lf 417811) (lf 8412471988117571960860) (lf 417811) (lf 417811)) (node (lf 52232775720983) (lf 9371972933313251541088) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114816747) (lf 7305550241306580729868) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506840682645) (lf 1135014319756378152) (lf 990882084149723172) (lf 121506840682645)) (node (lf 94905178124558541550665770) (lf 8412490003615593103390) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492372788973043740) (lf 666610813599121422) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3211535) (lf 891789697939456012) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 76974404780044) (lf 1335429)) (node (lf 34636696870927) (lf 1144008872681259052) (lf 103362683437098) (lf 34636696870927)) (node (lf 35738221977629) (lf 9150359772062875484200) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 135800423792672) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 900812294652502150) (lf 3260741) (lf 990869990327156750) (lf 900812294652502150)) (node (lf 15235063971) (lf 1026930679290298440) (lf 8590786648) (lf 15235063971)) (node (lf 11806492703664571351072) (lf 8412670155297269645356) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 135255434215590) (lf 12013535336) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 117108525703317) (lf 3449251) (lf 81372451291156) (lf 117108525703317)) (node (lf 90068884478223274941366282) (lf 8264916047727113371672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9298185936127558189114) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 738665112659066888) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073885339) (lf 1035935127148740636) (lf 8191201133424225517600) (lf 120409073885339)) (node (lf 9002857884217955877012) (lf 7822257242551085383708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 720650715156185096) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104999932092) (lf 6051225687487578062860) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 2483101701) (lf 3424553) (lf 6936669404126758780942) (lf 2483101701)) (node (lf 122606218043535) (lf 1135002772938129454) (lf 122052770775082) (lf 122606218043535)) (node (lf 103916399665309) (lf 8486403086197690269736) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371950412022486253726) (lf 98417297440804) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 774704907278172292) (lf 3195219) (lf 693635713455046676) (lf 774704907278172292)) (node (lf 125906229436579) (lf 1135023663659057236) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221260487163908) (lf 9298194935630231552044) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 13282196222757233557544) (lf 630578722004631560) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5838725143) (lf 3211649) (lf 738675009874329626) (lf 5838725143)) (node (lf 12684992677) (lf 9298113859841822457880) (lf 12684992677) (lf 12684992677)) (node (lf 1843405) (lf 9371900862525073948744) (lf 1843405) (lf 1843405)) (node (lf 974951) (lf 846751505326768136) (lf 974951) (lf 974951))) (node (node (lf 51129237069837) (lf 963877533244899358) (lf 990879885931806752) (lf 51129237069837)) (node (lf 2023615) (lf 7896161312436369653788) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 806225706555179020) (lf 6376104027) (lf 6376104027)) (node (lf 70927023611969) (lf 8191075021639542636556) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 738668407033200654) (lf 1006706695)) (node (lf 6509830175) (lf 900827140340645946) (lf 8191345264005464424508) (lf 6509830175)) (node (lf 9298023808194401697964) (lf 9298194933431208296488) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025212065) (lf 1112510066856788028) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 927837191354310794) (lf 3342685) (lf 738671711339446292) (lf 927837191354310794)) (node (lf 11342766243) (lf 1117015865977405536) (lf 11342766243) (lf 11342766243)) (node (lf 4899528713) (lf 9150611976940543574062) (lf 4899528713) (lf 4899528713)) (node (lf 200119438573612) (lf 6936642379230459625480) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 48929945329673) (lf 954870333587488792) (lf 999883785980543002) (lf 48929945329673)) (node (lf 1433773) (lf 7822131141761518780444) (lf 1433773) (lf 1433773)) (node (lf 102762974726248130400632852) (lf 9150548947436481200212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708437688) (lf 999873891047030792) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397525) (lf 878307491728326696) (lf 90168543756324) (lf 88521223397525)) (node (lf 12953526453) (lf 9298185919634883772444) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057755) (lf 135799081992204) (lf 68725987057755) (lf 68725987057755)) (node (lf 3383707) (lf 990868890009813004) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3178813) (lf 7305757407988951777294) (lf 1122313)) (node (lf 123705863954585) (lf 963877535526600768) (lf 990900776652734534) (lf 123705863954585)) (node (lf 12953575599) (lf 9150422824656682041388) (lf 12953575599) (lf 12953575599)) (node (lf 860261) (lf 135802974634054) (lf 860261) (lf 860261))) (node (node (lf 1220629) (lf 3162479) (lf 891794097059708948) (lf 1220629)) (node (lf 10920940888539839889416) (lf 1135043454868357240) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1679555) (lf 9298023806540972556346) (lf 1679555) (lf 1679555)) (node (lf 2023635) (lf 693629116787933192) (lf 2023635) (lf 2023635))) (node (node (lf 828750302635278484) (lf 878297595318222876) (lf 738678305724858400) (lf 828750302635278484)) (node (lf 1466515) (lf 9371702679952213475356) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 9372063005305799114848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846119099) (lf 639588119879991308) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 878300894926897196) (lf 90168544133156) (lf 103914386137229)) (node (lf 855787295844221082) (lf 7379535385880762466334) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218709) (lf 78071231569934) (lf 139103322218709) (lf 139103322218709)) (node (lf 3408145) (lf 891789699415851020) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 666610812995141646) (lf 1335431)) (node (lf 88521357615247) (lf 878304193596047406) (lf 108858631045162) (lf 88521357615247)) (node (lf 68723839311901) (lf 8486285992607378423848) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424395685918) (lf 135800424300576) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 122891) (lf 3211591) (lf 999877189984567310) (lf 122891)) (node (lf 55528088969251) (lf 1135017066589290568) (lf 999920072146010204) (lf 55528088969251)) (node (lf 12953559225) (lf 8265105209906579554348) (lf 12953559225) (lf 12953559225)) (node (lf 66527500755045) (lf 5239505895649074839560) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136348821) (lf 3187075) (lf 7305631313796454940698) (lf 117110136348821)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8265042170506912530496) (lf 7449862223) (lf 7449862223)) (node (lf 16980582645) (lf 891787497708011528) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618172539944263818) (lf 1135014318951071772) (lf 891800693055733792) (lf 8043618172539944263818)) (node (lf 516119) (lf 9150422815860589019164) (lf 516119) (lf 516119)) (node (lf 66526426865737) (lf 891787497708085256) (lf 66526426865737) (lf 66526426865737)) (node (lf 70927023726687) (lf 693631314334793740) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 106501) (lf 3195179) (lf 693632415322816526) (lf 106501)) (node (lf 8191210140627843104918) (lf 878307492533633076) (lf 8590786602) (lf 8191210140627843104918)) (node (lf 139100906021021) (lf 7896161319033439420456) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051105) (lf 16576610346) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 7527046286980775231620) (lf 3408215) (lf 7305631310497920057364) (lf 7527046286980775231620)) (node (lf 125906229502117) (lf 1026938372113596502) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504854519879) (lf 8264979110216524578862) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 876587) (lf 5903597689503081414664) (lf 876587) (lf 876587))) (node (node (lf 14429659287) (lf 711652313336627224) (lf 84669375004698) (lf 14429659287)) (node (lf 103365704188044) (lf 9371909843336049639448) (lf 103365704188044) (lf 103365704188044)) (node (lf 12470404365078758055954) (lf 9150593976835685220424) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2023655) (lf 891787499989942280) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521685) (lf 1026927928028200990) (lf 999887085589217312) (lf 51129505521685)) (node (lf 9076653869361316282518) (lf 9150539909450900865052) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 1112477078286237708) (lf 6376087579) (lf 6376087579)) (node (lf 70926620958785) (lf 738667307521572876) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 8117306060842591354894) (lf 4764852231)) (node (lf 4362346525) (lf 1008913531397734458) (lf 999902478349353020) (lf 4362346525)) (node (lf 9298023808193998979228) (lf 8412499018511429255212) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1859683) (lf 103366106398780) (lf 1859683) (lf 1859683))) (node (node (lf 2214715401) (lf 3277151) (lf 81370840121364) (lf 2214715401)) (node (lf 11745419427) (lf 1144037459983581280) (lf 11745419427) (lf 11745419427)) (node (lf 7047159881) (lf 8264979113515059462196) (lf 7047159881) (lf 7047159881)) (node (lf 13503584176538449985582) (lf 8191020976244990836744) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 84628054252200188107210772) (lf 1026927927625547800) (lf 8191345245313766752282) (lf 84628054252200188107210772)) (node (lf 1417385) (lf 9297870667660967264284) (lf 1417385) (lf 1417385)) (node (lf 120960574963860) (lf 9150611997831264501844) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056315) (lf 74775381475336) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 954870334661230632) (lf 8191201135623248773156) (lf 86322065875085)) (node (lf 12953526425) (lf 9371981903129110954012) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605853) (lf 98415686778892) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 76974404222988) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899282953) (lf 3326269) (lf 846754802251038734) (lf 4899282953)) (node (lf 123708011454621) (lf 1026927930309902400) (lf 999907977518104646) (lf 123708011454621)) (node (lf 12819325087) (lf 9150449846254446313516) (lf 12819325087) (lf 12819325087)) (node (lf 16376439010) (lf 12013387864) (lf 16376439010) (lf 16376439010))) (node (node (lf 46732801155093) (lf 3285391) (lf 999880487445659668) (lf 46732801155093)) (node (lf 11342766245) (lf 1144052853146370172) (lf 11342766245) (lf 11342766245)) (node (lf 1695939) (lf 9298059835337991585850) (lf 1695939) (lf 1695939)) (node (lf 2056371) (lf 7305631303900850290696) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 864776899690758172) (lf 738678308409212960) (lf 1269787)) (node (lf 93091568025198314593337364) (lf 7379472334386467536924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 9371981942711529554020) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658067573) (lf 5903624713299868942348) (lf 8658067573) (lf 8658067573))) (node (node (lf 6936696433977169445004) (lf 878307491996762156) (lf 990882086565675044) (lf 6936696433977169445004)) (node (lf 1126004372998078618) (lf 9371846796239801221150) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344076) (lf 806234503185203220) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3178773) (lf 76972793987084) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p38783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10944fc53af92d2031c4ba49ad934e0c3c4d6492da75e24b2477c92111dd4b861f392e0a7e702a40538479028e08ea984c027004a004c00d8505027e4c221f8c36b03020fc29f8c36b07e14fbe05480a727db0ea41d2823aa7d7118423389ad10ba27229f4c92f12594f9e32a823c95074e3c541475b8e761d6a9f2c7230ea94f8e2df821903194f86515830f140d1d663ac8a789127248444953df8a72024a9eec18d25a21f829edc5410afd4f6625993d78fd6220444d53d58026008c14584450245215e48b8856a7a703fc1bf486b925e21aa9e5d3cb142d4f469e8897f04aa25a29e8c24b04be26ba9e7c0a9279b10e499b53cb93fa1ed4507469985ba1a629e4c885091915ce09b853d0ae51d5e39d8756a78f1cec97053c58a0a13f429d53c38e4e1e4a9c9c73307924e4a9e0c48505b20d429dfc73b07ca4b8298dc7270f2929e653c931aa77b1ccc38785710ea222f69d788bca5b70e8496d883295bf1cac1ca4a7994f22b7a9ddc1cb1f414d7e9c3935ea7571c2c3878ab690bb12049d547d58faa21721bfc36906fd4ee639e87670f494ede05480a5276e3ac40d98ea2a76f07240d78ef2a7670b4403f939ea70f03dc05480a5270e02a405293b2a76b02a4052827f088607fa9d9c1bb034e06fc7d053b186e211141eb872b07254ebe4978910a73f0f4c399939e9073241441c53ad8152029c313823ca75702a49d4c3730ee60ffa9d3cfad1fae06b47cc4adf95161efc56f53a5910e245648b8914a72b10549ca50aba1a242ac0db8f80872f0dc41cb53a381fe01ec7694a798f661ed453c537f81520dcc9bf53a18ece1e529cfc2fb0ea24e7641c890512314e6e1b883d707254e66203818122394e5e222844f13fa1efc503539587a61ccc1b4871105424e4e3a8837d27232154489538fa71e2b643dd8a78a71f1ee43df8a86a71b281c3dc8a12848304ec23c823a847b08f41da8240a70f4e1c0e4936183663e529afc0a9014a4d7c9b0538b8e4e19fc9c4c6fb0f254d76243935ca15f42bc0db90e6911b1f544465361815202949c4535fa6be4d829c4d35f21694e1e05480a51f6a430c0d79122a70b143427e80a9014a08040ff84510bfd4e0e8b09007035246da9c0c6650cfd203e48b880ea6ff11d41fb535d8152029c0a3935ca6fb01ec0b049078e761c941ee87568faf1f5c48386e6a6f703fc1528ed2a6f3199434c5377910a21564938854a6eb1dcc3d4485f8fae217c1d05373910e20de48b8836a6e30b9434d536f891a4db64078917110d4dae0e190a8a6d31bfc1df536787a20bec0b08839120a20429b2c73d090a1eaa9b1c7670f254d8685481c31ef94d7e4098f7f035a3e2a409c1b70352430a3e9c7d310254d763158244a6b71db43c9535986e61cf43b9870693eb27d415182a1149127d650582a513e90e461b88390872b0dc41ca4afb95ee2bec3d88a82a6af11a4187876307df0dac1f753558f7a2bda9a9c32b0d7e1b4a9a8c92f11794d3e3b387a6a6974d249a5934d864a3aa29a5c33126930294753934786563c329a2c1ef05154d0e99d8104a6830f8c99f4b199632166c58a533f827e05e299ec29505d14cee44b880591fe201299cc5410ac51e6e2e3819c871f0dc41c747978f361bac3cb533786e61db41fe49e98e761c843ad49e186e60fda4eec9e113d2166c4ee4c4788c612541d092db11051a2639d8c468cdb1cfc170866d0d2d1a0e34186ed0d1105f62a68551204d05d60be83a902e93286650858f19494cd6396867ea667013c965533182f605e4997c1eb26554cb608b932b814a013405c532987be09d40bd48eb91321ad43e7c7cf11d54c9e4788895921e22522bac7390ae94c9628a804d03f202e2991c3e10eb94c862d9931f9126248446344cd8952133298ec73b07ca1d7298dcafb15aa1edc5415313a6260ed43d545678d6e23bc49088e88abf157c3778566a6331bac37e855ca62f0ce405d531587c60ddc09c92c0a6271cf42be86fd0f494c4616e869a8eb70f943ad530f96962d443668b18a61304ec09c862f0a1a00ba59dd309166a2cec2c28b44a61b046c2b1530b87ce1d72623c3e70eb530fe61f8c470b12310261fc58f0b3630fa984d3071672162459853078b1e166c59740d5814e0352982c6590c694c0e17286650d2d4c063908754a5ff029c06980d5012a024c0a3848307c64b02965c0a525954bf625a87cb912a1f2c47886d0862f028c18b52fb923e20f297cc7e1112212cc2a580b1034a181a97bc677007212d297ac6770da14bce1eb84a6a5e31f9c977c8ff11a54bb633e84b4a5d719f402284b4a5d3036c80148458f9e2112973c16b02454b9602284b5055e4b8e44c882f91c220ba41fc921107d4b3e967883ea5c31c7c3ac52df924e242244ec91f11394b7600f801701294b6e497885ea5b3135c93952d78fd21f3c47986d0a5ab0c1c04a52c3890e1d9c96147ed923e1fb2969c169077d4b4648f8814a59f24843f752cd91e623843f452cb8a2602ea964c7e51057243c41552c78a520352472c8e711c94b16230836b061e10141f745718a7a15c2961c73d0c4e1ea2960c73f05ba0efa95fc4810ee60fea95ec3df04f605da95dc73d25730b9434e52b785ba1a5a95ac3c306d20a9c20a837ca56704fc2be4cc188c2118c66052b180e6133a957c3c30806123a3a5c7330e95) (ReplayFast.packedGroup 6 0x2840c54191814206420c7c0a1031d0636050818c86fb0da41be40cd813e033247bc461255d02c604e80b091cf075ca13488f86e6510a440c52f22bd21d644788749077223c41d47d1922e1f42007c881001d21fe440887e908f22044234831910220c240fc881103d202644088088fe722043f9453f924214fa454c9211151230e47388c29177239c45d482391ce208a3fec8e70ff9212648288488ff724143fd48e1924e242246cc927124921b6493886c9043249c410484b925e212a465c8e1127121f6470887c919323fc46547c9921e1f2245bc90f1191228648788a0915b247c4564865923e21923e3c91f0f8d22d648f88f69163247c46c46e7921a1b9a457c90b0dcd14fe45b853e915b22d429f44f3915e13ca455c8ad09e522a645584f290cf22c42794865915213ca1d0c8670741218e43283a08fa3218c1d0400f8fa2003a3e6c7cd001d1f263e4800e8f8f1f1c00754bd8152029c11e54bb89c619dc01c92fca973076405c84f903394b8639d92e08d331cfc34c54038a8e500a9a7c73d269d4dc639f9370a6f31cfc9bc479b81521e6a980c73b26014c0e39f9302a6231cfc988419f8152067a0cdc0a90335068605481a0834702a40d152f789c64bda267c4a9099d132625484c881a3029c06840d9814e0362958c4a925611e9639e87a487ff0dcc1ff43fd86e60ff23d3c73d0f4d0676054819c8a9312ac2a440bd814a02f205fc0a5017d02de05280b68eab1cec3aa47ab8e7a1eaa07ac37701e90e4e1b88392a5731cfc95c469d8e7e1a7234ac73f0d294ad638d92b4a56f1cfc95b46978e7e1a5a34dc73f0d35132e25484ca85370dd414d40d3814e034a963c0a7258d02ee05280ba8173029405c52b38e824aca2bdc7410af5160e3a085828afb1d042be45818e821602a0bc6f9282d52de2949424a7d711949f554b58a961802a59c6df0c3a52c647e88df91fe237a9eec09d035e03b49ee80b0a92b0efc0b6838502451f6644987d88b8b1714a4a54a386160c0ca0394a30505509e0539426a95f15b427984c11156248444f54ad89ea140430054ab814e087c3cd8287003a03cc24e84a501a252a61a683be9203238448054a7813a1afc19592d6a94b1e7c36f54a3a80e029c24e8359077e01b4068486182d62182a50c4a52931527e02882c6a93b082c142549980ce5262a4dc285051602441168227094a526603483be90c32184092541d814a1454a0e542f8d761b7a96fc6910d65218600e80908fbf029428a81f3008e02e204cc8810fbd025e04b8011013113be1d086e725be2182166c4ef09d650ba162c2cd002e0b12a4bc22f077d52562e1870690d30e844478868902f248440b5493805204a28afc0a70b9a08d48af5491a91e3ebc7cd81ad1fc9523ea4781a90386451aa47d195036e4472a46c54f249d1f8e49087e29cab395472b83bea917522c0dc81cb2031522e81381b1207550860549420a57f0dcc95f548994f62a343d98a84a90f010c27585550bde521625988d391a623fc44b54618b8218028afd46103393e8e8af900503723e8a8afc1b5039a457aa13c21f284d520e3b887a8a8ab1e2c3694c5b98b6312c3d98c5c907b515441e548189d214eaa3fc5cd040d51f60328049012151eea218604a8f33ff43a3900c87f70dcc23f83faa8ef51dc0e081ab038a3e82a3bd477039a06e47ca54779f6a06d4891530b8e764c2aa3ac64b0bd951ce1b983faa8e31e143c5909a87f30dcc1fc546f8f0a1e2c8dd4815902a041448f87fe8aff1d042bf546d8022518aa35c26b0bd951a6184816f0121242648486e6a8cf04ec241823aa8cb007c1635463803e0b0aa30c01d01a520964738824a64b02949924877a5a221daa2fc6490bd5517609d9408a8b70084287480192422002994c13b265151663168741028e15fa401c90f1005515e40a9455923e2242460c9171181514e03280d4a7f317049fc545180ca011c04a53db8e824f6a06bc0a701ad50bea1783ed1086206c0c7544f85920e141df544d81da040aa25c6471ab9512632385e8a88f144432d853aa88b012c0b883090131510e3b683f8a88312b4383543f87da10a243cc92110f150f6214943b907a247c43b54398c7a17b2a17c4ef09da50baa1bd2fb11d950d60b5809290f723fc43d47eb91021faa467c921119d50ce053941f0022034aa18d2ef0bd950be1f68318a85b1704319542b8e521e52a11c0a5284550a6054942781e21e6aa12c0a728470194069542181e217340ce541f8a2a029ca0ec1f30171506e3a0873d0c59506633b9012a82f0ebc381869691d723ac25a541583ea0a2a40dc8ff1035504e19b8364a82323cc46a540f89ee13f4a06c37706ea00baa05d2cd0da5502604a809307c605daa03c22504520efa96bc03b25ae02c2479c8e111e518d61f1817a8c6318d42808630a80b140c285862ea807050c2be53758e7a12049ba47a98e7a1ea2a00c371022a0f6c1c94aff81520fde1b983f695f729a43dd8a6495172bec57f8a870f5a2a2a57fc7b50f762bfa9c7c29126a90d0e1a18c46a6ab19ec9724a8395064e3c9aa8ad4a7ff1bf43758562a7fb0ea41d28244a7f726bc4e287bb13814fe632b8604916722cc27943f788fe0fda4d6c9f90302269a4d4c9ad13514fde2aa8aa8a6471cec991475d8e761d729fad3f512f610444b853f58826)) (q (ReplayFast.packedGroup 6 0x503416f83bea6e74dcc24a476b8ed21dac28756238022007c16556218452035ab0fc51503e61802b0ec7110ea1586e13f8443094d5476038951cac331c541e6841927a5585e242934eac2b1bac37786230afa0ed43d456138b1215c2b08c6e90dee158ab07c4512801583603d82651df935362cd874e9a8b1caca004c3781fe057a1fdc19307f530d66a28c39186e1a7c61a4d459a9a1ab43538d449a9b35343518d46ac171194b04c7bb079e12463a793a50921581e3b387a8a87316dca1c46b58d6a1f3c45256058c0218242da877b10ca23b43694905809e2412a02c503280a18b4b01c4870f4d580641c8858ab4f569c98655ff88fe223aafec1dd0b8e1802afdc5c7034157e627992ef0bd157de0eb8223261954de2e69536abeb0274191829101621f243f255f3898216642c88104abe314bc11580d2abdf53542db95a2aaf314bcabc55ed8e021b12af5c34101ad57a67f181571f09579e0ab8104906320c447a55e5a7aa1aecae355e385220ab2af0c5bb115154060769500abbf3fa41959212abbb011441e92ecabb717341215421846a5082ae1c72f2b855766ace8353027651f2aebd42710cd51ce3b69472ab7f028435f88b3103e211cadf55d5a5c60ab2a42c0390a9a1384a42945eaa57146ca9555d3846e034aae8c893096956feadf818cab9f23cc43355cd8a5e034aae5c0450cfa12e2ae4c6bf10c9571e45088aaab8b01340ef80b8ab870afc1c855c18d7e0c5a49cc52d00d624e2addc0472b7556fe0068316ab7b1454addc1e7017156e62aa950d11a653faadbc7830c9617c2adac3c90e9956ce33b92fcab6303b4ad7c0432b1d56b630d95ab91622332007c00f113612d2ab8c0ed2ae156a63b984810f4d569e23f81a0aa1b010ca8655a58a5e08d4a114809901222caabcc2350b9a034c06b850f003a0d3cabc81a2ab474bbc27947f192021fc2a2ed45d012516662cc85850981517e2a6945eab3b0194a5483032b3956863f580b0ab3f0efcacec16f28f9566e0a38580a63f12cc98f85acab331c9c34055978d7e4bd2acac51f10c9560603295812b0924e626589390999564e0d485bf041e186c46d88dd102e22840c68009098152a606994a901a956461ed8392ab1f1544aac933b09655636a9d80b0ab17202446b558988fa0fe2ac3c02d058d56160329312ab0708dc11c83beab03034c06a816f02ce52a624194a8aaff012c03292d48a8f151c2bf54ff8c7e53faabec1e301e20682abdc50f034255e63ba83f8aaef17042ff5575856e00baab9c3a5047d55c6107956f8b7e0632ab6c6c3062d4f5628d93d4a92f08cca4b556b81e24c3430381a10466223a45dc8bb115d55a624095678ee60fe2ab2c16f2931558e00f82c8aac3217c41982faaab31544aac555f80ea0efaaaec54b2ab703b4082555982a60412aabc6bb0da155561ed817aaaa718f42f45551808e02e2aa7c8450f9955364018818aa97086449055498ada54f269dc6911a75551e159802eaa8b048c3988124aa8708ac2979424aa8315b4a6a95312a7954fe2df94e4aa7b146c34884beaa774f5c25a5539824604943988390aa6f088c0ce553581da06bc48755338646531aa98c8a111a154be3e786b6aa5b15b426054c78d860a44a63552b8d8622a2a94c8a911b5549e34b95258e0215f2a7bc51b29ed548e1ee8756a93f00a4163412da93e0e4a093c12d002a049a2e7c5cf0e0d548610f94c8aa3f11f444754e5835e5392a8ec52d01a9546e2aa8104aa331544259551789aa543aa8ac00b0985544e032826f04520894a88c3030121543e33d84b4aa1b1554259550b8cca1a5aa84d40701a6035c036834f077d541e069806d077d54162a0857caa07206c27955018b7e22cc40f818ca9ff16dc2f552d382e24b4aa6ac5b729a953f6a7d84b2a9ef19ec26a94f6a9f7227444854f98cf6138c25a54f7896a1a44448889d098553d630d94f391be228aa6dd4db29d553c60278339016d53be33e82910daa50dc18b54cd80865332a76c06b012553ae07681b3031953a61df94e78282051401754e581da0632a71c221034253861fc888f0dfa1bac2b18606a59f03349678316a9bf07cc28a80bca9bb1b1c2f746cb8aaa010c36586c90bde234ca4a54dba8ae5252a6cc291062d535e9f28890a9ab18ec2f554d3801e22ca45bc8b711a1534627a80b8a997532c18b54cfa9320242a66c6d1264e5252a65c847116553260eb930ca98f0d1418b54c590da2212a61c5010eee035c1a783f8a98316dc45954bf8a9a12ca499c295005d21d643a8932a943072401d80b0a5af075c96b54958aaa12e2a3dc1690605510e0289494a84f240436e53e58b7621929f1c5bb27bb03b40c853d58d22130a9dec4c327271b7498bc90111494c4e025830701214c36078819ca60f0244982c49d29414bfe0b2816d077d4b5e078812486070c0c18583bea55f14b403880d2a2bf0dcca3d493980ca4bfa497c09d25ad249e0f693d4924b1cec9f2492180764f7248fc7112725245e2c493bc8ae71ce42b9490f81424f8a409c1af10252436398930c9217149c98249098e7a4c4a482c0a5262d23fe2d39306862b028c18a431b81460c6a18ec0a306390c6605183188aef1ce42bb45718e7215c23a7c7330e9d1d4e39987528e9b1ccc3a647518e661d423d1c7350f451e8639a87a08317) (q (ReplayFast.packedGroup 6 0x134c28e84b31122544c44e952d240158ae46b90d323e615441668fcb007605947198e31029605c408280ed226658aca258287093a0d8ca4c8094a897481c86991f30aa207740ed91fb0abe1e5c3c1944aac570884a4c962aac87235c86981650cb619648fd9593240156b6ac991f2859b0b348fd81f32c86478428a80bd063e56b444c88f323a61afc3698785240d592e1ab92c6a9d74f8c085840d0bdd0b36ad6889725de235c8698165059a07640f8913323c216ec3c585ef293b153c8f942cd8a2656b444b92ef100a224496888d721a60b3478b803502ca02e400a8555293a44ccb2491e10f1617bc2da85b7033a088c900549d81da16ec08285eb29d6052c31c949cac8b16eca75563b8a4a14eaad6c8d721a60b3478b963123e5564e2a794d4859b1f7c8fd82cd20c6550c90085b700ca011c28994b7017209bc0f8809323c21e2cac942cd8fbe47ec0238513259602e40ec81f122660b348f0559391ae434c0b291f30a9e010cb17952b91a617baa51c4e70a750b3618f809f02ca528c8e980cb01920b32a51c5bb11ae434c0b291d307da1afca8193e2a8d708dcace4b078a5e508a46bcb07264a47ec02681650a264b2c995932f063e07dc0ef917b23c244cc2dd91d30f160fb4a35818f04aa095c21485ed10fe235aa35c81d25a221f4466946b08512f46289932e978f207c46b4b079c6638c47e58b0722f6038406e8f1720c6012403294b70a520354241959d2c564814117823709a2139c899920123e647ac28f8643178d2c1e7e58b0702ca38cc71881ef03ae07b48fd91330b762f4483180db1e2e01240b594a32402544c8f9963b0c8e481aa89c659012e024c1858363293208b414454a381b63c5c8fd85bb23c20594a51809300d647ac8f98521043216ec31d856d0c36236c3f188cf102e17b4487818f0006104405854a3a3e618ecb1d4bd19f9614a458381d7226607bc8fd85bb03da478404e8e331c622f4478b803329464abc06b920523d60d0428d91d30d860c9c1f688b3108e0c62a51d1e122663f2c0b2822b2402027490291d30a3e1b0c19393e5284b1f840584bd18092544ca5b4b0782ca2c1c8bd80e101ba3c5ca519062978f15b4ac94b0782ca38cc7188b07178e087c1118221043a2f44831920123f6036c2db8f17060605acb278097051618e4b1d91f2978f2c1c7198e31299216d42e69201284a47ca583ce331c6244cc5838bc70cb619648fd920123e616eca12d42520c6036c78b816b2c9e0a0aa12c09d0a52509495780d31e2e47ac02a85190ada136c260889f240a54ac8e94bc79c6638c4143828502d63c5c06d90630a52035c1a6849d25fd2c1e8998e331c622f448fd85bb160e418c2948225178e5914a54816d82da56b2b22c2291c6638c4037940725fe56b6252828a978f08ac105809d0c72481c90092050a3e1e7c8e9861d0d8654a2583d13317a247ec2dd81651c6638c406080db1e2e593c024816b051618e432c920123e61484ad68245074a1d74b1d809300d647ac2c0856d160e2ea42d48bc6ac77134401f854d2c7312cc46985eaab5b01241058165028a0504049812509ce152c8f585eb0ada56b25e8ce331c62196c5e8906301b63c5c669d64f02d60a2a5e8c165045608a4900865b11cf47cc90292070f5619043cf8bd082cb38cc71881a519a6592c8bd96391e2e58ec7e580db20c614a44739133036a06dc8f091fb0946196c145828702ca05b4a54806f280d239e0d28e331c62239c10f91fb01a6035c0e6806f069e478497f84a3050558e666981a52c8a592c8bd8cd302d601240d28e331c62593c141828b0cb647ec0db81cd22664784078951184420874b1c94992a21593e0b58049093a128c2529539293203bca88564b99a606947198e312c963c5cb1d8fcb035203740e1913320c647ec2e3930d0a5208ccb26c22f2b3958ee66981a52c75592e66981a501c25916b1d8fca99a706948698cd31f9659148bd81bf037a47ecb2191e0ac8b334c7e590d3034a59148fd81cb23c259262899640ac8f14a410f80d2ac8b334c7e590d3034a145405c80152c8647840d891330b8e1e6c0d082210cb6457ab21c5152c830cec05e4cd3a1a606940e481af038e02bc0dd91fb22664784669917aac7f087ca5b4cd38b8e58fc10f82230442418c90085110cb61814b03920723e61904b2091d3240a0d143cf8cd2ac8348143cf8357195558fe251865b050d538ea71819cac7b0134a8690d2ac77144c995563982de58de1c18122ac6b1afc18d563380b21302a6ed4dd097158c601c84e12a3156fe78b950d09c247caa51c5291c6638c403280d50682474c35f95bf0062011c0248fcb21a60cac05887e90fca21144018895062e0034b17963123f61554082814b012e0d641a994a316fa09948bd5631a88e45ecaac91f2ac5f1344259855123e556fe294806501aa52dc2418e331c6256fcb15c093012a04ec18155bfa3a61afc0519205296e134427391f323d6146cadf90d3008658ac2a884b323f6226c28887eb01723f2caecc32b016156fe294806501aa474c1a094b70906082c7198e312bb2567405b822f046e3f2c8999201065616fcadf562baa1a224443293e50b6e58aaa68c04729a2514ab16c32b23a558ae8998235240158a6386874aac4f0b9434b562581021ac42d4939e833f17340cf42df805e) (ReplayFast.packedGroup 6 0x1afca5d5697858e0b1414b83890e0d4bb605086bf06520fb42798867103621140c8800d2c69117602292ed11322114479867d05220c9435f92e52c6a1b541bc83eb0ef61172b4ac06528ba52dab49c51312095a462dd81ad0319063e96892fb031e0c5410595eaad1f00fc25944c380b2130aa5ac1a529695a3632a853aad172ba43dc8acead134bdc33b9684ad0f12cc46985e8ad0b226447986cead07051c2be568185225702b3fc21f255d59f628994a2acf7139c04984cb027e5022b3cc4f90a7559de11592aeaceb234461bc895096115c61e38c3682c704dc2b8415d82c60e740ae567387921d3aaafc5132aa101ce039955eace314942938582acdf24743a84d358e8e137c69a566d8b8214ac316566b8a221802a49c05129260b2ab34c2f52ccf4e743a845578a7a155a330c66109dd5996038852d0995598e1ef84a6acc304fc2bf565f876a0e940bd5563aac60242b2ec65b0c01596e2b496598a3a56b2b2bc0ed121d595629494a8aca71e4433f56518bee1ca43c956438c4e121c3d550638cfa19dc831563d8c46242205fc51503fa02fab17c73307aa04cc3e8562d8afa23faaffc3291ed531e61958333242531be2be84ce98d70cc419591c898cb318c197832906663efa631cc63190231ac2018c7898c7318c637840d18c9318e204841918c556fe09b8916a1a7046c86955b584160a1a09ec4bd24dd04e609e8139005d55e69eb80b0a93b12d4971d2e30561512e02b805f1d5944ce7b280ed1ec5434e39883949acf05040174d578cfa3f2a623c2d1188d355602f851d01992e8e38895b49677014409148ff967623fc5d185910b16356a5d1cd570b3a359a47fc5a111fe165c6aa48d7846a52da304c06b0995180e42588328853180c27c860887f7144c05c4145828a04ec049426d8eda0fea0b2c42904da47ec5d1917b11ae434c0b2944b09a244cc78b8047259647cc19d86490a9e54348f088970f16480697785f0a26709b48fd944b09a210a428980a5174645ec46b90d302ca00d40a880df20c614a489992cb01720cec101949b2b724802a4dc2352af20084069513384da47ec5d1917b11ae434c0b280112c7a034c44b85552b7220149008105046a03b4899544ba93610a413691fb174645ec0b2944b0a2e14a429390632402037c2db863f1e2e011c965833b013e4784432878b119a17b2a25c4290a2609b48fd88d721a614ec90387832896235446888f3112a1b4c18f92cb008e56faa25c63904da47ec46b90d302ca52742f844299f9648148e986c311ae434c01d826d23f6059490387830656502a136cba322f6235c869816504da14442148fcb007603748318529289614ea214c51104da209c21485c703ce02e4302801528ff0684aff819c88532e8c8bd88d721a605948998429240255c42df820f102e236ca3f54ab8a5214eaa3fd207240a191428f88798f3e1872214d133085247ca413c1fd2c8110a6288826d0a4e2e8c8bd853b11ae434c26881652b6109b631c8ba322f6235c86981650a2219548f99201240e054ca3f8fcb29560c7c19d91e10f0a122c214882704da082c107913303ce55743cd4429974645ec46b90d302ca205c43c9571085244cc1f585c703ce0684aaec015017152ae2888ba322f6235c8698165017a4b2c0f3804722663c5c27095b0a8ff2e8c8bd88d721a6059401d80e101ba3c5c8318065258e0d0490291d30a3e1e7c361832b0dbe02c43f58902974751fc8fd865b059b51fc8fd8ba3059a3f2c4738f17240e526c06d906311ae434c01d81651c6638c4b1680b128161f943bd8785100647840fa84a3051652ac304814b2aba44caa9fc3e3061951fe1668fcb240e526c46b90d3007605943c1962d2817502c0584ba3859a3f2c47392072936235c869851123f656fc3c1889911e658b436948e791ce149c1668fcb11ae434c01d81651746511ca25d62f11361facb284ba3a8fe418c1668fcb240a148c903949b11ae434c47391f30aa2196404e816523f6157c3238783177257e4a2585bb2265239e8f9920117460054a9f913311ae434c1668fcb007651fc831964311ce594c8fd85b70a4202740b295932936568ab29c1dd0f35590e29084d12c5e139c8f9889123d62274b15c56d2b5b017c26048e79c624804a9f9133044238cc10e830302ca025c13b826f11cd54fea3f90630a420b347e588d721a60274a9a85bf103613cca4dc6bb240951fe1668fcb11ae434c01d81652a8652dc294963f2402082c89985bf29ca20649688895119a58bca2395ad23f52e8e46b90d3059a3f2c01d8ba32c5e2244968947f20c6550ca5b963f2402082ca9f9132a8ff059446b90d3174647cc2a882cd1f9600ecb178897100a134427391eb1122227497796432c5604140a5889b0fd602c418f87ed1c6638c402f851d098215a42b692010a4e526c14282890c5e128c2e0947ea937082c1168227019a0c0c1a0949b04e20d92b15c00901da44ccb1f90630a3a13042b4856d2402149ca89c5cd044618ba5d1c8d721a60594b1586390cb619648fd855f240247cc90395930aaa16dca8988cd04fa09dc140930b11622e9c5d194b716ae2efc83180c90f6a164c30c562b859a3f2c46b90d3007605948f995132c5620143f39651ac5a02c2a89c8d721a615441668fcb007638cc718809300aa01ac03291eb20c6)))) (q (q (ReplayFast.packedGroup 6 0x25fc9b289a10f6a1ec44cc93c7133929ce054880921660c442488a7907b613f40098505027609dc0bc853b26be023c0e4965322a92026188849114f2029c4049025035e4d7c13b80a71012409453c81af02960de401d80ed0206200c46888050fce1ffc968906d062212449af8af70cb20a048469095211e16ec9f194a128725aa41f5831f0ef6116c83c48098622124453c83db02960de404d8a73076a05e49cb86590cb609dc9fb89690432032491390ff250e4a4401d80ed0b761b0c4048102a72f0c442488a7909fa004c282939694e70c442488a7907b613f4009850514e605e4b708277272f4d7c29d939727ed5b8618883db14e605e42488a7906e2004c00d8af727ee25a49af82190cb239e418194d38a7202529fbc1af036e43f257bc50d09fa196c30293b1050d29ce188816914f229cc0d780db1db529ce09d831102d2124453c896926be086406d86591e8d0c462488a7907b6052c1bc850d013614140538177027e04ec53993e127ee4e14860803b01da06bc08189690ffe201454380c30fce18dc57b87c710ba46ac4bd831129414fde1bc814b14f212441ed8177027629cc9f080a7204a00ec07681af020620143f395d8a7c3029c8c2906d270b06a4106896894e702a40538adf2071124653c80a9014e2714248903914e62b7e06e912094e72714248844308a209f4054915d120e2a0a4e2c0a9014a29ca248c3db014e4e142488177076a0ee41a84491a70a113421b827d04de2b7c2488189030e141427e853b14f2143404d8013138a281c05693ab0432036c06180c90626489c79086330c5e139c24296610dfa1e9a189c3110626534a9d5c0a7065641b29c2c44d086e29e41ed8013014e4e1413e826f15be12444e293ab27c241b29d5c013138a031c5154491802612444dc5385815202940538177040204ec57b8a8713524614984c0dd20d92bde32a9308950f2a1c825820f211d2a1e10c820d235929e61ed80a9014a029c7c48fd51ee23e7c5438a7902ee3ecc1da83b90276069c1068969086e11341a889a894f32a1c05280a91f3e3e241ed850d09fa004c2828af7034a06cc7fd865b0c0a4f3c9d8844f278e400c53c9617270a4c240bc853b272f023cb295385814a02a47cf80a71ee23f547fe96070432121c4d44af7814a02a47cf80a71ee22bdc9c2865904ee3ff410c8968a70b2bdc9afc98f0026124257bca8703ea09f40528ffb1f12004c4e2855f27ed2b7e009849114b92a1e05280a91f3e3f547c483db07263f8c37583ed03620ff44bd8a7383fe09f4b75820694d308647fe4a03815244f428684fd0c0a1cac227915d0eae0cac4f6d397141d2716248817509fa02a405280250a0a0f6c29d808f138a594c9c281ff0e62434c2b1844d058e1c0499a49c587b605dc09d80a9014a08049af96ed12d2095c501449195be0454b75855f15be04541ed8247034a09ec13796eb0152029410384512dde10dc20084fd0a0a14ecb7096ed0eae2a0c24893ab1566178457b449194e627145438a6915ee27b423583cb09215b862868505011e5bb499f862f2dc15bbe052872507122a0c8fb9003245a529c8824a738bc229cc55993eb2c11529e33e94a6add7045428684fd07b607d41c98d450e6217fa501c3db0abe2adc39593cf27621d5c1c98401089e280c4c3899912f625fc38784610f7e0f3c6a693a50919280e05480a50bc6280c0578f892dd306cc7cf4adfadd213f4012850507b614ecb75808f2ca6157cb768ab70e562b7c1c9844f27160b1a55bd6ef0bc6179455b56ef930e17844ce56ed8152029487e8ffb244a455494481af0cee529ab29c50d09fa00941ed86010c0a1cc4869856307261c042279653058d5baeb74850d09fa0f6c0bc930902765b8414396dd27621812b74c50d09fa02a428283db023605ac30096dd0a765b94b748ef11e4206dc4c385e10eba3d344ce899906564e5c3cb56e98152029c06d8033207241b40db89870bc20cacb73c6bf28155b9626880a9014a026c0538eaf1faa3dc47cf85bb1ffe5b7c35f8523007219dc25a96e3912a22aab70c0a5014e5b847fe863d20055b86b7080db211e18f484a56e19e8e18f47a656df814a029c8008f4b01b6424ab6ec0a5014e3d147fd80db2119131e25484ab2cc105260a484c727b552e610f81d9297202e400e84f501a505162418093012a0514a2e816f05b20efa304c5250c115b6e985931d012d5b6698e930b01215b5e025838106120b0ab6ac7910e0d5b4e2e085272da5156630286010a1e1e443c7855928815b4e32a8632ada3013c19e80baad9f08cc078957aad9b196429d54338a5e08aca1956cb87b60e3a481c6c305220c8c36e8903062d5b260358094ad8f017c9ea44278316094421356c58a9e16b2b61c31f06c95b06aa2855d024951960089464ad7f007c33684cc8987146c26153938a364e4c2614d319a621edc6b856bd8dba240e4238902ad771494273806b09995ae63328694ad6f052c31c8288ad6b4b1c00892caad67019496356b1808e4b2aa0ac4a328295abe1108282ad5b211418d56ab83e20cec05b56a987da06e40c855bb8a2a56ea10ec0f3043a0672b53c387058552ce06980d504160d04a5956a58a4a13a2b51c78b0d76502a179c3d100f60bcab50c36b08d621a2b4fc4c526e15a761ed811b02f15a6e27094bead33) (ReplayFast.packedGroup 6 0xde4764803301364174148832300f2113449d807b2bb24b241544079814e41b419180e1209600cc4b8894503da01e481280ed2be9026e4a188e7014e3b24070904b094600cc6fc906d1bee10044e088090622026c19b8387204a03b44a989fd12e225141e6843703ea01e40a689f9211a1184a50848d0fc2221c3e382930fa1254e9d588e78622036c473832b00363c8498983312399239e06d88090622004c00d88e71e424c4c04984e7239a48a490c803d2af2545a473c0db1012239c4a98f11007a27243f495d893932114a9996de92a7250c06d80dd1e02128c4e0880906220cdc1c389711db607d4b6e85bb2a9624847a3820b1391239e009831100360244175809309a2037440483792626254c8bb88e709ce479c02f803f01621f8444e93d523e9254e148803d055220bc3f480b092870c441bc80130036029c4a19079241a036c7968093262613448ed925105220c8c9aa49438622006c0538943064e0cb483691cd01b64c4c790494393820c4405480130036250c06e80db12a60d7c0488f211e020fb44f6937f279e2bfc4f083fd05120e9437586590eae3d3457b93fa93db036c7908357143a0d14b6f49538622004c00d895313f20fb4790809126260f648e6839124521cbc4ecc67b1415254e0548aff13c2269c23e80c713e5250e4e08311014e41b41f6894306be27e442e937f279e285c4fe93af1425250e009801b014e024476480e12096250c03d807f12a625349bf8aff0a720a224a1c9d312864dfc57f807d051214e44ec49c98cb20a224e0c3110152006c0539039227a2704191912f262627224e0c0a9227a029c81c831106f2004c00d80db1de2024c98984d1225e4e3c8ac49af8e62047c9cd4809815226bc89e880922aa072485981cd228a0e1c897829114d2029c81c831106f2004c00d80db1de2024c268935522b126be404831106f2004c00d81b5036e4fdc9269225070e47bc14883232dba024c2689355251124fe49f9121036e46aa49fc1a903864552404c0a9014e20240d480dd2071202628684fd034a20240548ab7270a1114302842f08824d7c56c9121230a270419189f903021954a5e89a6901302bc56c80a9156e4e141c188090e62069428684fd127e280c30281a9089e46cc3ab89ec927f2b640548ab726be03dc18880a7272e412c8908655297a2a1c49f89af079a036c9f5936f02b94e5e55b81a50152029c9f393d0a70b4d7c8a281a923254d7e0da81c122412ade0d28311156e202456c81a50cb6249e009831100460f5c28684fd0c0a249ca9c873106c200940098363058e4c263ca86fb0cfd2b7e217937e95b32024398831101522aa456c84a327352b660548aa9034a2ade32d828a9013069418880a90026008c092880915532aa40d481af21812aa685981bb224120260d2880894f32adc56c85e7155129a61918327225e0e1c8a249c1a3260e1c8bb4781864a1b0c1a294ee862302a405280a70f0240e47cf8adf014a02a43c08f9f014e40e4188816b13911e063c08311022a046c27e80a50a0a29e45348fb302d6202413b89c11ff529a69848a790f020c4408a811b036e29a40b588092db929a605480a7047a29a48d5530994f21e0409d8311022a02a4053930904764e5c2438479133a26844bf87b123654c26188811504ee4d7a53cc78102760c4408a811b0152029c123823d0476120c534938514f2029c9844a798f0202a4053813b048e08ec23c8311022a120c243811b047a29a49c281a912fe268406e8a79133a4ebe3d89094a70b02940538fd51ee23fec0d6897514e70d148004a698a1a13f44d4c6550c011e0618881150236143427e80a5014e29a43c089a91faa3dc41068969035606b47f18ffb070e181c7e2844f064a269a4d4c781135229a45398311022a0f6c05393e103524e144b48a870caa423484a8a79133a1e1c83c838b070e1d5c82e899906461eec9d74a798622045405393cf12f60fb483c8387089e29e482e4781935229a45398311022a046c28684fd014a029c7d991850f0206d40db919323560e1c32a860722ee2a1c2278323134d1e064d49185014a3ecc5348a73062204541ed80a712d22a1c32a91ab23664e5c4ce87870f02464c1c583870eae45dc4cc83232c164ebe4b8844112fd4e5e8c280a51f660c4408a939694e70c4408a811b0a1a13f4052860114e63ecc8c291ab036e263c55b9397a79e25ec1f69193070e113c8bb8a79864625c2539c50d09fa180405280a714e63dc47fd820d035a25a2539c50d09fa180405381a9270a263c846864b212929a605380a9207202947cf8adf13530c4405480a5014e05ac4d490391f3e272606d8ef093530c4408d8115101205ac27e80a50a0a29cc7fd89a913835b9429d49a986220294539811b022a20247fd8a6903723f8c1c580a71ee23f541ed86590502400c3ab8ffd043226bc9fd89c1279e113c3da89a92c2e2722534c0a5014e29cc7b88311022a4d7c4b4865914d129ce188811b022a20240b580a72dba16ec0db935f12d218e432c8a7914e62bdc7649095006602c43f392ef0f0617b257bc21901b63d1a53cc0a720da08649134a7386460c9c539838720f208649274a73a0ba08648f848098a1a13f4b2e449188fa2782188ca730152202485980a720720c442488a7907b62bdc8aa81c926be196414093af22ba)) (q (ReplayFast.packedGroup 6 0x1ac403f8eb4829f11f41ff414d829a28bc231824706be282c98e8ae7079e250c1c48495110e222442b87fb029e25742d385a9159a14e454a414fa63a2b9c1e784fd0a0a0f8c0a78acd0a76163c4a2808f157e292499f8927082a03dc1bf414f848e09dc13e89bd1326031c05780e2829b28bc2318489048e0294012801313ca0d941e5814f00ba053452482c9067e100424688871112215c48a87fb101225749858ae70e2259cc1bf87bf12d22b32404c0130036052c03d809101ca0d14790414f93ca0b441e58463048e0294404833f080212344438857122a2534524814f15ce1d54985871f0e46257457596191559053e1b4891510ae27941e587330e221f441bf812f029e25744b493c5159a1efc2c7859b17462afc55686a727b61314571496993ca004c00d865b0a7209f454a8095132601fc9db494d8796241c2278ae715d6253438587bb0a721d343588a94901327942448247004a004c19b82c910122b9c4a6865b0a721e5c54a8aeb0d621eec4f6494da78a2b342c7859b0b4e2afc556895d027e4f6c1ed811b09ce05e24a2c94515ce1c943ad49458b1e166c2d38abf155a257408d808f2681250e3dd87b50f7e2bac5778acd0cb24ee249dc48d26ee0df2493c7090e221d6c57348e7a10608649314809804a004c483931d05910e260529003065648b2188d3a52ce5053602e80a9014a004c011900122b605340d281a9035e46c4881812302d65b7a0a6d22b014a400427e8505029a18e4b6f83110a764a5426886bf007e56ca0a6c0a721260294800814d01ba46c2188d22b014a400402e802500260e220a6d22b0152456c0539093014a400402e802500265b7c0a68659252216fc18891032a960e2618f832323ea0c1c16143118026006c0b593de829b029480096df029a48ac009801b131e26e4137809126264a54341835f065627648fa414da45602a48ad80a721260294800805d0a1a0094009850504160864948814d0c66031c42e8a2b278229741ae83572c2e0b0c1f68a0708ae31aa0a6c0a7212602a48ad82190cb24a4203cc0a9087a4cda02ec0a500f23f540548f9f029a0fb402e9003120e0c441c4885d279e2a2a1c4ca5314ca2bec3da87bf0e5629b452e85fb26c50c4605280791faa02a47cf814d07da0e24188801300362b7c4fc894d06be274c048915686874bec9688319062a13c40068190829b01740d2838900f202947f1844d11ce110c4048a1313fa11840a68ab7120e283a0a6c3110712017405280791fc611344a2844304ca27f202ec389014a02a403c8f9f014e3dc47ea8dd11baa0c4402e8971127605344ce83431fc611044bf826500ba0e244b880a500f237546e88fd5014e3dc40548f9f062224ec0a6899d06863f8c220897f086a25ec2308ab7120e26621a1c0a908020fb41af897b12da217456f89e115fe0f444d0897f08fa25a43d88975041a08541a1414d80ba0e2405280a900f23e7c7ea93cf11ce25ec1f68fe280bb029405480791f3e0c440098023029a250c02e844527623f8c09281ab03723ecc4938ffa80bb250c0a680a5015201e47cf831100ba06ac1458fb280bb0e2405280791fc6113c50389fd00ba400a4a1c14d135a269c0a680a5015201e47cf83110026008c0d881b91f12250c7fd49a7a79e0e2405280a900f23e7c7f1844f13f206044d392c32006241c9e549ad829a029405480791f3e0c440098023088a4ec47f18125037217dc7fd414d814a02a403c8f9f029a26b40d581b91bed26b651b8907029a0e2405280a900f23e7c0538f7106223f8c4d68fb3041a288454593ad27f52886220825b128926b605280791fc605341c480a91f3e288456f844104f226b2510c0a500f23f8c51b8907029a02a47cf8a8b10ba116c5108afb0302590c9fd4a2186ae029403c80a71ee23f545398a20946f029403c9002829b029405480791f3e143427e86051ff606cc0dc8a791f123f8c398838300f202941c490030eae05345414389814a02a403c8f9f0a1a13f456c8f89227a0e240d281b31bf218147fd4389a27a2bdc03c80a51faa0c947e2838915b20c7c0538f710622006c9898eaf2592110c51b836501be3ecca91900315162a0c24286590f5528de1888079014a3f541928fc500364c4c89e8af706b6029475780a71ee23f5406f8fb32002400c0fa83451ff61e0c51b52c9933a24ec366807b1326280c4b6513d80f202947ea83251f8a2bdc188801b279e114489e897b12760c3c4ba835b262625b48abc07b1d5d44f657b845115b24ec403c80a51f1202a47cf8311034e3ecc1458df9814a01e456c8f8901523e7c0d381b31bef3ecc32d8ffa95ef029403c8fd506523f8a56cc0a500f23f5419483251f8a0e1c7f14ab78e1658220a6c441088a0532534c7650f4528761099156942f1cc499c4a0387b21cbc15e839493db0a7415f89ed14f901763de87bf1426283c395952280b7016c02e87d093e711e425349ed87964dcc17a49c987ba0e4a4e0c2010baa1e324a9c3dd0e4a0e424a1c5f70249239e228844f12e12026226843713f105369c68a0e80f30c4400d80a71286239c836807910120534191931320b9202601d803d204a0e1c82e414d91ce01e418880130036024c40480b10fca22540a6429385220aa20a6c4d1014e424404dc677096901e605388e720da250c4e088090622) (q (ReplayFast.packedGroup 6 0x138c93349e5a33a485c04f8bd10a260fec4f2955f21de02f400a8031009e497479b831f23ca543402b82911132224444a87c7108a03b48a786bf2c6a57041f580cb034216d445549e583e60fec02791e50fbe3cdca6f831f17a243bc021867d24ce0bbca7c8899105e27924fec09f00be1364af249f58a8215ea4f6d26913da479435d89f51e6e485c19594ba93f316dcaca49f58a5239a4732957f2b021344877921700760cacad949eda4d21aec19886790da223b44f692fb05de3cdcb5983412d02485a4f6c679066200f435d86d111e220ac4f2d5e3242d276629396cc93a70194a5b96b3012609bc0a249c589be4952471c52901ad194642f88e30ca1270613a966290eb10f4a8f47a188da1d941f788750f4126f60a69391174524ce078819a80eb12a403a893293731464a9649ad8f564dd423d845a93531d8c3c646358e36102c31a49a7815202944d0d4772921264e398811b2b21257608a89c4924f1c3435683d30e9921762108635854e0df22c6c70b0e9d124609a815e886321ac42943118e220c42120c2d105e9056e38b837e829b1c441be40f987ae01e6395839080b70f849e34023814a0534011836314fa01e402d825504ca09ac12f89bd12ba2b344c994bd27de04ec0bb86250c6a045c55f8307011e2ab454a835f0b0e282c7e2832b2399016e03c814d0046016c1af80a5004a004c1658fab004a004c50582cb12fd01e601180790046053407c836314fa029419883251faa26e47ed826512ba023c26f8a9481f302940538331064a26e47b580df1d51016e02d836314f9016e02d807986be282a02dc0f913260f6403c805b00ba029405789b91f560c1c1c381751d4a3dfc0ab895c81f30f6403c805b08020174226843708a2282c5308aeb01f20e2c08a811f12ba2ab42d0952315cd03e63b1846101f225741e6848d110621ac962835b145d03e605280a904020f6402e817502ee023c09f8a95157e16342c38acd0bf22ab203cc25504ca097c4de895d132604ec08a817680b702a4052835f141601e402d826504be25744c9811503fd01e620e840515d64f3c530405b814a3ebc19591808047053405480a513ca09042188a7d0796016c4de93eb04aa008c03c8aeb02b603e407b81ff1326107c7d781af2239056e2008435089a1234530899311061d8c0c0813190d64fc207cc241086229f403c8aeb04aa029c07c8a6110ba12445778a2f0f62031c82a40f984aa02a44938409223a42f40c08115132501e612a80a900f2113c53089271a8a4e644c94023829a09042188a7d00b626f412a93eb13ca0f2c0528025002629241648023067e10042468887110a215c46c813102b60dfc388871701f1056e5248a7d04aa056c4d08aeb0f764c2c57349a188a64b844c98ae702024e1c3df8aad0bee2b320adc0f714c202a40ad845313260604894415b94c2100452480a9014a2bac22c87170ec62702098c40110ba10f421d8aef15d6264c38b87610f620dfc3c685d5270d016e0a68241086229f405480a71342016c530885d08fe2bbc11d84670276008a02dc0a5029a09040128013086229f44d082c9067e100452493ef13ca0f2c05480a708c2008c09d823b02ee121c07b8aef00b623dc3da87b101f32b9c9708aea80b7221c42b837f0e221d745734023814a0904012801305920cfc2008a4906d227942188a7d0796006c01180a712ba0244132807b1d4a123477c8d971d7e3bec01e888700b6203c07c815b1da204c409181a52be903e601e80fb01f257d24d0d4bd0c1627941e580a9014e01744d08401089e10d42268aeb14c2264c230825f091a220c9f482cd15de4eb49ae8487159a2afc11d8591027625724d0d3ef297a143427e80a9014a2bfc5308927027605dc08a811b1326097c2038faf1352523a493c9e50152004c00d895d0122099403d960d1dce0fb477d443193ca02a40128013014e10c414e82c908822b7c530835506d628bc1688469124e26f49f9847904762afc097813b0e7225741e892db05e5249e56f8a61018e249c1278257049626b44ae49278152029c223d045208e0fb4818443181520294053833f06aa11042188499088e28bc5248a6113260b442348927137a031c12581812061249e1e283690152029c9f9823b157e04bc09d873910be2574405807b04b603ec0ad424193ca02a40128013014e0b1c49389a7134209044de49a1941602a405280a713a626847d58f69041a3e5a4e9ca0b13ea0cc44dc8257049626b65668993022a4ed24d3ca0b124e29f41b289a7135a26f412a8331137302941928fac935b02a40539466934f282c0098025058e29f4052801b014e26847d58f6904d6037c56694d326912686053897f01ba2676195905692ff0cac8b849698b4e25363889672928b00940098943860e0b1a404c71f0ea9124605484908f473f7c1928fce87131d8c9f842cd8f621d843d1414d829a29f41b0836314160294053892704f609d41ae84a3132626f451780af018e57fc7b6414d89fa00940098505029a2024566853b06ae0d6c50589e5058e249c9858ae712860e242c7859b157e2ab409f969f27b62b8c27386a72d3a27d41664809829a20241ab835b124f282c4ae80a5004a004c00d89e5058e024403d934a901305340528013003609f44c98357141602bc1ad85392616279454a809515ce) (ReplayFast.packedGroup 6 0x12c1838e492c6a21143f480dd1c42196c5568e030076071caec4aad83de05ac983828a885727146f1803d063e0db41b48aad0fd220bc2154aad938a378c01e829d140e397418a8e87063e361c1b380b101ba06940e38e211c06196c6694a07938a378c18f836b06da0da419b8e491c6a58d401e884113cb20ac215c67d055d0c564e28de31b0e0d9c2158e35062a06940e681c3039206dc72e8e211c063834251816b009203c4a88828288570c7c1b5836d066e392472e9635287610aa18ac9c51bc60c7c1b7836b06da00f405887e9108a392418a80c52be9271618f836b06da0da419c8e351c9258d433e884110560114157442b86d60da40e6878b085513ae70693e31d0d019e033809328f60252033c06900ce4b4c181809681e7088c2e681db0339026e0798fed119e467404d8aac82ab144432a915e8137026c46780f31fda00fc93381551e6e39a47328065296e5acc0a2804b23ca19ec27587e5112a271425a44eb81e63fb4467919d02aa3cdc032809b1cca39a4a5b96b3028a012487781bb0096479401f83310161026e467919d01e63fb401f926702aa3cdc26884e724aa492c04d90ef0aa206ecb47958f11220024503409b82aa3cdc273924b24aa134455b89e509d613c42da8acd24c615b42db85bf24ba453c0f180f10136068444c889107d6211444e95ad1372420c00596b306820c7490b4acd82aa3cdc467919d01e63fb47348e650a4e037484194b7047251aa55fc6910db92ade0aa8f37119e46740798fed041652dc55649e582aa3cdc273924b24aa233c8ce80f31fda27948a7809b112222c4510926311ae2ab606e90829443190c2b685190c35026e26880f31fda00fc04d926693cb055479b84e72496233c8ce80f31fda00fc9338e691cca0374841852913ca545cac091e493cb055479b84e7249603cc7f688cf233a06a4268926711224b4444e818d00122792467c0f31fda055479b8e691cca233c84180650a5252dcaf8963f041608941149263229e16fc51084d124aa2a54ace90ee952b53942a8881915172254b474a2182aa3cdc467908300ca57c4931963f229e16fca5b820b0a5203cc7f6803f24ce2984a2390ef24ba19dca6d48cfa4ce27140aa8f37119e01ac2738a6121de1494a23925d01e63fb401f92671442479433d84b511361fac19894a094c30124a1a4a2182aa3cdc4678a0b89ce01ac47348cfa4ce492c26a805f119e2244503c89d13cb4f5493449d382d64c4a473c04b25a9233e93384d501e63fb401f809a90031544ae542ad912623e2147c69111d503ce079914f055a43bc076828f09a2055479b80470086557c2738801034a4954925889f0aa2233c4f2925d0b765434448889725a220149779645020a17ac1058591296e420c06495ac919f0a3c0aa8f3724aa557c0d282ad21de134407995b1229d0ab692a932524ba153414784d101e6453c0aa8f3709ce20045e888e72496227c8ce88cd11a24b4444a84b30002000c4dc82ad2d21200614781551e6e4954aaf81a509a203cc8a78047119e200444988e721de03b4a86804324ba55644f248e782aa3cdc92a955f034a144c079914f265e4c948ce925d0c1316eca2f42ada4c603cc8a781551e6e082c1068b0721050a3e079914f02aa3cdc023828f233a1824841820d2d625a4c18f9267242e479493486bf052219e42918345298e4b3c4208055000220ac04a82eb0559182614781551e6e011c7348e6513a6019402380b929a213d40a29422851f03cc8a781551e6e1f7c92e85bb24aa0a3c0238e691cca144caaf8bd113b2274c877926311ce420cb2285210c76206440b88a111b658ac30d924b0ad21822328c52509950a3e92a84df24cd03ce32881e724ba077c87781d9233a06940aa8f372d620c7c93380f309a24954324854f0cee5434021889725de17ac27892fc81e7055479b865103b2077c4f6924b24ce079c92e90ef034a49542a784d901e6149c934954124c503ce0aa8f372d6203cc1af809681e719440ec81e702aa3cdc289853b0cba077c4f6924b24ce495426c96b1051e03cc034924b24ce420c90b835724d21a6c3488345198903ce2e6804728ba50241da80f3027e068cab3863693db011c03585252cf519460aa955f1e6d0a3e0aa8f372abe055479b85292846011ca5c80651cca39a4a29814509a24674ad29263034a079c0ef925d2b7243ba0aaca61233a27b47f68155229e07645059083043e52e400a8011042f067428080d283d720ac420415593da3fb4530919d02aa2f44877855124a9055601c8155140e12ca0aac9ed1fda0554841851303d6069405e80b90022592a0f5c9ed1fda29848ce8bd121de03b444b8805007228840824155814227b47f68a61233a00e47318e6700ae282c0d281f303d65a4c92e90ef23ca15542dd80ed1516224444b92d10f8e20149779645121e0a3c08285eb042a085c0aa81570ca12a2e4f68fed2d26479401c94f924cd29f62a694d494f3043c0174a6194c203847f64a738b6e17b2536c4ab2881298693492172d2647943619267064a52ea52ec1e70b8e144c052852907f6005400c879b046655ea529c1a72ae129260d3955a93cb4674a0f81f313ca420a4f6c0db210627b49334a378b6e14644324a2f89ba5792515c5cd2bed28860ab92549427575425a4a0b848e2794aaf8f37140f))))) (q (q (q (ReplayFast.packedGroup 6 0x234cad242178022005410f81d9042d56b635f92fcaafb4bac33e832f2af956962dd8555036617aaacac3412921563e3a0873d0c6155f63c59468aaf316fc45488f8aaeb028cae45571adc64baa2f6c78b037217b2ab6c7710f4d559e1f68b7aaab315b4553554f8a0213d44c98aff0bfd552e4c983932a831cac2145217814e12a4296951d255e08a4a0382df05ca2bdc2674171809605c490b552d9bba376ca0355238b7e5792a83c03902a20dec0de950725c951360d5815106f65132a8fc4b52a374c9c36a551780b226e2a88c54b0965543e35d89f8aa1322542595507801a040aa81c6bb0a362192a80c6bb0a3622a2a7fc551149153e60d685bb290953dea86933b279553be23d87aaa78b1afc19493c4a9b715b4a3d54d9aa1a15540df9201a402225aa69c77507f953462aa8551235552f68d5878b232549a60519268a83f013ca0f48bb9176155aa52c6bb0da5527e0958029059552562df92eca92357749f3548f846a4aba1c2c16f070951ee0a99402a8ef000c9689690a8d71aec8c65469913223cc36b546781425402509c67d14255176380867ea8af19f433b917aa8831afc71a543b883226f2a1ac67d27c150a614695c0a8470dc41ba82c8a83f0cf49fb540d8cce143aa04c2b907b211341c754038086154498f53fb808a543a9fbc1f7016d4fce1b883750de21c0c33f82c881df01240b380ef02490c261848301077d4f661f5831ca7a307840d04237846e4f449ec53ef82760efa1c2c38516754fae44e93d4a7d307ec30053e78d7e0c94a6c53e3a92e27129f0c6bb25f94f7e2dd81b925d94f66734823ea79f152c25842378096019411b93cea7a3012c0329469292d4f3ea3483bea6bb14b49ae53cb835a00e40a880ed2a3548b62978235245a068a9e2c7850da54ed62dd93b4a78320c436a487f90fe23d29dbc38708ad4ed60d685eaa75f171c303481582a2294c0d380ed10294eb647986d48c37083c2df861aa75702842df950314a54e6e0df939aa74b03c40f08b3aa7371554a7f52d781424b5a9ccc3412a3946762e3919ca72f171cabe536b814e0194025940ca247019403884e89027204c9b581bb0392448a9b5c81326d642d29c8c2c12ae94e3e00a949ea71b0dc41ba82caa70f3c945298eea840b08248698204a70b01b4ae9537f870e07b49bbc4a308bd4dce0289373058a588c16582ff060a4d241ba8f36a6e70dc41c2950907724dbe03794a8a6c70d3c06b535f80e24abc11294a8a6bb1cfc3a08071099d46568ca81cd039242f28cad195038e430a9aac1c70aa24d2e9ec80b0a6930d3c11480d0811b023404b5341aa1a515cb22533fa44a154486e4d67aa1a4f5ca504939a36e0724862430b811a54741a7834d255e14b42548065014e0124734947d281a05bcace8e910e7e133a046d51d069e4abc2968065061624e404684cd0996505c0a392c092730c2ca8e834f069a4abc29684a900ca029ca0689391d22133c39f866d1acd4cde148956ca60f45ec191918aa5af16fc43252d5858a588c964c35b01a949a62db86c32b29499e02c8ae6a1df0c14877526386ee0dcc0d0525d81a608bca5452558a5e08d4069524b83ba087c3cd922d803a034a90bc3090121479607881e100a20e1c09545cf8ba2173a8cec0a7138a078cb67515f844201d4a2151578e8e16ca8a7c52f0456035a89ec691272544a600c802d058543be1c082c4a1a703c40d1508388ea223a7f6c72f07213cdea0395069d231d040a383be9d0f115c0c9845e9ce3147ca524d6780ca029c181808d1acd39a60b3947c9ccf04eca544e65827605da731c3870589284e0228a1293fb146c4fe4e5d86665a8a623c3cb188d392602194da9c6b0c94a774e2181424f924d6d3b9135938362df954a9c071c2cb054df9808a53da6fbc0432ab1378e0d395b08d9713c436549bd879226f242ec71310b9375628e962a9ba300e4b4d4c6b866631aa6d4c3d72c3535363878d4c9b0f00dca7c49438086525248fc369123d19be3378942938311e44e0414d87920532166c467059929a62368a689a8b1494b3e48278a2a209a669c513017933161e4961c935f110c4d740f9888a03e2583c3db21a52bfe395960e95f704fc9ed4af78e82500a577c6c3063504b609682c495d712a42874ae789aa4f52571c5c70c092b7e2e381dd0c092b6647686d4959b16dc30d49438eea1b12215c06b14c10dbe31e8878862b1534269968e80cf0124530816b03ae019c98296ae806301240b592d6801f0c540188de301b636a406e8e211d222b34743809f007e003c02a805f1ce2149427396bf14c2380c0e4842b100a225ca4a86710cf638d41b6c04b1285003e01f8e9106de0db43e387ff001e39c4273806b14c2380c0e4842a959b00c46f180dd1c42036c6d4809f155a39c402f8aad1ce23a44007c36f06da00fc33b84d5001d2ade44884b4955b14942739446940f4bfcb1b44eb8b82195c300436780a25a9a018c315013e5ac42898da9259602f402b8031009a0d9c701442b86de0da42aa810a86cf0dbc1b687c70f921ffc40c836b034a0d9c71081f303b213aa1b3c36f06d205440814315862a36a402b809f06ce0c7c1b7836b06da0ce471a8e49006e10aa4e2c1e3285110aeaa7963486cf036c6f14315863e361c1b3836b06da27146f183151d0e281c72e842b1c6a) (ReplayFast.packedGroup 6 0x1e1401f81a528155c3e0338b3b214a51a483f90710d7e1e14028803f26a6502cb7588f1039a40f444a909701e24e5c3cd84b30442152c447812504ee5862a34cb3b00ce00fc251833703da0e1c9bb84550ef60fac83390710cee4916a3484b4a0cf014435f951f0ce20b2c014828d02560c6c2a5950910812cee033832b0666419c59d924518f15c360b596f9a60a4c4a922c03f0cee12d4448889d113223cc46780512df21274252970d04f607bc06d92451cbe3984b878f34ae1b129424e803f0cee12d444c88f31122014404e80db2e1a397c7308f3502d65c3e18394ceae1b5bdc3bd970cadf300fc33b84b51122227444c88f3119e5be40f780db242a4916b7b878324895be604e80db2df25c3479a816b060e0a2c29c8096ae1b227435d85232dee21943c185b523f249167978a0b2d8e4912b7cc77b0f2e5bdc32d93451e692cee8338067167619dc18f838703da4ddc3bd803f096a226447996f70656036c794946380a205ac183946326252cee01f80670656419c59d84b5112e4bbc44c88f309460c7c0f6838726ee1dec36786bb255a036cb814b3b89460c7c0f6838708aa0dcc9bb876d00a219c416282cb05fe391c0148b3b02564bfcb28847f050d419e199832b20ce41a28fcc65b0a221812833c03f00ce0cac8388677096a2264479831f03da0e1c9bb8ba58ef65bdc8394067a0ce019c5d297012df247e2b85c77b18fa4ddc3dd8907195d5be601f84b5113223ccb0d889b0fd602c4b7c8ae395c6026c0e3911695c7069436b877b0f0a1e0c876925b035e196c2888ae322995be601f84b5113223ccb0d889b0fd602c4ad692412a6b1b5c3bd878321c206bc919865b0a225a448a051f9974a5c0401f95ad007e4f8491e4ba5974a128c6354ba5974a31aa898c0ed0f8d2e961988ba51c5f0cac8eb4ba58d060c7c19896f9007e12d444c88f3015e036c44b880511224b443f68ba503ea076cb858e2f0f061b3c35d86cb21a938be01f90d11c5a38bc89880ed2a6a47e432c970d0512082c113822d0606025c1b284e7068235548f4570d829604142a891eeae173c6478997058d765bee3c186ce974b2eb45d2853905165bec5e4516f9ebe45bc951406780ce419ab7ecf33039a3d42033c03f2dfa019cb8084b511361fac05881a5113223cc06d970501360734b84970b2c363a6c74e964f1ec15c2e74c8e972c9e3d7ab84c03f11361fac05881a5113223ccb83961b1ec245bc9525705807e12d444d87eb0162069444c88f327c24aac36b87851cc23cd472f964ea5571b5c3c287831e6a496c8b7c65b2689019e01f96fd2e0212d444d87eb0162224444e889911e6036c0f684a32e0a5c1cb0d8e9b1d3a3d840b5828b0cb6196494c92a5255606dc6ea916f250a139c0335707a55a3d7c35d852302d6177c145865b25455c1601f84b5113223cc0f684a327c21b4436b86bf0f065c14145865b24655c160b58f28ae073d740b5828b0c72196c32c929525424a9c3c1854d0b6e17a2b80c67d2dff19dc0b256fd86620cac19991c906621a0c25181ed2df2036c05796fd03da14e45d656fd974a2f24145816b1e365bee98587bf17a95be633b90a786620592833c03f20c612d444c88f32df6429cb7e84a3007e418c25a889911e61a0c19896f920ce40740d281f520be1e0cb7ac6cb0d9d429e01f9063096a226447996f50da21b5c35d90a70f0a4202b7ec03f20c612d444c88f30d06128c0f696f92df71b4435d86bf20e55be61989067015e2eb45d28539179241943de96f78d761b3ab7ac33106664162b79c029002e04aab02d6850969544601f809d0d761b4ca0588f1034a2254a889604a6ab00fc9aa56f18d765322b77c90705915bb633e946925d553263c281c72815457e84a854d213508762e3821d22bd398e19b8e62a2bf07bc02880a90b8e5324078915eadd71e140da940a8063359c01f81cd01621f9444a84b30a9615349149101068600c48ac56e584160332b70c77b28155b76b6e828aadbf036c79356dd82760a1ab67c6bb29754dfe19b937e933b0cc44ce4acd8ada2b322efc09d1132224444d88f310ca1fac36a85df01615b361989346ad5f22746ea534582d64d1272ec1cd1cb95aa644a9510a84b19f436a434387da06d41a194248fcf00fc0e48555299a1f9ca5056a780e2132ab51d21b27ce47a279ecf4709a63cf2b4fcf451e77134c79d54dd9e9a15347aa47e789e21f9c97787e5112a5372a3ac78328e94d2e01f85ff0c0a152c0d2934aad3743042a690c2ad23171c0f48604ad1f134c26a9294ad034a0426f9270acfb3d7426f8f4aacf74a1426a92acace7440c4a1928aaca701240a253a5870e4e920a2c0652d660514a5b556b83c6171cab5564b9e4a577477553af83c64ebaabbc5110caa55daa9dc0b10ce254ea9b5c1af2bba509290bc06502e2012caa184a926ba4dac90b4a738c7e29cab15c3ed0685587632b942cac371aec97a428f8cee00fc26a828eac3307bc214560f839258363c1940aac17146496b46c1895a0a5c01745bd8d8216f443256098b8e068aaffc1f5085157de1eb83be9c9316ec72454b9abba224210bc217297157d62a6952b1ba1577628f92d6ab9337442dd95c8aa33010ca8c55d582ae06cc08255d383de510aae4d50311212f1ead28bc72c8956e6a0886d6aae31aecab855b1aa1a)) (q (ReplayFast.packedGroup 6 0x521ca6bc6bb2d1e5a040358a612e021f9c88984df2205521e3c1803f2c1e502c36981a5036e4f9414582870a9a05ac11190b2a67f1e0c01f967d0d7603cca52940b27ca06940db854d050e3d1c1118ef0a3f700c44a294631c221a0c26894692db647ec33e94d70d761b449f294870cb24cfc3cb96a90f0a3604658859f06be4a243588c50a67f00fc4a2867d0062535c35d86d111ea1fac05881a511da4bec26896db094654241af809702d65444a99933ea90f00c44a2946323f619f42688e1128d25b6c34194870f2e5aa43c28cb106c256d2b54d24d09be4962adacd6d1b021efc6975487928a00c4a3194d70d763844a439468aa2305f49555509935a32cc63e87b5195d535e95084df2515521e01884a323f619f44a2803f0da223b447888f527ca4bec41587eb01620694145816b267e0a44157831b06f204041f584592212409c3bd8780a3f747ec26f91eea8d33d4426f8f44a8c71344a23852528c606940fa94690d765a3cb405469807e02c43f488f328164bd436887850cfa4782a31c5010cb647e4a56877b0a964f9436b94a5285319f433b9204a7cb00fc47888952b965bfc25c4e1180621e4627187909c1f383c70883bea60b148443252aba126423c84680f38a3e03ca922c783294945be44b88050219383633e81649677148c432494580620cc4195894509be138c26a91cd1e42282c90c4ae381b641fa4a2c9450062429c1958f272452282c269921e928b00c43c8c4e101b64242279c4f325de17ba079c7830d76027431e85b713f257e447684af2ded019e37e8792806300fc01880f300ce1e4433b84b51132226c47987eb2c362b8c058479180ce03cc018803f0f22251488a88cf26aa4a5a4a2cb3b007e38349328945247938366b3803f0d76148ca6492590cb61444a88877b269617042e3925f1c1a452a59dc03f222643ac29187851cba5c4c88349458d7e53223c8d0a52056428cb78907e80cf00fc07987910cee12d444d87eb0162069444c88f32c36019c19b803125fa1b5c35f877b22de251488b8d67254925163c192328f23019c19b84a301e600c401f8791128a06940fa80b10fd21f944228895096a19c406d86c9060e0db41b2828d06824914ae09519245125163c88067066e128c0798031007e25141838a0b06ca0d0459d92451ace49dc95092310a3a017c35d93e10ce20db4a32828d11ce4b3c29c95b4a48b00fc86f9113222a441c35f93e10f061b4c33888ed06da4beca144b3b8946019c19b8945060e0d94079803f0cb645bc143877b09060d4414a836d0ce249124a2c0f300ce0cdc3c880db00623b846b38f510cb614448b78f5d0ef6148ca88479180ce0cdc25180f3006200fc81590711ace1afc84b81f50cb614448b790a3050e1deca059511035e147c81e822321391b267708d671ea103ce033803f06560ccc59d80f318f219dc25a8891113a485406d8f1d14165b1c90540f396760cac18f803100ce00fc25180f30cee12d444c889111e6240444e86c903ea036c3c846c980ce00c459d80f3007e19dc25a8891113a1fb444c890111e6128c195831f01b61b243c8c6cb060e282c1b283410f22488cb6392408f2319dc195879124664aac87047918d76148cb7b86dd0f061a4490d46cb8cee0cac7958ed525563c8a364c4a30cb645bc143877b04165bdc794830714160d9491083411aa903ce1958031007e027486f923f01e612d444886c9034a07d40ed9231227e1e0c365948727c91b2601f80f3096a2264479832b0062437c91f831f255648f491896f70ef645ba079c32b00ce2cec01890df063e19c436486cd01e648c40fa879081e702740e494872a1a036c4488f2710ca0c1c2dd85b7271e44fc07992368f2343bc7228e470946196c8b796dd050e1e443c78a6d2dbe012c183894506ca4e3ca32848305bd41d6a6b950c974b369c6d283be96770ccc1959069065641d401f8b3b0cee12d444c88f306560c7c018901f255641bc0fa8ba4a5571e0c0e496f4974b2e948b7c4a30cb60a1c288845b2d2211fc32d85112dba0a1c9fc8244a0cf052c0864b3b865641c2018c067007e2ceca3480310cee12d406d8899113623cc3f5961b016206949559067013607347b097091d363a74b86506789460cdc1c3916f08aa518c3bd83eb20ce3caa955c03f006219dc25a889b0fd602c40d2889911e6586c36886d70d7e1dec3c2921522df0cdc1c3937690c315347a446c78b421d42018d70f007e00c425a889b01b61fac05881a50d8e3a6474b8f5f2e1a5c1a363c03f096a226447993e11d2a3a4c955970d1eb900c6b8786c701364ab474c8e9701b63d7c4e99305247e0d14018916e8d8f00fc04e88610ef61b1c3c2878324ca496429181ef0cb647e4b0c85b50a9654244554861807e21840d280b10fd223cca5293532479218601f80512d523a5474980db1eba0c1c43089d30a964c1425988d32e055aa6028803f294a5bf447883072d522182b7ec03f0d76148ca0580db2dfa5c4e32d85112a215c3e01f833703da0e1c9bb877b094611541f590672e1e19c4a8f80db0d76518c7ae570f9cc60c1cb6f5469967600fca34970f0cee12d444c889b11e61fac05881a52e22026c83a81b5039a1afc820909b2a3e03c49cb879b03321dec8fc57118da21b5c35f878520d15c3e59d90a528d241fc838970f0d7e) (q (ReplayFast.packedGroup 6 0x48dc73886772ba223e2503ce411c864b4a485c03104525acc1a0963f2a8600fc34184ed2a9e50a425a8899113623cc3f580b1034a4bf436b86bf2cd113b604e83310656504c8e8912b0d765422114c0310a5200fc50384ed04523a5433b84b525fa226435f88f30dae1e144858785069a0d3c7268e4b242a3cdc25183370702487274ac0310a5200fc7498e9522824a9c88992c72a3a035c0379281043e501c28c916b060a16fc60c926525da48f2889c35700623a54749834d0a520d3c79b923d0d7e00fc97e867126e643bc88994c924c945068a7933f247a19c4ad6422989da281c0188529007e1aec9f08677019e4b1ca8e914f01ae0074037806d043e08a48b3833722821e1472e96eb22a2458428d9712a28300fc9f086770d76396c8a08e592ba648828b3c031140e13b4067914f0a52035c11487ab258e01bc008951d007e4f8433b867128ca4e341828f371d1e1e7c2748c92819f00fc9f086770ce200c42949167267e0d5c1a0809d2886034c10f80cf29ca1e149b9913aa8870d6ca3240cf86821aec04e821f044a033ca72937328864502a72c6bb1cde3a3c7058e710b7e540447c5443a1de128c9b994a922760dc41b9877b08ad4cfe1a7834d0a5257c411586590022563c708830506a64e3479b5167868200fc9f086770ce200c4294835722cd488601f93e10cee497c92c851f0bb9459e957821f26ba59dc35d937322761dec8b387852281459e9ae84a321de4d7c1b8837308ad450692f914b26d643aa89dc6bb294a502c47688b51ce244340d7916689db0ccc195831f140e00c4294803f228244ec91e8677096a226444888f3113a13b4485d2c701ae01bc7268e4b242a510ca0344ed8a520d341a78e4d2442392c79492151e6e128c1c0921d0d9e13b4b198569121648e4a8b922a921714a41158659121655b4317521d8ef61e0c22f81f5246544ee8a083330656281c0188529007e1aec91b8677096a4cfc44c88910ef61e0c480889d29ca4b1c8a780d700aa087c9ea913b2bba4872a72c3411ce2539490e92671e495396af8805527aa482c90d85c103ea47e291bc333065600c429480ab246e4b1c06b806f0452391472395df1e6e510e1828c18a46f0ccc195831f006214a4055834d069e391472395df1e6e128c87783810ce24cfc3bd878308be07d4918514186660cac18f8a07006214a4b3b935d255e5474038820b043e08a4112834d246e3ca4725923d242a48e48a092f726be16fc44890ef25a2542ca7284cf21c22bdc0f69442a46f00c4a8e8341255e087cb3b833306560c7c01f809d0d7648dc33b84b5267e22643bd8783120239c4908922f0946196c28895ff03ea0a2c3028543121a4dda91bd237227e542628f95791ce1281ea848683006214a401f954f285212d497e889911361afc47987eb0dae02c43c281a52cd24b1c06b801d002201bc03682291c9a392c90a83bf140e54d2b34c785242a128c1ab970aaa9f00fca88d70127c15426a84832b066200fc8538677096a2244a09889d1e1a499c8e5550986560cc401896772a3a504c78691d123a60d04156c6bb1ce20ab497b54d780ca4d24296935d2a3a0234266834d282e4b4aa5ac5bf25db06d4976548785d60d92a34c7852949518e19b90eea88b0f4cb34541386620cac8ea53e589c2134c7a04f3d9e7a138426b926c8bbb1e0c01f809d0d765294a0588ed11e2219444a85dd09654cfe01f84b5264e5bda79fc67d2a3d3ce6b4f84e109ae49aa708c5292be208ac32c914f270a004400f806f28ca0d3ca1182c9077e0d541ed82889833128ca09494587661a72215d15f09a2251426f84d5220a10ac9394945a2be134494b911509a62984035928281e73d7c26b9282806300c4079915f1e7e2514268803f1832397479c809b066e282c18388e7012e51940b586711c221f9c882515fa2be137c2718f4ca2bf3d7c27092969e7f4a6426f92ac9e734f242ea803f013a1aec36888ed11ea4f943f5915f0162148c2ee8864983303cc4a2803109a23cfc99f8511288e2ab4280967b0d7630649e4865b1e721b429e4c67d0cee481a99fd2a309be4a3279fc4d116761494a238f3f28d14b669558f4d09a63d0a955c4e125b149be94684d324f51e4633e86d08da721549e440f3806225143698c1924de1e44268803f01e60c1c505809702d64cfc955867709aa1f9c87852aba52a4aac880533f807e137c269928121ee4aae35d960e81e71e0c01f967d01e61aecb07940b036e4aac26f8edb14563bc2955cee114563bd2937cf3f28d2282c8fdd1fb09be135493551fba512134c93b4f3f89c613849444c19928a00c4268865b0a22511c28085251676012c18388e7288a025c0b58c190ce2384479c86d10d765a3c9384f39807e23c447a88950fd612e4a5a80b09c2300fc26f84d32d0243dc35d85510da24c9c25c4c19803e0b24a3283372a9e552a59dcb3b1832137c26a8f3898332cec7a484d31e7d2cee27184e109ae49ba369ce11128a00c4268946323f61e0c60c8b3b0cb203cca6b8783007e0274a0586d311da4f942a685dd255621942918521252103ceb3e80f31eae137c7a34c198d06128c991836306c21e5c65c8c1919621ab47064b3ba8c6134499f948729ae1e0c01f809d28161b4c0d288ed11e24f941458895095e15342ee816b25562cecb39548789a2) (ReplayFast.packedGroup 6 0x3942ee803f0306385c3648f33038202c43f487e510fa2254259854b10c23d445098ee126aa3d22509cf271e661444ab58f5f1dea1e14245943e8d93385c0c1852901ca03142ee803f066e284c6d38da51ea21b240e1838701621f9444a84b5096619c42a590ef2c46524c73380d29427177406281831c2e039401f8a131dc206ec05887e5112a54647a44a139b4a369c19b803f03f600a418282ff27c63bd40d480b10fca225425a84b30ce2152c5094e178bba0cac79340e59c2e19dc2ee803101ca3a547844e178bba00c47834e118a9655da0c1c5dd0062060a509c051066e0e1c0fd949e89db070c0dd8edc8307060c78340cb8656177406580e48307037476640e58656177427640c58bba00fc0628677096a226447980e5066204c650392f50d7e3ca2072c03f018a17749a38a071e31031606285dd007e5b3407292eb1132226c42287eb016206a40e181bb1dea3d44770939707d6384479340e58bba3c5a062c5dd006200fc77c8331018a281c78440c5818a03042ee80311df203943fc883725d6226441783310cfa00fc77d82912922578c97282d1078a0bea062c5dd007e04c433b80c521460374ad68ec28263177401f90a3018a032c35f81830cfa4bac14894912a3e226444d8a1325ca21143f582d1078a58d405882fb08d2104c3b181a9026220ca0c1c5dd1c2e0312065c0dd1d85031685185dd006200fc04e8ebf1df24bac44c8891113621143f580b1034a3bec35f829127ce58d406280cb07d61f1c43280e9030616d40d08ee6a147177401883311df2385e06e8ec08bbb038485185dd22264bdc44c88f31c2e565c2ee91132146385c01f913a9c2f00c4195918d06660cac18f92f71122227444c890111e619dc01896f724ce385ca8e91829c2f46048c192af1c2e38541a683410ef61aec1ad835d2282463c3c18e71230e46240fd95832aee05d41c0892507d1450670b8e15069a0d041ae918f08be39c41c095832311428e07085dd25ee226447990a32281454617795e29c8339048be5141807e1774895913b940e00c48c6512b80620cc48b85113a5ee2264479803101c2036c82290a38656565a727c77b2ded177601880e101b6414485191131c9e46dc8e18031227654748d2851b0bba4712727c03122264b1c037913b0a52035c70f8e1d007e470c8e286bb27c219c472790c52de24664a319583292e44aa727c06f2276387c70e8e4f060a0d7c9f192d5224a0e1cb7591989c9f01bc89d8e1f1c9e398c11991992dd6449289dc32b2315444e018918b23860cac35f9113236e00c46b390c5007e0d6c97e8e5d0ce2398c8cc51138a2200c48c586bf0656470c1a683410a52387c70e803f06b60d5c97e91c50ce251940699113218a5bc48cc94632b064974895d1bd26d64492889c0512b0e462c7319199233a0d0c89250a38062059419891c30062515c74ac03f27c124869758899108a0d0472089212315393e0289423003e01b4a274e4186824f9c8c64e35a14641fca3490a4852f0dc4afb402980a20e1c731836700520a5c99a812a9c5f0cdc0f4938f0f35384614896349c1f0cdc1b344ed80623bea216c3ed2c6a00340c5442b8f0a122c21640cf827605ca018c4ed09a2033c0188e0f2afe535c2949447279238bc21587e724dd383e27680cf22bd2afe33e93e703d6578a276c03109da5acc01880cf09da01949a4834d157e56147088e0f1d363a749694e11865638d255fc0cf068200fc9e484b5113221147088e2f140e2afa717c3311c5d38d67278e5125a52a560ed828289db13b454a80cf255a3d84b4c92409c2348249f39240952b13b40678031007e281c7088529258e035c0378a951c820c1471a4e418062033c29480d7043e453ca8e8c19247e4a0c954916d119e146ca5a4a95819e00fc27686bb152938d674b8e99280d38462768e0f8062383c294803f140e1aec067835706b64bf474c86711c224dcca3292a9222a034c9b5821f22d9383e01f86bb019e2a5255fd207124248fa54ad3c925f9281e35d95b292434bac485c83d266d13b6067832b24820ccc1958331019e00c401f809d0d7613b4a8e914f0a524b1c06b8055043e242c04d8c1905d648fc33b828f096a454ca5c927e9217481c90191ed226e147ca9144ed8d760cac067803f068213b491f8677096a22644809223116b146c55f44ed8062033c35d832b007e4abc10f923f0cee12d444884ed0a3e4b5c8a144edacee48ea067c0310a52033c268944712160194aa1963f2d6655fc53094d7068213b445a94291242135493c87e721f12486902923d25421afc3c18e34916b00c4485963f0a52033c268957f2a865acc1a084ed29ae019453094470d76248433b84d52c3623b497d88b52d4639c43f390f4924300c4485963f0a52033c268957f2a865acc1a084ed00ca535c5309447007e44ec3c191fa921700c4067890b0062033c2688b3b069a14a4b3b92af00e25a9c26682252a4d242ea8e8b3a845308a427184d51e3d08a679384d7243d033e018803f04520194a5b963f2d664d241058225069a242c0b889d3140e033c74a8e0f0cee4bf427886bf12424382503c2290062242c03289d302e25614b59834d296e089410593492c7e550c1958a071c82383c870922b0b7e2a52720c2290062550c03293492d660d3448595850656281c1a0803f0d76)))) (q (q (ReplayFast.packedGroup 6 0x1b12717c50109ea52b4a158604867f0cfc1b242078346081a712c1ed070e1152711c4f10635385e3bd9576843b07bc10e4e0ba66a1c042b14da7abb606826d2c64722ad36763a3864d26412ef65b48bbd0d4e2efa6b4c05f1bf1359e1118659050d2bae1839465058a4c4c1bc906685ff0c1417f83be865b0c8c196921295c7543444b92ef100a15549a080ed2b4a082cb5b81048ca301ac2738650942700244dc4351874e0d424d6c06b09ce29824ced6a515d613a21d2c5a10b3a329a1a8c3a506a106460c8800d063521e60f684a3051521862b686cb8c821e7c6b446c98a16181a218c16b2df2593a1bac32720e10d0e32a9460846f1474290924682ab2b8c79940e58dee1572065c5230b7e086443c40c5807e0314065886102aa5acca5b8529069e039411b8677140e12d444d87eb016206ec0d481c121da453472f8e612c9908de0728155018a5acc1a094b710c200c401f82370686070405887e90fca23cc4228895096a4bac338837500960c1cac2813b02ee0f6c164828d2b82437c9aa922886eb4814a3493c8868708dc0728861019600fc87581bb01621f9444a951924a108de0728155018a5acc1a7834d068214a4a5b8861019600c401f804906160dd40e080b10fca225425a86712e020c1ca1182370de6391c73e8e6f07f20d0c18a8e0b272e3a121bace5b1cb2484cac0949123c103960aa80c52d660d3c29494b710c2032c018803f0862561409d8375140e3894711919b236256740724375818a0554a5b803f00622184218958502765acc1a785290196466470e8e1f235e56749aa90c482ab2184065803f02aa19dc25a8899113623cc3f580b106ea03740e0971101350dd60aa803110c219dc01f837482ab055406e803f10c2055406586cb038202c43f488f31c69055643080c5019600c48cc9051133a1b2401880c51416469428e80cb2332218401f809d23161afc0aa80b10fd21f8442287ed10ca16d44d68345238526b601f8319068635541f591250416434a0aad199007e02740d281cd036a46dc89285110b8e4e5c4e2847f111e055497c91af2d5e46f24ced199007e515c25a889b0fd602c40d281cd036a071c8db9125218a171c4e2939701e2012423f815504860ea40b3953890c3032c062803f06660cac43096b3068231ac63c9215141619dc35d920b096a146c3488921a84e2262430c0cb00620ccc195918101ba41a2365c0dd20fd1b268629355235d177602480952aca025a072d355218d032e0628031007e032c07285dd2afe0c1cac283370d921b2c43084b511361fac058826104be52dc09d8177093e14e463d4861806203142ee833701ca032c18386c92b0a19c48778e65296d1b2e06585dd018a0c1c364833701ca5614018803f296e04ec0bb90ef0ce20dd22eec0c501ca5acc1ab80c501ca032cb80803f006210c425a889b0fd602c41308683191614e46524431a8ae12d444c88452d663904503892122f5039621880dd0196039406283070d9210c401f85dd096a226c3f580b1037656b480f45dd807e19dc81581bb0162177484846c9866e00fc0148e63034a54ea218c03f019610c436480e5066e0314183804b019600c401f809d0ce219dc8779465058e398c048828d218a282c0bb813b1ace46948d791b700be5464717889122624492364c0cb006200fc8288677096a22644799597208917769eb951881cb032c20086c90bba037401f9063096a226c3f580b1037606a480e80e5203d1b262ee80dd0bba03dc0658401007e418c25a889b0fd602c40d486c90d96039625a8899108a20bc07246cba0e2281c83946c9a0c656b482b45dd819600c401f945706e910c60188375a5fa0a3e35f946a81cb524435f82912bc6547c97296350e2e0f141bf876308d210c49f840cb818a00c418f80cb01ca5614b5994b70a520d3c09d828f00960c1c0c18e6306ce56043348860851f05dcb6b8381093e43bc334867f0dd61c9c74383ff08ad060e1b883750585039606280cb06560cc401f91d50d765acc1a091d30cee12d444c89010f9e039445a91ca81cb474c33b96bb0d161acc8e6874723ad032e19580c5006200fc0658677096a224444e80e50306037401880c5063e0cac065803f0cee12d4448889d01ca060c505889725de41ac147901f037641b433b84b511222274ad7800927aa41ca147c307005206940f081fb206a41bc2dd945f20d9060e5059183208a017c9ea918c8263139cb6440cb865600c4065918a81cb039406e899c81cb0cac89540cb81ba41c2062c03f0bba03940c18677096a226c3f580c50196281c05881c11e69032e06285dd06660cac78e40c5807e060c33b84b5113223cc2ee8131007e060c33b84b5113223cc2ee86c90d961b24065832b018a0cdc01f81830cee12d444892d11132240447980e50bba3b540dd828f1e523cac35d96f70ef6284c792964b1ce21e7c0f48341135a4b1c8918bb49427144429480a70b8255dc99a84ad28190a3e294833721de284c03894651e3e0bac1478f289427366c6ce925d29524e149c346c981960cac062803f030619dc25a889725de22643e7889101ca17743648f230386284c175830505fe3ca46cd8d9d013a1aec14789f91e3e3c94ac192ae94270cdc01481e11dd616eca2f8f2090c31ba433f46c9866e07ec01482eb1e561adc3a38f208307) (q (ReplayFast.packedGroup 6 0x43be47686d0945f016428d8a2ea1a7568447a50a38b6e571ca8b46b5a5ee53ec93344c38d22137417786790d6a130a81ac33b03ca334a43fc42b10fe1b5a7e5c3d305e93c963c585f09d134bac44b88050cfa0cbca834e69aa2e4042539d269119a29ca47dc6bb0a361b7447c88fb107e2284a8a95c09cc7012c9f94e618392528497895929cbf146c3cf86410ada187a726d30b1ae1328633386c50dd61a025a4cd7726162d22577c7471fbd2ade71088cc94c31364aa44a138d865af499b49098ada2884a79953c91bb19e460948db93ee0a9450648b58dfa1e5222cc041037a11623f3cc6718220a94652445986f6040a185c13f0b0106366a189091a7105be1488aee811b0dec157406580ca1f9c0468049031a0c1c0b7830b08b21ba437986f71bd23a04992941f06721e642ae8e891cc239342a6878b06523272185cde5281e24120b7c08d031a56140b78167060e55fc024830b0fce5acca5b85292d260d341a790d321de1a6c9f984591d221ba437a873b1b9e375c33f86770d22398c6bd8dcb0a720d5c1948ca08fd30cec9fb461b864a578a0c6d15303191166046806528fa39a40b7965486a7176c258418d811a1f9c032818d1bd237941a984d114c2594a1a9c7e7031a01947e68459258d0636046830b0fce459c046830b2d660d341a783410fce06346e18dc106b6397a0c6c6bb25d6524444c8fd31fb6240445a41698ada083c30d85bf0356236c46e88171142284c0c6408d8fd25a4c3f49585011a0d4c0b487e71f2237a46f296b314160d341a78ff720024b4c7dd8de31f4e235c833900e8fd302341a981690fce454c7e6435386a613448b1945086a71344abf87e71f96137c7e241698fd20d4c0b44171a4d222420b4c0650fd24d24aa187e7156e56140b88169242e5acca5b85292c7e0d041a6952d228e43bc89d851f014216fc36186772bba575c4488691096a010c7c34ab78fd2550c04687e71f023f2435d80432c7e3e5c7e595dd0cee2ada3f4d6b30fd20d5cb5847e9ad660d043f38f2514161aec3f48f8f1f0e19dc28d86910dba399647c88fb1126228425a800127a91fa63f38f252afe0c1c50594b72b0a04ecb598e6507be0f6c025820b069e0d0429480a700861fa446b90350cee281c25a831f11320b1416188f30cd219fc99a96f70dd61c9cabb83ff2146115c9a0878b1f351fa602186bb047e1fa48c18677140e12d418f8899058a44a416188f3120219a433f85352dee1bac39386c51d0e143c89885c70f16461e3c2900aa3073ffc7fa906720191fa67db8fb31f723ec433b87e8a2f7190c2b6916b8a723592792d6b3068202343f38f811f961aec0218677096a2264480916b11ae3c928b5cfc91ce23f3a216c32908590d4e02380652d62557cb5994b706a609bc0485163ad620d4cb59408d811a454eb5883572d65429e1018655047d3c7e297938498cb1afc7ee408d8fce0234b59834120263f74a4884df20011166aca8fdc811b1164aa18c652d660d048bd808c98cb1164aa187e72d6658fc1a0916322a6147c05085bf2ae11166022829d0fce5acca5b852906820d341a78f1f09a219f4046813b22d645ecb5d96a711ae1a5c0bb86250dda1bec1ef83db29560ffc288835704021e4c22c8c651f0a3f4419290a6811b13443f3808d012e0bac55f8fdb09aa3f4a55fc045064a2afa8bdc4d12d660d3429494b7027645acb5d95272d4d45ae3f39167a2ce3fd426f8feea2cf13542698ffe9e3f5acc1a087e722ce458c46b8f1ea2cf1aec9759491113224047388fdea2c752447ec515f864a4bf278fd15329223c7a8a9d4911f31451e6dd8db9077d450610f8aa8a26344c47f3513b9b8e37141df41838096060a81ad0351f4944c6738809aa257205c46d861ca227147c9d550ef80ca377c6f094a8a1a7514c1a78dc71b8a567285ac895097142be402882ca14f0a4499b88411056225415784b906f615447f150a39f6a3e2c7fd8de31f4141ce3cf8fce8fd3010c2a8856d0fd212da833c64329b540d67c78fb91bc63ffa794cfe903563ee2792cfab1f2e3e046f18fc49e3f3eb47c18de31fa91f9e3f380c4982732b460986a7195d3c5e9fd867b25c53b0e0d791469d2b06a48b14e858de21e52737c3ed18e938be71793ff29590cb619691d3064e478254ac21f152931be382941718dd399e85781b5039a42d272fce692b3d38cea68969a98f3240436d4b7d854a1ab448f4aa9834606740ed83f8925f391c1918e329217242c9fd47e991222274a9e47e780ca1344b5987e700920d6c04a47e789a255fc29480312d660d3c1a694b7015601943f384df09aa1fa49ae808d2d4e5aec09d94170d2e52a438086ed0df60f7c1ed857d11ae18941ab83ff155252ac73385110f26080422b8c6b16f91fa68cf92711cbe43c433b86bb037624ba3f3c4d100625acc1a7834d068214a4a5b957f015601943f4935d011a5a9cb5d813b282e1a5ca5487010dda1bec1ef83db0afa235c31283ff295614441ab87e70f260804409845718f22df23f4d0a71cde3a543f4910109a643da3f4c03f037602c43f487e5108a22547424e95a3e6134c8f54e85a7ce20049144e6fa35e134c8d247e7a18a46dc98394570fcd399e8c29177294e43023c7c78f2da92df65be826b1705397e198832b2395396621981a09c831bcc9b44e358dda) (ReplayFast.packedGroup 6 0x35041358d20a8471344b1d8b3a89971a0c31c85390a661974a11941f1676132cb808d2f04aa3032265c6250c42132426593f705ce4732a11c6832a3a2cecb808d48a83f507ca13942301be4174a099032a84f4bac79f889709e250c2a11cec11dd2465c788541fa83e1afca118f131e7f011479f542381be00e479f905ea83f41bc06f8f22a82716ecafa42378d7e146411b4b518e021bb42ae4b3d96a22cdc2c48b3ca81f04eca06c627047d501e99287e90f2d4ffe294945b258d4fde25493f69bb70d146ed53f78a4a143a9f8c09b22da0fb491f53eb854a059247ac9e107f203c42e893d08323064447a53e9864a531a8a7c09b19bb03b40d881049947134c6ea4bdf8a2627625e2d677045714bc1158f1f229e19645ef857f17891f9619887e4993f13449374bf38cfa39225efc6fd0b924d243194bc58c5e18c42e5934886131ab41528308892f0f6403c449386e20f641df4399892e0e642494b6b978a1aa45b54b7796ee1aa45ef4bed8f0a1e0c9264beb8842104466e46118c22327c5f68617195518463088beb0c1e2fca308c6110c26328a670c405083a10546704c6b98d63f041928fd0a7c7019483c50e7838606ec87353078f6a4c1a000c4d50001205601a8814a4434d7491050a38cae428a1f0c3e10ead4e2607895a6a44711b4911526f8a2249ba2a3c1472711050e0a185468ab307ec2ac53d78a3e52ca189c0a306254f46054957aa793028ca6553b7a8465a5a9c6c51b2bc9498636195c724cd497e3b7850ea4af590c9b280d6a49f1354062521183b20fea8efc4db2a2d465e10691498c9215342dd945f2c7251dc46640e581e2569c07250e98e8e351a69dc4d91a75428e2e0961ea0fb18ecb624fe7a4aa080a11bc4db214508867f391970442477cb4982368443484404d8fe7232e1afc192924f20fa4f2411092570f063f9c8cb90e9229206b42dd947511aa23cca1250e98a26088492b87831fce465c325925f2b8a43a40df85f111aa23cc9229260a49f088492b809b0f063f9c8cb864b249e45249db851324be571487481bf0be22344967c8952b95497e11092570a265714a4690e8a49f030492b809b0f06465c325879702fe083411e865d18113f9e0188fe717a243a411092570aaa5a4c8ef95cb113223cc908867d0d7e0c9446786d49e63224444e8ae6844308848cb924f1e621f7c967524fa4c2497c9c690e9006a08848cb84e3249e3f9ca6f93af863e281a9c6c221232e2f44967cfe7249f088401891968443088499282368443088411bcfe701ba4e3483e42218442452487482371e62493c2708de2846f43a412382212292011c11b907d2d2a493c923c4d11bc508de12389ed248e5ac418f82212292083411b805f2d26477c90882910d7e4b3c1a29260844308848cb93af20fa29749e4cfe7271b03849c653af8442465c9d793b781ba3f9a9d7c221232e079caaf80df1e61223e142828707be05e2110c5c703ba144432d8605275e3f9c1fd80150f360684110888ea75f4ebc798924b01b641f2925c52924954ebe288920b00623f9a9c6c0651e614e26312950486a719dc35d88ef112622a41a996f6919f1e0c3c588ce95c7010c57153878aa215348795385990a323c2c48c86a6e7241c091536bad8e4c5e98b93698d221aec28d86dca6bf16ec31d82190a854d5684284d521214d2624287a6a68f1c9c9c48686a67f15442a68f8aa6231c0495953078f5a1ecc69552f9a51a155488247e5807e1f926abc6771aad1f963f280b0a5db32b464586a5195d4b9e269863b2b611336b3280710a52133495792c7028e5494b1352e38b8e078c30052d785ca47328f5c5d123d528864dc94f314414ab62a593ae833f08140cf52a18caa4fa293fc1e5110107de0fb932aa4df149cb46526383e25902902c2350c65458e95794ab0c4a59922a1c5210ada53d4b2c4385826616a4b50966e86131eeca1d41678eaa1d7437683a70d2d03962af80f1070a02a407292052632012ca4c85430236059c1df8309052a0b24017872d14d9150e2af80f1263255149d2855d0a86458a072c6e901c938160db8e04a4bb18f43208ffaa48301441c382caa47b3f947c281b31f3548de7f487471fc548b606a848301a524e691689391f7148b691690070376441a916c1bf03863e3a911c76507dd4886296935e908f1c8c3ab4191903e211c0c848fb8d2223ea90ec0710a5a133290bc04925cd38c67188e932a6639128f9c1dd23e5482e0ec95509b7336c41068db881130224042802e9bb7017c967408d852201040464db984160dcc1bb8db11b72084c0d185cd1bb5060e1838182a40f173491652058de21c142ae41e983d247ce2e39262a0e741cc7e451eb81e20fd49e84f25838a3c928f0c67d22bd475e27080c4a3ab0cdc9db51d38afa1bf4af651d1aa0a181a8e6c66b0d2d4676b00837ca33705d41f44001940e586c00093eb11d9460e98896b90cda0b1a63ccc79114945be1ef817a8fd301343f4516387f20682337c02d0cde143a05ac33b014e14bc44080b52935454e0f395bd0b8e00540ce81a108fe5382898c3292b8144ae8b784b2a16b0f6caa547e5a16a1f9243fc20f14a616fc895487b837a0dec197878510fd109e190913082df0dec07683ed02de21044218803103621ec2138458a27703c49e84e699cd2400a898c3ed02dd))) (q (ReplayFast.packedGroup 6 0x550455985c52cd52ace4d08b87018a2acc04d8fe51f363f447b68faf1742192c106830f17e92ace3cb945095371614338834b07b60d84a3288e702f5071e0e38a9b1efa06e47c54a9b83624eea0e3c1c71ccd269e1ed8371072605e437492d30d5f0a541b6458586961274012867107b60d8435789a70b0918c63188b6516ea10445b046318c623e8c3088425081e30aa4d3d465023205ac1638295052e1d0439f84cf273e13a461a46af86960d84a32849d09fe1abc0b582db2d4a0a5414b873f11c74e7c61a46af86960d8424e83db0b0b0e4c3748297052a0db40bc40258ce20d2c009802506c20b1a1a5c99307b60dc4b658fed0722254c07c81150dd20d2c00d802509fa143401186070b0a0d8c47189a706ba127417492fe8b0b264c07c834b09fa5b2c08a850d0c0e0f6c7f6802307221bbc4a98363022a264c47189a7050201744ee86ad0d5e2b545598a9b0b0a131456248e393321ab44b6434b87b60e4437686e92d960454087811901f2254c7f688f528760a5c23c847b08ee066c47183630d2e0c7c05b8be70696344c5e98d7b1afa35fc20787ad01350d2e62a86a7184a2dbc60e8c5118a61d8c20782d50db20d2a62acd151b06313c5ea8cd71b021d8c20786d905a60d2a5f3d45101363154351869f16e630a45f380af03023e6a62acc550d5a315c3d68c5898ab2f6c62a80af05463f029cfd39f0d421abc3558c54a73f4e7c35286a9189d4e7e62686b11af5238e1b196cb022a043c23c819b07b60e44376811901f2254c7f68697093a0d8405b8c13273e2e1c33c88e31f8206a48964b8797121a7c5c3543b87b60e4437686e92d960454087811901f2254c7f688f506e20ecca1d82d705c20d8405b9443293201bca2794531825513e6359451289d514e1b0939f28b5510eb658119022a0f6c7f68953021e0dc447a80f907221ba4376943b05ae0b841b080b70766510ca29945f273f518434f86ad273d518665c8b89082631daa2fc35d2cc609d4b2780d128b5304660886ad194d516e33c8fc11e1e036c82c5453a8a231aa5d0cb99173e1ecc5d05451a8a210442128b650d5a2e7aa28d451081e2dd43568be0a8a334743518c2aa8870d846099443289f507c68bc425081e345aa21cc6b182550fe6c18d810f5e35aa6d3cda70335507e5eb8b9b08222e12170c2e1283d50ee1b1802d004250dc1ae82e8a86f12a434a543187b60dc4254807305b550a62f385e51555507e17382daa73f2dc460a842518ad23d623a88f52cc5386e4c6896f1312267c4cd87150b124e7a70cc3330f162e2a6dfce191b7e37640e28dca9c33386472b81c11c3538660e181cd1c3123d613a827b283e11d447a930d13c123d6280850709f223d21a6c06f069a0342a0fc3db08ea0e4c37583f8898b13142bf54078f16072c2aa8bc0a1a72e0c5c585e1170129e61ed839302e61cbc1b6484da7223fb216dc11914f10b5e16d82d687df118c869434b88d20c3c1a583ef10da21329fdc4d314fa54c44dc532d806a153caea5235ac4e133a61cc74718711f66177867b01061f6425b4fe78a164d2431b404d8a2602f49658011009a3f9a907c783287145960628fe8a2a30ae424b44918b2e124216bc2d7005d434e96294c5091d3d563b787a49bb71afcb5647e58cfa1f926a4c37b055534be01f90d32c352d3627180c495c73c7435f8ae3113223ccb498f0f064a1e42571cb4d2d263b5c78788011e592a1e0d98ae28b034abc069806d0b0128765439121143a40e20a0d375090e08f4121948302820682673c6eb0dfa4cac2b142b18bf6112c3cb42ab856200141554447809a4c942238b4d0f0a1e2c6978ce71a9248d4965831f07da0a44b1a884110560d7c93d92a3026219e42658f549a935a4c8ff4ce79a9234bc5a684470f161e145e8804d264a4b2c18f946f2d2648d484d91ff254a0a44106851d19cd35265a684470f161e14992969300ca35247aa91ff254a130c9514d49969a111c3c58785009a4c9496583572a3a49ea697cb4d088e1e2c3c293250a2657148b24cf19baa53ec97541698a3205a2673c6c31bb52d363f49325169a49643f48cd9088d2d365a6804d0fd2111c965831f264a5a4c6738cd9241e477402284df2b59339e9268cd98f06026a606c34526d52d3633b96931c19238e8cc867922e51b5625484e88ba716ec0508a2e8aa733b42018d2a8a2f1c0437d85d2899700dc8a8431b8d7e0a4436a94370635111ea03804d0a2602e4ae292cb0fd25a4c5e880a50d06132ca2b844707ee345c28b8cf1023e04544a98d61169a36042d0919322420fb48c2451787ee345c18f969306c21b5c69788f1080622548cc91732326137c9fd4447a8ae1a0c0d28c0d0a2e345c1ab8c0d19b2031c47184468a2f2bb4a6989e107fa11f43bb8cd90a1e4ffc06385170a4e413c8239031292a4112265c04d2d26501c28980b9034a4b2cae2932517a202942658553283d30ee2a696750be1154e03b804d2d261a0ca03851301724b2c992835706be14e409880972db60254996811500d21a6c2a98c3b1a92339c61a93ea8aa71a0c8fd97011ac233646288d810aa6153416886b1273d507ea03804d25965a4ca0f54278c9619343229286a83f1a0c1b0941f2e0235b2a0fc6832851132e341831f06ae0d842659423284e13a4a8e941f285309acb808d2ea84f) (q (ReplayFast.packedGroup 6 0x5c17080652aa90b867f4907f01ba46620aac1551fd1058e1b1835d06c2005c47a899306e21ba4384872b0e4a1cbc3648a1d023204541c680b702c60c0c5ed85dc82c71c24392872f0d92287408c8361022a02dc4c9838d06c60d7400b88f502c63fa492c89c102ca24cc8a581b711760cb450741638dd21cac39786c9143a04641b08115016e264c08788f507b60dc40b18bdb052e0b841a5c933034209d41a5807285c31ba4395872f0d9228741c6801702ca23d408a899302320d841b180b702c62f6c14b86eb0dde268414082750f4e0b8427a85272ce2508c7d1863112620a8c30842e18232045405b853b09ee13e417086331f464acc30884c9064208a20b1c9dd02c528761b1836107b65b2ca3288e702f11b26397836306c20f6c36496cb257a42d4a32828111ce05ca364c72f13261c94395870906c60d741b0801711ea04541c69397264a10a414081a90bbb177450789dd18d513ee27d86c893bb507c25789dc941f2e045c48b7916c2167c9d949dd97022e5c2088bc09263322c68b8c6a91772d9c5d682a316fd17760b18c6b16fd0c0e18185dc917342d41408176835306a47948fa4835306a48a581c1224906a60da81a923311d965d38bb30bc22eaa360c30f1fb5103e892918b1f7246641f6840e8ccf37f406e8de08aaf01940bd453387da08345aa42299fb608a4062440f864e2dea00bc907002d0d2e280936e82c72ecc5ca841116fd01ce23c8bf4802f264c00b872f2802058c2998ba10d82155c4e0834b29e20f6c1c988f506ba0d841b1837100e629e43cb840f0e8e199c04d8bdb0eca0a5c3538741187d103e4998797081e026c946900322ba06e470c440f926622e45f68c5b0d4e2f7465b840f1a3922e65f69237241a4514926832b036e2e2a039c3bb07664cf4a4c807309d11d963b2859b193210946b147659ae6104c6864667977a166c5e586a716d9155e39793808a670d2c00b872f280253c447a835d06c21b041b185570a65197e33386a50d622dc22abc017069619942ab88e70cbe1274b2f465f8696264c0b180170e7e0f6c397839328020b0415b83610d820d8c47a865f2862460a32fc4fd0a1a0174300874713ba4e2c04d86b127ea2a7a2abc73f05ce0a5c34e849d00d6597a299c5330d4a1ac460f8c1516e2161461345338aae197c299866796ce1a9c5d7465f99f61a9c6114557981e1a9c6464533881e026c057923682c70d2c00b872f280253c41ed839311ea0d741b086c106c6264c1409663076611ec507853302c605ec03593790aae197c6648d010b0a324a32fc6a50d6231622abcb77176914ce0438b8682c7008400d82812cc60ecc4e0817b00ca01ac9bc816328ba15fa0b1c67f126653c407b83610cbe1bec33387950a6614dc28781630baa170445d85570eca326466585851a091d9635286a71865155e2ab8765117228745f286a7180922e63a3859f0136103c9c2476599f21a9468445578e1e1ccc29e85890aae287445c876517ee1a945fc476586d61d943eb48bb8e662ef454d8ac50e1e0dac3b2853d0b1222ea0b1c7330cba2f6c3058bbd0e1e2a6c1b58765158a14f42c488e1126222fc53481630f5a2d7a562cb6b17512a6e5ca86a5173915262a487790e0d283e14083db069605ec29c88e6802f23d41a5835d06c21b041b18017132651945078119022a0b1ca78829514f22a6c56282812cc614e4473965e958b0d8456287b316de2e6c6818c750b3602bc8014b6f8f662e445b786a70cda2f4a5c8c3611382026c0688933081e317c5f78181018e4102562cca51a162f242c28cce9537336c68c8cb30b0a2f6253cc73d08f60a5a2c2c30f0b0929963d987b91b09283e1ed8a0f02f128ce5cd8b851722507c1878a9a941f0f6c1c986e906c20d2c1b68295052e12740bb46c186ba1b02172c4770e7e0b9414b46c186c6005c1a588f513260f6c56294f106c21b043978393021e283c5328a6718ee2e7c6149391015e28cc67e86a91762346a519cb9f1a0e021c5c38ba11a1e178c7eb83291fc9283e1ed88f50696005c56283610d821cbc1c9810f06c653c44c98a33141e305c5c48c9b18c228449c88a79170e2e8465385e317b62f9c0378bf104ea2fd66d3823a97e32e244998bf10302031c81d4be78e5e0e4c5c48bdb1c82395498d946097b711e424e893313412ec6170950a94f301a4043806b191e4de43548cb494670f6c47a834b002e2b141b086c10e5e0e4c08794f1132629e41878a33146a2e4c9c8840f015e2ec4043806b1fc6331c26c8fe0976333345c98b87174233442f18fe494f30f6c47a834b002e2b141b086c10e5e0e4c08794f106c62f6c53c808717612f6e2c2899b13324e425d8d4f111ce01a403593790b0a2b565d88b730d522f6a53cc8f50696005c56283610d821cbc1b194f114f216145d88b730d524e045ed4a7991ea0d2c00b8ac506c21b0439794f114f22b542744ba1a61210a25c3c28102f52b56a8e8a9b08224c245f04a9b9fa23c7406d906894f30d2c56294f10b091b0668a8cd7195e0c3ca788bd50b0b103c0578fd0802f0d8c1b08016804b0f6c0bb40178b0a0d2c012801700a229e2012ca9b0a720d2c54d8585004a23d44e09663076e11ec23b86c1158b045495e4ab3841258240ff46c18ce25194068938f0d820b1c268899306e253c40cd866d1566) (ReplayFast.packedGroup 6 0x13dc27e808580960214aa342dfa7060b7c7d281c322490eee1ed811b02ed0e761c3817685bf0b7c9c1438d8096519404a432787764dba16fc1ad036e3ee2037c06f05bd0be62a6855521650b7e1d983bb05bd0b967c496e91ff50b7e05382df01a90b8e5eb8bbb0bc22f22170c46b07e10b6e20989a8856b246c472865280472654011802e852b260c4c2802e84374e741e982d105f1085660d86ad1965071e1e98d4c82ab197c56a40878d3a238a03ac0750bc617946b040759ab2179c6b640738496098460085e71811017662085e71895005e2cd87b92519004e00b85350025006e13a8072802f1314207807502aa006c00984d1002e23d44e0805d02d6021a02ec35d06c20f6c02e8fed01f2103c03a801b0026134447a96a501ae28cc0628d5681a325dc168896e810f0194062808722c9017620781550036005c47a899300ba270448382db01a20b941b0835d042a2e0c0e38b8e842b0d741b0829d0436166c5ab8b81171a11ac187821484372e245c981c7861e44fa068c2db00ba241c207801b002e264c0e380d1179a086c04d86410c8e08841a192588437264c47a801b081e017448382db05ca27040e380d116ba11ac5e68257053a005c1ed83ed06c20d741b18b8917262dcc20880c705a22f841a4884f10a220dc41282f705ea01dc1ce817b0436127430586132c0e2f8a0e3c05d132623d400d840f120e0b6c17289c1053a005c5df8b57177211ac0e383ed042b0d741b18b8d16d20b440638fcb0c060d220e3c09b0c821ee41108bc106861e5a068c40f098a01d400b80d1038e01940b582e0838f27041ed840f00ea005c0bd849d099103464c988f50036103c02e890705b60b944e0859b16b211ac2c48bc30e820ad4399836b07b613141c680d1053a043c08c801706e20fb40e3817b093a0bfc14b8b6d059e0a541e98fcb005e20cc171884b10be2e3c10a8348838f006c20782db13822d6426280750026134400b816b2cc611dc5c780c7038d0b965cb8b9f0b362e6216dc53900250ad64c3859b131d03464c484c7131a16243ab899a810f03447dc405d856a0a74262810f0232103c03a801b0026005c4c983db00ba0b6c15b95c3057a0b94017808702f64ca424e835d0c6213247ff832724510b964b789890aae1c3c172944505a6265a16dc05d056a0a742628119081e01d40aa801b0026005c47a899307b60dc41b0853305b6141423c8477093a597c03b80650c6213e45c68b630e1e0f4cb3382fc89f313e40b182290e1a2eea27ccb6509f22d4a318cb611702058c5bc450587c20a5c2828e071ca6559c71f42db811e0acc36a82da8a67021ca32817b093a14ca2abc97712de058c4c442b5920e0174262810f081e006c009801711ea0f6c4cd82b50502127413a8bcd16ba155cae1884d171218c453c829717c6563c309928e8c632d745cf834d05c613e45c9455786e2005c47a80130036103c26282b5093a14cc08c807506c214145c445339cfa0bfa282c3e1052e375c72983271c7d0ad65cf899b00ba043c1ed817b00ca021c03982db16ba0ad45c484f906ba2e4a27cc0c7061e41b2262c3db098a05e227ac7b9013513160aa83db07261bbc07a872f0e4a1ba4009840f27625b2c00d801713260dc403b808f0116021c0bb849d134e4b4c1aa82b5059e4cf42628e1b005e261c4cc898b0b120172207c15504f6045410181ff2d960dd628a890482ab23d41ed8155021e045449982750aae01ca0aac3db02aa05da0e3c065018a3dda0aac3db07261cbc37496cb11ea0dc424e827504f60bfc1b084f48037005c47a83db06e206941b08155038e006cb6583931382141449c86e90e5e127417f84f4803705540d288f5021e24cc9cb81a104ea13e400d41c786c20694207415586c20694207801703520a040e3816b04ea12740d288f513260f6c299872f17420dd414b834d02aa18467d28fe90372401a299c363002e06a414081c7023212741b081a5002613444c99165018a3e946f081b9052e401c1f080f9085105562ee8154838f069485a81c68a0b0f6c45c44f59266066c9c796ca881f53c405b81192d950f8614a82c686eb06943748391072653c4499837507c2381472b43e1839a06d4704437587760edc6ec91470372372a1a5c4f70a0e18020e3c1c70696399c0e48ec28697071c91e432d821e05da03ad4f126565b2a00dc3db02ee069447a83db06e2043c9958bdb1b7e0d2c14b401380ea257400b88f5065a25ec4c1801300360d841ae836312e225d404a896d061e01fc793432d80ea13f4282832d050214ea196c0750152029400b81a884530b44a22416385a23f2c1e9870f2ccd01d619683db02c60e4c08788f50722500400b899300ea0d841ae94f106c605ec032807312660f840d4840f0c22034406e837481a33ddc7d285331fb501d619683db02c60e4c087811911ea0d841ae8391280253c41b1801713260a0424e827502d624cc48380d1174213d403a8229202a3fd48038eb51f4a3ffc26d81b90c8e2eaa114d4f10bba184419382288c232e045bf8b890e1e283a2eec1b5039a458227aca79052e1d04ac78e471d1e3784193861081a30e440969465052a034414b8ba51bfa036c6f0432d82c650041ed839129e20e4c00b832d093a09d40b584c99fd2396c79980db052e0d3483f432d87b6058ca00839129e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6e35193ea842b006c03283af074614a41b892d5061a0eb437f87a705b632cc6368c1b042a4faa16dc01b00ca0ebc1d1852906e24b5418686f10eae505c14c86bb0f3e1eb43d9839d05b610a44718539182110a61b9837102ca377c74680370fce502c90386590caa0b7a1cec3a30de21d5c37f8c131962329474686550f25006e14c87030dfe1bc41d683a30852505c3d387572d76006c0c1868108de5c046568cb3195e1b643da8c5f06ba31f200dc35f0852505cb5d83a30de21d5c14c87030dfe110422e86812e02006c3bd87950dae0cec47692fb113a110c9cf839d2d8e0d1471e44439bf638c46ef401b88ba10a437887030d025c0414c94172d7611bc220835f06c20e8c3ab83ad0dfe1e9c1d7801b0a72021c221401bab6a0eec00d446f9d2e000473a445d86be398c21444439bf60d14722444186be0d841ab8429282e0eb437f87a71cc61c0c37886812e020e8c3788757183a330c66b8cdb19aa1ed43538e9688530c0c2148dfb1bbe00c406e8e1c88530a6435d94bb0de21c0c33f83a30eae505c1818d8b0cee0314268939f06be4bb2181c7030de20c0c14e8687075e0e8c181829d061a01143788757282e0a64214939f140d10a602283af075a0e8c1d88ba50d7619f497e84e11cf50c0e181840fad260592181c2990d7652ecb498d9885331bfc37883ad07461e9c3ab8e9b0606103c2148e631d26505c38186f10d0238dc9cf8679053239fa214d41706065aec7398e9306be5ac49278de4881f0c0c1d186f10eae3a4ca0b87030a72103c1af83070d0238dc33c92ec881f14e418183a30de21d5c74994170e06238c7318680860736ac749830329750f8601f8a0687772994a1f439d800237d21c6c5132da10dde1b88377242d0cb6442839886071afc35d8e4a85b70ebc1d683a3076219dc5d24299adda1d1c3bd943e838f313c6248c530f661e820bdc6a515d1051635f94cc82331d1c6d1410f965602de29c8b44811f18ac24381470f521bf42c1408588de04cc42f401b9a4e1eec6b54013811e004c25183db00260e7400d872f0d0a004c00d83db06ba0d8c37a86650cd212641b8829729320ba203ac77914d901ce2e6913a80df0c947ed405d87a6167c3588750804b204c0e38fa11f16069c7da401b80365a74009844100362c1c357811b0e62021402e8025052d0176009801b02360f6c24d8176804b1bdc2b0401b8026110c2208073004a0e1c08c80b71aae004c222844300ba01d414080250232110405b810f00e610bc1ed817b00ca006c499806f1f663e542a68bbb18060604681406f828a01bc2a68f9e828b2eec1258c0280df06b45dd8b5b0a9a08347b8405d80ba009408c8013021e01cc0428441088610bc1ed8371053202dc6ec84a31f6a01bc7d0890702f63fec0a2801b1ee608345fe8c030b3e302a037c9332276006ca4b85010a0e01ba14cc0250232004c1c38073010a110422180b70cfa3f1a0e3c1c726c23dfa0e3c1bf035a3df2012c01309460092039c07305020f6c0bb8073050202ac02e801306e2103c032849906060eec14c40738026110c220844500e60cb4483805d085e071c6458cb1192e31d46578ca5170a1ee438a859f04c20b6c32988e51255071e009844308821114039832d120e0174217840107b60dc41c68c8916fe31c46428c91191e1d8c38c87b90b361e344948923122a21ac3a581c705c21a7c6078be9191a11e4960438d8026110c220844500e6241c217838d095e0f8215ac2b52c510f861968c95193a31cc64d85a30f721c4cb148915170224a416d438d8d5612bc64d407380ba004c221844500e601d40578765095e1b345e0407380ba021400983db00e6046419884a302e6019402583e080e70cc404280130882128c0398065071a0f868bc80dd20bd0e36183838c81170c947eb40738026128c1ed8173070e110422180b7010a3c4c8bc80e11f8d017600983db00e6017400984410886111404585390659022e268808b07c20fc626880c487c3004c2208443016e02141ed84a302ee0e1c7e3845d1fad017602e808f80260f6c039c4a302f501761ed801308861104042853900ba022c2518177070e019405b84d109ce01cc0628fc71ee63fc46b4900880e70594198900680bb13440098441088610bc22283db07c205dc0bd8119021e0e1c04780b700ba019400d8075054603143d18fab0f06192c0398bce85c7384c6e180dd1be501d603a82e287c3128c009432da1a60f841968ca887c3179c2f28c9480bb0f8402e85e50bc22da21f0cc451896178c5ba405d80ba2db2196c5e319390c061928faa810b0c0414083db065a0c040098443088a021432a8511256615148e840858026110421483e1060202141408065053214e41ddc73b0e7e0d8c47142998cce387a042c30105020eec0098443088a021423d86550a22520c303408580260c0414083db053202121f0c047017d0a661c58176810b004c222844306020a041dd83f1085213ec220842f07b60dc41f08085072a046424c84ad06e20a5ca4c8299005d0fc627e8476810b1bec256870100964edc1f8808508ef143430344298602103e140955487c317142a443018026110c22284292d3a004c221844508522c1c220804b081e0c041f0440f8026110c222842902360dc4207849b2c224b4a207c013088611141dd842887e3) (ReplayFast.packedGroup 6 0x4c046ba4837820203f44a5483392de25e41528994810b1cdc16a8084904b04ccb504813837e07147c247e786765ac23d4c46305a20f2cab047a18142572237cc05902ae020a318c0450c611b6637c86d88a031404b3c479b818a3bd426f8ef08f1b1a446b2476589a654623acc5b51c9e47e23abd31714c10b9e34d937105ce4b1a3a5c6bb0f3e147c3a0c69118f2499a389c77b27f106be0d781bb006213f2382cd771af21eec69646ffa1fa06dc85946f98df232043d68c7e8df31ed43d88cb88db332f464187bb19751b2637c86c90db2410c975889911e64114368c6bf064a1b4237cc6d90cfa410a37bc2c30e5e19fa36cc6d92d263d9a378c4f7003202ea36cd0510952493c82446c98952412426a90508d5f225c977889911e6072c3c585ef09e21b3a334c5b70f06554a333c72b0725197e07685bb0aaa5434448889725a2201497794ea8ca71daca1546318cf6578a315c6292d05172608a96ca899316dc28f95f8873b16dc26440b582a616ca026c4f90b92477422390cb073a45cc315804d1e1e27b48ec84d319b25362026c5c9088e0e74318912d23ba432c8b981bf290a16dc06f822120b202d40264631a3ba432c8b981bf02fe16ec101955f290a3c3a1cec5c923ba18ac22390cb0a260e7478780652416416489695b1178e134410c8bdf044118ae323809a873b17248ee8447219637442708891112e22544028613225a085c82c91c90d7e0e748f1461381da4cb21cec09f0a4622ac4fc90750b6a0884896921103b2088c1ce45c98a2a172482c809f0c2645cca6f932f0fbe0c7c8658f0f23921afc02b861b225a478c291834509f258c444c8891108a1fb4432831903120332309c5c920b2091c30d912d088e432c3098f0f13da47248ec86bf0a3a13e49d58221248e49ba30dc1e70b8e1454ade80150f3651fc0d0860708fe339c1fc46138b92037c82c45c9a64a432c0328ae314ba44b42e482210c0645cc40a855109f1180e294941d29be17de008835701a9172699290cb14ba44b4937943322e613446f184f88b8b1e0cadc920e89f313e47f180312326038406e93e31e5913e6223969321ca476c02185c509f2088493784d124a2494c5038325241913e62e2844721ca13e40f381f3228a464c92986bb222513e6b4991db0cfa334c18f920d0d7e43bc906851301720044b4991db25f64f9c27c92528b8b5a4c8ed867d088e439492685c519a60c7c0a2920c8b8b111c872969323b619f49268943112e4bbc2aa855f034a026cadb91930d061e5c2d1c8cf1ac113e61a08345258e41e2180c4f906023eb22abc5270b92143a2a4c4df2a311436916823e8a0b1afc194945489fb13f42868f9489fb14147738065206213f488c84472d6242a4893911b063e0cec0208291298e4474420837b13c9141628291248a671d1ca9788988a1b449406284df2241141627e91190cfa01141778d87113220bc30d911a89fb5a4c7ca80c50a0a13f488f4505ad263e545058ee723ae448227ec4d3224113ee2a88157006e5464895889711360a844028099020a002404144f9866225fa264c09f26091316387853d11c1126e24194e88933120c9f744778e2e10641be446f8e461a22236c5cb0c591176024809288871654220c13502c110a639289c887631c941ee8394875b1c342d48750874710fca39439d802a06721b9c4f10c7615342f443038bee157214cc0a30d86146c45941e98652071e148867d0d7e4bac79f92e5113210346ed4183868a52420b9d4fb194504663488a128037006c0e3811902e60c946e2417380360cc408cc6ff0de20c0c3c98303038e006c18f839d030611041ad8363053207a4288801b063e04641b9837108aa17ec2fa81fb0dfe1c0c36281c702e637146cd80e11c2905ce1d883a302e6071c1d686ff0f4e006c37886f9065637946f58d8b1b7a36dc3ac815127fe36c411d8db9068a2c22181c1c700360c7c1b98371085211041b1845708860cac18144439b8a0ccc71d44418e061bc41b8867f058910a60e3839d0035071e1d186f10eae505c00d831f0e060ebc38283b12d625a4c223830d25961a040089701038e059471b8e391b32238c97b86b50a62226471488f32e0a5bdc63785631c2e38b20e3c01b064a391400d831f2d265c0437887030d020ebc1d196b1061a1d5c1d686ff0f4e505c1b888e30a72071c17782a11b5a33cc67587b319dd071e00d832f064a0c7cb4997010de21c0c34083af07465ac41868757075a1bfc3d3941706e60dc46278c25184231346298c490792071c911846d0db21ecc4368c1d110a0d742478c2c873b37041958e268233128c08c43038652372214cc6ff1d0908563458a1282331bfc378837306e2115c22a81f50f25006e00d821506ae0d7c963801127e60e8c1d783b1075a006c0328215060604645d28ddf00660d5ca8e8e6d05325c0426b93e08607006c03283028233006c10a83572a3a019408c8dcd169a368208cc21506ae006c963805507461bc43ab835f06c2505c14c86bb00ca1c0c28d8691073a1a04471939f0a724f5445289010db61a442148679098635ec08c8dac885338e471587471a610e7610a835700364b1c008835f27e5085600d806506061c0c378867f07461bc43ab801b0a52505c03283af06e24b54186839d042a3a5c46e8e38873b32bc60b8c69196a)) (q (ReplayFast.packedGroup 6 0x2c642ce85a7193509b63968e0a84d328e43dd8a3484c7098c87388131fc9098e8ca8fae84b317342979204848342440328f4882bf30dc455415d8e1e1b1a09fc71705420df4b00824082731f544624121aa521872089c58b026a15c203cc45306a9005e6a88d23079e09646748113123220e400b83db0242324c09c84012b86352c03c8d53083e10245da8d01022a5004a0485c90dd630f414e86ad04825624664407987b61004ae18d4b079e2bfc41d8079176a30f414e84070d5a21b209cc12119260964674801707b635446918d430f7e04e457f883b089e2ed461e89932b86098c69b8d4b0b36178c35682b4827304846498d5104b233a4089891311b2348c6a187bf1aa61c2c04d8435089a34045da85e51351048600b8d5104b233a4089891d111a348c6a187bf079e048404d8417176a10dc6808461091d048620e841b1aa62bfc5da4017802e30f46a18d23165a09a46a885a704b233a4089891d111a246c3e987bf079e12541cf937c802f350c6918b2d04d2354412c8ce902262474446891b0fa61efc1ec80170572324c1cc83cf0802107420d82dd1aa62ed45ff872b0266057c1c9401784b233a41ec8d431a462cb41348d510b4e044c48e888d0f7e0e64200838f072201e43988d531a6e178400b96192365044e6918d430f7e0f3c5528aa31a9a34dc09c8b2d0b4e09a43a7870b0e1a354c6a5813f187a280c1ec82bd01ee044c090807905ae1004186807702ba4db41cc413f879e1d3c3868d4b0e16354c3a986e50dc61cc41b887330d4e353c39f93030cca3324acc8463188e0afc24a81351926220c69e886b0a824b1442c87068273348c1e78d430f7e353469b8aa515460f6c5838993023604fc61e892705b2352c64982b7058204e415d89271a9610041e7874f0ea61b8c38586a71aa6353c21c93031a020fbc664413f9a460f3c3df8d4d1a6e046c5018d4b0e1a1d3c2c7813f1a7909666a88d231a861efc1e7833504b2353469b42599aa2350c69187bf066a25342c78d3d04da2cb412c8711079e0bd461e813f01ee045c1bf8bb510aa098c196413f87c604fc159817685eb35445d1871106f20f3c17a86a71a96353c396866526063324184888710ae0df414e8684866b348c19a8d42882f098c1cc4335923a22346a882590f7e09ac1cc426d84b21efc4b48269123a22341cc42598f7e0f3c2008415082e10642018c93176a354c680887504da33245ff8259066a24741d1c88d10690cd64b48d4d129a2cb469b858f022e17f4394856085b335344938d371a960afc58342bb8b1e05e469e809500d62bea159cd23048e2a94551835f19264c746a883cf05b2350c3df83a319d20cd45da828b050e106c1cc8887122a353469b8b0702360af415982bb1a961c343a7874d0b1e1a7c0448d3d1a9e4c541168af687471efc1e78711082a0e644438857122a4ad41bf8d4d0e9e352c07b8d370b1e1cb499c8d3c866b0d7c649833515fe04546a98a030d9a352a19ad31d1aa2348c16c8d430f7e0f3c1af8c93048e2cb414485a705ba0e6404d888708a224542c68d5285bb10741d18d5285b34c746a8835f1926348c12384971a960b6413e8273165a2ffc16e8401082a101420e8ce91a02354c1ec872b0726075c9e642dd826611941e7848d110e215c40792b519d20f640af82dd1c06354c228866685bb168469b87310bf218d20afc0f7023e057c2d08d3685b30b7424b8d23263a35441e7835f1926006c1238bb5083602bc2a3841b053a352c1e78aa51546221c4418889110a215c48a886b1092208495a833519d21b341ec82b30576354c24896510de61d7c3b68d01061e0b846648bff05b2126a248cd4b0e1a34dc33b87510a9a15440ea42dd892e352c1af8c9310ba33a416e872b0d9a354a16ec85d19d20f6498e8d5106be324c691824707220e5420080f703da2ed405782dd1a0210e46a987bb0732221c442880f104212440ea85e71a6d0b761af8c9310ba33a41ec8391072a07b45da80af01ee100498e8d51092e352c3868d23079e091c230848d110e221448a880f104212440e78d3703022ffc13b8b2d0b421b1c0ae869f00ee353c16e830c90bb125c6a58d23263a35441e7835f1926091c20a92b510aa22142a3c48d08c60d6c664408987c604e40448178892f4c746a88d2306be125a248cd23079e091c5838b2d050612442a38d3c892f324c24b885d110e215c341829d057a0534674485d848e0e643dd8d530e4e196c1e78399091a1eec2308d5326b6340224bc41d092e354a42cc76d1a010e8e202841b1a022ed40c9c19308fe0e8a24bc401082a33a415e84968e371c6c1be483b889e454241ac463092918d62cb85618ac2150469e430988c6123a17acce9054a3544356870d0ce20f4c17582f5080218d217ac2f51a4633a41528d510d5a1c3433883d305d60c2431ac37d10b220e41208cc906ae0b140b243098612354c15286ad07a6105c2018415176a340464988751992090441d891d124e1efc6a183558bf61e5a17acce9054a354435683d306aa332416882f5106a21540a6840106c2324c31a885d1a02420c6a9435599d219c417588b306aa0b12459c2a51aa21ab40b2486d8482340443a8cc88713170430241d187120744411887290a31ce41d088c30ae91bfe92f87a683a707440d781d285cb0b940d786fe909b) (q (ReplayFast.packedGroup 6 0xa8c52545e58bca2c043db8ada8bcb1ef43d88ae08bc712049d445718ae22be43df8ada8b13162455e45c987aa0eb2181c7290605169e57e87b115f11646243934e8b1f009c2b887bb0f62590c57e458d804e2a2454287ad0f722a34b218a7a8ae31eec3de8ad68ac3258c3dd89508ab712b42548a810d32275a2acc4ad09522b9434c89e68a8f27bc3d889f08937188c2bd44978e7a1d9c5364477950a1a7c53f4379878611da0bdc37902f62a5a1bcc6a106f111b635386a9153910b654e8aa10f5a2a92134c26914450db61b689ee87df1c8434243798d3e2a7216cc2d915e90db64eb87bb13d50b6657987bb15010a7e5388a9d0f762a82115d663076a05da103c507005609bc10340f3948e1edc528402781e6009c254822a81e703cc01384a9053d009e079802709520de416c836d018a135494b436d85b203cc8014355902e20fc21642d989a6031416c849108d90b6601380f306aa134c16c8fa91f7a01947bd820d07de195480885bf0a850d561aa836d09220fbc236c0f3202a009c7de84ad095612a480b86950d222bcc133846c87df03cc80a84ad0952405c34a869115a50db607984d3095612a432a90110af615b429c8a9086ab03cc0138fbd095612a4805864906da3dec46b835486db017c07983ef095a00b400c84971f9e0db418386f6892f03cc80a8df9202d0d56808857b0cba0d5216cd00b1f7a3ea416c9149232e082ca5b8f7a886f141c27f84c70c6d0fbe21b831f06be03cc1f780c5202a000480b43ef8032008425484d107dd10de079802709520de67fc837923510fbe04a92d886f30374070908b00ca3d0a19ec72b059103ceb4980f2838f1cc41cb40f3867a13dc00c84a9088e02ec18f833b0136071c079849a838f026c25483ef06f23d0c79584d5038d0de602292ab05de071c1bc43ef89520fba19ec4f72abe5ac424b809b03fa0cf40fb86832e02157c21b8aae8a8317e408b855e892f5ac418f955f088e5a4c1af80210032100404a809109a2172424d849721ae071c871449b82ca071c91f44978d0612a424b83ef87de47b224bc37b0cf6292a24ac495080a102450a449593fe1044544448f891e27fc2058a3e891f101420189f68837106c4fd842114d5106e205840d14290fbe000920887a31cc42b143799e2e0dec87141dd920e04a2013c1dd004e0f4425584a90cb619642bd83791e8653747a695591eb50de6254865b0cb2106c255857b004e0064015837904e609dc09283ef086e2a9c4ab807b13be4c7455a8597251a400c0e4910486f3008427f84a901a60de47fc80db21150de601084ff01a6123c1bc900a891f008427f80d3095612a42bd848f25d24252247c54d154e15b480880db2141106e32d802707a22f4425492d9086e106a20bd70125f90a7e7fc8eb9202a041635a9016804f0a7c01381052005101e0d8849486f3036c84d4027820a009c14fc4a907a208ae96c80c483bb12a41e884f709fe5202082c01917a250742af402787a2141c00c84ab09fe00ac2548ff91d724b640828407004e4c642ae900b2a8a3744b308891113a39a432c862d2c0618ba013c40707a23ae401c84a925b23fe46f68deb0a96142428384f7004e13fc32d91f90ab615643ca87670966224444e83791cd104161e88eb9007212a47fc805925b2152c01680190956069411581dd03de3ea47c98563014203b40ab81050e5a1cc43ff88050f8e225c3ed84b70df20bac14f82c91f9d08ae0d283d11d7200e42548ff900b24b642a584ab0abe1574805811703ae1c8c6e893fb1f52224480885bb113a08acb1c8f7b2cb216442c7896287a312ac254803107a2196c32c857b0936123c24b855f0aba3fe48088417023e1ca42b681ed04fe2914564809b083229da24dc3d10cb600c427b80190042400c94680b917a2484413e827f220a457404984d1150d123e25584a907a219642bd865b0062006424783fb082e3fe480884372ab1123e25584a907a219642bd803100320084247827d154e02444ab931d0b2e2ad2226caab089e2ad21e8c03107a2125c2269002892f2f443ef855e87a313dc27f853b09220f4426880310a0e00645558ab5089e400cb0f80b917a248440f8928d034a44148ae809b092b010c32f449180320084b6c444f895612a42d3858f12ae5984553444d87a200c4227901509523fe425690170d2a1132227c031124a113a236c58f12c25984561444fa02a12b425584a9266a19dc5678ae90b4e163c4af966115810f46018854b089e400c2a6848f07a211b2227c54b0a0e587c227448f8aa2153423687df03de3e4a236d00b089f2f4421b444d8d222ac221bd2f90aa21534885443587e214ea20dc539151d105e00c84ab005605acb6043ef880e0fbc4c4854d25f10fbe203898907a20fbc88544078a0e12ac2af85630e5247e21f7c54b07a2154494643d18a0e13dcb2e439f89a603121c9c98114aa104c54443918dde22d21bcd6d308da089c9ed43558ada2af20b4c64302d10cd62ff811f0c090cb606f8eb4861315a4b3242f580be2b9a15bc5b70c7a5a1a131c4cf09d1070615b8263038207140de8f8a85e754ac4a142dd9dc2135c87b42d9a0163ea40d68fbc85af031475342c1a7da27ca15fc51b27790aee3b3871f0f290ae61e887170542467417942b7a32a098c7bf81cb1f690ad63b687988567) (ReplayFast.packedGroup 6 0x1bac3af87730c161a243ad81d10236119412e89df1562255c5538a5907960b4c09a859504a1097625789e715ca257c5608a6307960b4c09a858b04a312f41b5885083a3276c5478a9712aa2a4452b8a9907960b4c38a81350e7214f41b584610cc1008e07d81150046074403e96430a721c44126caa515e212bc55d41d1804e1ef40e8402381f6045401387bd0046074698e8085810a1c4456740858ce2278c0168019120e197c1648a4705b62b4a03ec4ab0e46024c37b855c804703ec08a802d003212ac010802b0a7201f437b89850e22008c2578721131101f607d81150a72021403e4093895617e4390407d8042006404981d1012a4c2c03e41d1804213fc06c89e907ca211c08d870f024728c42578a26823726fc25789b48127008427f80d9144a1c3c4d9407d804213fc06c8093147625244d5875304a201f451485951e01024e254870f139625044d2875304ca01f44db8d971b2a3bfc09a84d50f51021607d8115091209f40498085263a0d92049c539048e12b42558a3b144a25244d5875300fa0f342328a2908861f4c445848d0832102450d8a1f0e4a4d62042c0fb022a14e400c802104fa024c12384ff01b212a42318085139626cc4a0875300fa4c741e689b70886269439c81350b2a202c168885f26ce13546cf40858a720064010827d0126009c25480c7010a259c552813300fa364c6c88ec706be13543d48546810b031c23185390032008413e8093048e12a43a9811b02460dac204808512b22a441e6813300fa1234763888709a6203c0b04085848e14e4254808516762552042c1370e72118c1e6848d110e220c40787d1010a0b440e8807d0885074625684a915321a644ed412394ae253c52d859500fa3b2208dc43b2ad1045601387bb004213fc4cd85a70b1e270c08a8a670ee64d2406c848904d2169c24087732ad20ffc0ed870e822b163c01384890f76102408d856102460f2c1e1836d149a0454501940915d21b345084123804e0dac4e181d1004e169c2b893650c462b1c09b8489095212b495d82d9024611941ad836d05a61f444438255091907462b8827d1386122401084ff04d20364387411b86d6122401387bb0ae2169c091858f138611941e6813302361f440bbc2cf004e12b4254869d05b20b54169826906b60db2091c027095a12a439b873905b22b1c34e862307661eaa08dc0270f76163c4e18251079a102423288870919040639f823c81f7009c3dd80190056069420f80fb01ee05dc2b885a70cca040409189632a8a04941c5825d14ce118408d96431385046e255818103a217542ae4101834a009c0bb85710b4e199407b841f0f7604044e1824d05ba119408d8a4d07861b4c0ad42dd849a03dc20f81a5003200ac0958ab50716179c5338461030207420bbc1a5003200ac0bb846f120e04aa0bbc1a5003200ac9b94101890e09dca0740fb834a009c3dd84890a0e13dc25480fb05ba15c40808607156a179c879910709aa20ea080c0270f76157c0bb8101149905de0d280270ae2169c3328489083e1eec25684ab09520da41e1815b10a60f442b08afb158e158c39c86eb0e5a4d24574826908c621741b6869907c60b640bb82d510bd0f4620f83c302b6215444280270b4e1224255825d0ac61bac9a4826908c6123216ec3d101f6241c0d288490abe12a4248885b0daa3e3caaf82dc8dab13542718f872abe3b621e8c0fb120e0694424855f09520f44879910709aa216c248c4910da9216e20f80270f7a2a4c5208a8f154a4c2c1e1815b0ea6255442d8a9104ba1f4c08943d1834a12a4a1485e7036e2aec29c8665151e42c426a90b681f703ec48380270f7612242b8810107a22ad407e856110d61cbc574886d895e20ea435c3db0b4e069424484ad09564d64ac88395066e116a1e8c4ab06f31cc42b24101834a141c27b84ab07a103ee20f81a5004e1eec244850709ee12b425584a90202181430388490b4e29343328369078603ec2b08afb158e158c39c86eb0e5a4d24574826908c621741b6869907c60b6416a817710be214c33e837882ef04bc09b817704ee270a42ec4630e720f0c1b482a505a20de4429885510be22140978137091a270c12384872819040601381010abe4c2c41b41018f762934080855f156920de41b8a4301f6255a42cc5e5151a2a243d78a7a9093141c27b84ab0c0e1c8c2b1483b8a720a7a3ffc7ff29110e2e25684ab257e0e2c9ac46658a0e00ac0d086650339169e2d387bb0f6a2c021e8c3d10c0d20d639e8767003629b240bd6ef0e2312b43884813804e17ec228872b27421ffe3ff8ae10f6a2b5a3ffc7bf0f6e2bf23edc9e30f7e27aa3eac9e30f6e27c23e3c7b714dd1e6625685fb07de566437ccacf0f7e2ba21f7c4ad09561cec1f78acf0f6e1be45784753895612a424d473f804213fcb2180d28e431c8c2ae43ef895a0fba388c7210cfd1c3e12a80c70d911be600d878f05751bde013850709ee0064255802b133e181c3dd899b08de241c39186e58246158a371c65926e90cf601680190e4e0cf2363c44525e5077e0ef81e103c6129c4f9847504091a8627b80190171199e27b801906c202ea332c62726e9197e25694368c6f18dc32f8ae10f5a2b6a32fc7b30f722c0231bcaf915fa1ebc56b439b8e52159217ec4ad09524ae217bc2fd07360bda31ac8db0542)))) (q (q (ReplayFast.packedGroup 6 0x8c0478a850f7229ec29c829f01fe040453a4115843213f2080c02301b22a3407d937514aa009c54287b914f6021432e85f90e7e050407e40ff92a22a142c98a3f003200ac254854b01fe04a487884bd0cbe2a0207dc023004e2a143dc8a7b011e28fc38b80d9151a182c311862714ee26c408f8a550ec604044a8883b00462a142cb83c9023e295409b8733004e03ec46288c32d42246c08a8cc50d4a156a07dc023150a165c09b873301b22a342ba84d501f60e1208fc02301b256a45464101804603645468027150a1ee453d862314ee189c4d881370c16023c51f83c90e660da407e854114ea584c48b88bf118a1314b50865f0d1e0b6207ec3eb004626c454281331301023e06c8023151a1cf401384ad09560dc44838a850f7229ec07e8981023e29b49ac875f14aa0e4c0478a770202182c31389b102b60b8409b824910de2544460815d2c2629d2080c02301b22a340428907150a009c3dc8a7b01fa19940b081011361058625584ad01b2008c546811f26b2241c54280270f7229ec07e8981041604ce125815a811f12ac25680d900462a3408f9359120e2a1401387b914f603f44c084a90c46023c95989b102b609244a8411f8046241c54280270f7229ec398872f14ea21b453f40fd804e20ec01180fd14ea12b426884af14fe1cbc34282bd026903f6255811f0bf20de2042c133120e008c0998161010a29ec98580fd022728fc00c802b12a2249453a81290bc2167407f90fc81fb04cc042850709ee24942ff408581b2008c0b08a8d02661d4c53b80fd0cb609f40428019005607740428a7504fa25442c58715048e009c4838a3f078e044c07f880d21fa21543c393d281fb05840118133010a29d406c8a8d0ea629dc28384f71302181c2f3930b130229d400c802b12a2049407e858b21f90586991813381b2009c283802b04ba1ee4099849d094605840bb895b06c20d7413a827b0de228245168991033a27842c28a5e82ef128c283802b04f209fc14086a1033a24f44b3836106ba09444a389490b0a253a0b0c0270266128c12e87b902c205dc134827f094612740158507033a1a840a5801900420d841ae8363012227840e980d10302287c16889d4830306044e68585139d060603d82d11dda06044d5417786c20d741b1817684d30084013825d0f7204cc0b0814b094612743858507003200ac1b0835d06c61bc4048817704fe06744f081d304d227544e689cf0b0a25ba134c07b2c4a031475541d383a625cc20989fa83a71094208897c82ef00640a58021012213fc06986371376282451689e32ad2031c03d8a5f08223b120b0c14b09460064010827904e22644350836106c628244f18091084a02bc03d8eaa8267008c2c6802304ba009c3dc8a7b03a6254415c8a55048e26c40bb846b02660dac1ea87332c5e218c1d0886f10721f4c0b089d706be0d6c4ff849526ae09a20b0c3d500f60bec3a381608573036401186e31519074e013825d0f72008c53d80d9151a091c13b827d0cca178c0adc02b0a0e068c01189b114aa1d8c4c0839305c20604437887310ae208c0e985d50bce29d415c895102ba28fc2af83c901ee056a15cc46b06d605dcb1742a18302031c7b281af203109760118a8504ba0f5c1b880d915fa11ec39e850709ee006401084ff054209fc13d89af04e22b5c4b18ab50bfe270c069835d06c6178451a89eb299e031c03d8eca8543008c54284a301b22bf4350899b06c20d745088a352ad21614533425d80462a1452684a304ba266c3508423149a00b400c836106c628444f582c3015e0a847e0425d84f6258c1b0835d06c6284451a89eb08420b4415c425188f64ea209ec625047d036606c8023004e04f43d68a850f3a18dc01387ad06c614e409a8a9c83a30f5c23a842f094d01d62848507076e11d403a415d8956243209ec02315120d8c06c80270f3a18dc29c842d026b006401084a9012a2cea06cd3230f3a008c01388590127021453a871100fb14e453f84af14e1008e013848900461e743d888590b4e14e4042871115422ae42578aec8047008c580802700fa15c42448af9079e024c576883b15f212ac25484af15720364488891d26a2590c4e395a914d605743998593026e5a8407dc027095a12a4167869d05b20b5425e82690aea182c9b240d98d561c3425483ad0ea225942c98afb1591024e011807d15f20f3c013857109122c04049829f01f60db4358865f05b204d413484ab004213fc2549643138e036409e84bd02bb126c564413d8952031c8434135804e122403e80231602197c16c857115f20f3c04980fb06da045414f848526921eacb2187730c16188c4e38a6b159211941b58593097a04dc428411585a60b4416c82fd04d103ee01384ad09521a6416c80fb05aa0d6c13440fb95f2009c14f84ad09521a6416c8115026a03ec55c41358d4a167c25484c70269045657c8027053e12b4254869905b21a9439989650b5203ec55c815d123a045409ac13d159104562548623011e4dd44e3882514d503ee2569334812701f401385390ae101f6388807c810b0064255802b08de1c8c423809307ba1b9203ec0230cbe2bd4483931d149e2bb4016801913de0b2416d4023804e1ef407d8115004601f42f293490dd61d6c042407d804603ec08a807d0e2214e417e824d0ea612149a496430f56) (q (ReplayFast.packedGroup 6 0x299c5088a35015f09842c280af061e128c7d640f981a200ac283802306c20d7412481a1022e006c27b8019017212b42558991141228b407c8a5e8027006c0094137804604b62558302822f006c01184ab0606004e068802b0a0e008c1b0835d0492068427b80190172004c25684ab131229645028a2701f31614057830f0946371c3c793a681a3008c15880d10046112c0098aab0bfa1e5a068c0d10046112c00981370f2e17f455d40d1804612ac07c8023002603440134095822e1ca404a40f98e5217f42ae40d18f66016c55a4095895617f42b24013843a0bac009802307ae03e4222872b095a00b41b0867f0259004e009821d0a96008c28384f7003200ac04a80b9069604ac09d80d103a2009472c81c083a315541ae89770f2e0bac0168019086611244be82c304d225cc18791ce81a304ec01180190a9600ac04a812b00260d2c27b80b9043a07440ef84010866112402d80d083a307440e041df8f2e008a0e8c2eb0a0e00b400c802b086611240d082c304d242aa09dc0230a96004c04a834b09461e5a04ac0950046112c015813b07be09ec4e084a70cce11d4559413b8046004c10e82eb09ee00b400c802109fe02443338361058609a429d84d10d06059416b867703a104960628ea0812b199c00c802b0a9604a413d83df0046112c10e85071382129c0ef83b508f610dc1b08269003200ac2a58129043a0bac016802109520b0c8b7809509a203147cb8fc11f863f147d581691f91004e01182b10a96008c00c802b02764ec412e8125076a004a09dc019043a152c011802b025604ec108836104d209e2108c3df050208aa09dc0190a9600ac09584f70172008c10e82eb0a0e12b401684ab080210cc22481a1058609a413c92e105020344012813b035e006c6e1878e827712b42558dff1c021e3a068c21d004609a413c802d05d60064161802109fe00ac4bc897d12e6266c1ae8369078a1ccc0a680d512ee0344429813b08d20c3c42f884b12d60d24108917084f30bac01680190586152c015812b09ee02e4010809104f225e49d1893c84f30bac0168019058620dc7698f8100f602bc4a3426985d600b400c82c3095a566407e425da76200640158da90d8e0a040924251853a12b452682a52b322ba2124c76d08ea10cc1fc421d86c6008c10e813713e1087601180270492278c00c8021095214e404a821c827711e409d8bf484531c4429c822913cd09263d9805b13d508a625789da843b2cec4ed421b95ae08a451641dd807e56320e8c1d113cd074e53d8a2d0e1e26ea0b7c44d02de16842ce8ad682df256c0b7896282f715fc0a3863281b305ec2ac8a990d562bca02ec05d04ca099c53d405d92a209ac4ad402381b20d8c011805d1511074603d895e81b3017406c412f8b6e084c2a140d9895a12a44f7812f15da074406c81650d461a5457a40d9825e2bb406c8af913de0a944838a4e83a3036457c802d025e0064b77412f81b21c4457c40d980462a241ae802315120364580847b0e7a07444f783d30e6612b4016802114720b44ad487a714d61bac1b584690d0e0d8432f829d22520ba457a82970d4e04bc96d8fca83a3074451c802301b22a2458095a914d60d844f78aed0d5a1c3427b802d003212a450a80bb058e0a8c18782291f7e0e7c8e541d180460d74544419d8a1650120c0c4d320cd05de1bb843082df166c22741618956155a0aec06515c5056e20e8bea811f1704047407582a601d20a0c511068504fe2a2862a826f11ec9a7405d8ef60172099c0a324c1047e0d3816e820309cc85340ff89b2242207dc043225500ee01d960e812706b48cb408f8a224a82043d1f30439021628f85bc810300dca264075808653fa02ec075011e009c049805d0c6e0d8c23d84f7095a00b400c84ff0cce14ec26880c50f4e1bac33f82c71aae5a2a03ac361011d017629c808f06c6024c047805d00ea04d44ed40758cbe04d454c846d0cce56a452b836106ba031450086c11449017604780d900ba0d7451d405d81b202040138093085a27c40438a5115fa1ac41e9870b0036023c04282d101f60f7c02e84a706c2100409f8a1880bb0f4c39984ab08f211d403a89cb086e29bc39692b315762b2c02e81372d42247207dc9f105a203ea043c0d901262bf4385801b011e0214284850703a21cbc1ae8779147629b416883bd002603ea040c093011e0364013808715fa0934578842d13e21c2c1ae8a3b05a20204528815d01f758944b340818d5612a4152808112ce2bec2a08acb1346164c211891e81031aac2e480810435021e049808f010a12b425480ff074e0f5c043836106ba127c08080fb2ad2106c51e841113ed044e03d807f12a90406080808e81ff03fc080c47b29de1e9c937931881ff0064010866708f6129c200836106ba141c016802b2b52590ca77865f034649bc471813505be03ec6d4829481fb18d44f389d1054e273207dc0fd01fe12bc5008a2513b603ec52040ff9462279c50680fb149503f64ef8a27140a290c07dc3c5027d024e991808f804603ec0498a7b2616023c28384f7124a17fc089409381f6008c04940fb804612ac25480fb01fa15ec53b40fd8046163407f8023150a009c06c8a8d011e28fc38b83c90f7229ec07d937514aa14e414f8593136203f42a08a750cbe0b6425e86a50ae622f43a840ff804e) (ReplayFast.packedGroup 6 0x16c03c85fb0172006c256802d09560084015873d2586585c39f84970cca1e3c39592bf025602444d98a25052a0a8452b409180b61cfc01196172586017405780790026034408d865b0e1d01e602e80ad004601e455a8091018501e602e80ad0026009c3da8079015e0932068c05d024501e603c82eb01a202b401187672786006c24b805b2c2a1cfcb0b92c301b24ee402e8013079e182c0798a8f152256fc4d940f380ba004c02d811b01e619643878a2681e712a4257859f26aa031c518407981a2008c3b393c30036125c056833d11c601e40b240d1804612b42548945269d01e602e80230ece4f0c064801b092e0064395805b09ee00ac07e807901721994095883305ca04d4062933e8193017409a8a8e81872a742578ae8815f008c048c72701210256257871914ae2a441b5853d0882202c40887d7107219cc33a82f680fb2554257895e8027016c0098023012a1ca453a872700f9025604a80ad8a72016a04ac013012229fc02d802314e212bc0968a74812312b433f405d826e016e0138013015a025401184ad0956016c00d878f00ba1ffc5428767092e585c98d87290e56288c53f8a7501a228fc04889d70d5a0a940b14091815a004c011801b00ba1ffc24b8729095a025402d84ab0f1e1d9c98d872b147e2a140688a7b0baa12a434c8a8108ee331448d88e50b224ee44d8860b04ae193a02ec0230e3e02bc02e8013015a03e4542805b14f60254011850709ee12b40168019095618044c0846f04c20a2c00d878f120e4efc3888a3f0592275c53f82a522e5017600980ad01f22a1404a802309ee0064010802b08021e543b693bf2616275c02e809112a201ec05780b9130257ec1458ea5036a13f2057c013015a008c9df89d72616254403d8019004202443888a7f012a00b401585fd120e29d451f82c902524dea056c0950026008c28384f7004e006c05686010e52125c3ff8907019102b604a802709ee008c056848b003202bca0e890528ae1e62057c0950026009c01180ad080202bc06180c90ffe03cc1af816f091e55a43df8a5e81e7008cb0b8013067d03262568013004e016c01180ad0916006c20084ab0e3e0aec38380f30eda100c3e380c88187254c40940af8026009c011801b005a0064057833d092e205c3ff40af812a008c016801906be4efc05788130e4e0b2a056c0270026016c04a8023095a00b400c84ab015a17f4061805d04d6095457f801b148e26ec3c7819314be04ec0c389e306be02bc5048727059631aa09dc02309ee24143cc867d0099030e05680270026016c04a802309ee12b425584a900361e3c061919102763ebc48291730cfa1e6209dd24f2331030e04a80230bfa141c01680192c3e07bc01880c308524efc38882bb0faa0b2407983ef054a3f02061c031012a141c01185fd2c3e004c3ff876726361be433b8fe8815b006c01180950a0e13dc30087290026009c24b89250ffd0256011801909ee025405d813b017102560118095015a030c38487290e4e1c7c395802705d6004c01187ff2c2e0d943cb8401087a062413583cb0f7e33045268251127506265428a7f147e03445be40c38036008c24b8013004e1d543ff40ad8036004c01180ad092e02bc4eb87d5004d02be00d8023092e004c9df87ff004d02b60098023095a00b400c84a90e4e1c7c39580ad14fe275c51f835f0d3227fc1658a81054e11dc0b240ad80461cac38f87290e12025413580ad148629344e887bf079e166c3a7835b123a0e8c50d40ad80461c7c05687db004d02b61e1809504d6008c395871f0e4e0d7c1ad80270f7e1be4508816f146a4ad423186d2812b004c01184ad005a00642548a7b015a030c02e825f1322064c57f809514be291c0c389e306be4efc34c8a0915ae02bc5698727159e0b2c153869f02c9061e0098a7b0046061c97080af802629ec56b80af01a20c4447b418795561c74393871f159e2b5c15280d10311030e0098a7b0046061c52380c90e121ca4393871f159e2b5c06880c313c60a940c440c386be0d6c5048a2d08c6030a0c4cad70d5a4e5410d8357141103260098a7b0786006c01184ad0956125c570846701921c1c3b68a5f080612344438857004e1ffc9df871113c62b3c152871a830f006c011872b092e004c01389070ffd032602d8026815b004c53d8023004213fc06989bb04aa1194056876d0192074c43a835b030e1cac21c82b4830f278c504801b095a00b400c84ab148e0b0c13480c305c61c2438340c98046004c143843f0f2d030e1e184ad082a030a056c01314f626ec2328255004612b40e08401015a0a1c144845308a202545048a4715560f0c38e80c3891a221c42b92b506fa2b3c14e9598815b00ac28381a314be004c53d89bb04aa13fc01080d300461b240e984fd01860324b0b8357030e062410c863314123edc8c480ad062507060158507034607044d082051321070652f801314f626ec2328023050e0a24103809515fe03dc5558a470e3a0f0c20186d306fd05be5268415142104ee2298796822f00fcb7340f98e8602ba068c16f089a131c2cd8588815f004c01188350ffd016e39d873d0ffd004e27b801901a202e4011801b00261ca424b836106ba092407c805b1346286451d80af14dd016e07c8023004e1ecc02d80f900460d841ae824909ee006406880b91336))) (q (ReplayFast.packedGroup 6 0x4f6c2bf83b7072255da218c177268909160f7816b00ca4d14142849d04890976b5f825c885f0d147d6429b853600ba0f0c67b012900a60f08028885b011cb5541e78a2a171c0f344298f3e3f7a065c5bf0195108e197855503960db220fd00d1ffa090c8024113865e044a129c55504a510762aa854d219d106e2a685ac84a33fd41288fee81cb07840724139827215da1ddcd570d06095c1dd44099ee640242048ff088332274b2d44158652565a0f3c1e70c09104e0fd802888230d147e840bf8a9e0dec0a980be83a3077c0b2805f03a10d561f683290d7e20fc1aa80c7063110360b28c0d1f7d0366843816521ee487c924809581b207ac04a4409981a3f5a0e8d259246245840e8910687fb40e43a3904087f33d941a28f9887e7173407e43ef87de05640ab90c687df440c0a891b086e700c4756407986e601e2065c09f0d7654a406543c7a5f60f1a083c5c703c6041a1f2c0311d650f7e197879087af1afcaba8ad887a70d141e8d469079f58ac47643cb8f0a0f2a1e6c0311d550f2e19796ec8793031475a43c791da1b421e2c34f2c410aae1558fdc85ab0bbc197837b05a90f0e2a8815701f50f061948f6c8777157c69941338b6e04ca1dccf8914563e7a1dbc1f509d50ece7ea93c51fc50ebe7c18f85278a3e4a1d6c72926710e9611a920724fe035c23e82da874707140dc84fc84d3087ca9094c304d10e864769352864f128c193439b8baa13b40e48ed0811b1e2c33c808c872b1aec1a2832505224f221c9c5051d510dc63ba8370871711541ed828a85b70fe43ba82da870b1e0c0c3437fade64902114c34104510de61928f6a82270dec0894377a76a562c52440bf837e02fc792437387e64bfa1b8c77701f9094e07680430b7606b414689431c92094c9a140e5870e03921b6c78b0cfa572c1b5889909e24eb21b5d52b2b950da626994be833f17340cf4363aaea1f84aec434b8bbe572a16ac67d05a90d0e9858907263a4c04ab1433fad0a250a19ec79723d61e4a126c6770501019e1cd872900cd04b63c585bb025a219444f88cd04990cd626c936a864f088c18dc1db050d0c4ea7d96c686231fcc6aa40ef83c603ba187c00d02110c0e2a69686855755d4448424389be0942089c2ab0dad01464e285c7015201440f19389022503be986938901de090a17ec5192b8e477a0b9c1730ec90bee2a68ca309a653f217bc4d319e10bce02f809f0a32134c65180272a620dca176c165220e0dec92c42e9ab361602172d2d7099d0b8e2aa86af2a190aae41882aa849b09342cc85ee85c3562c2f740c9835a0324ac593ca85bb16fc1078120856b3d543d2877101f90ace15982b485b70a7c4f080a901f902d632480b4802b076400a42d98a361d02099c51b02650b5e050907485734c0415c40198f6a0062165c3af05950b56022949c85a7138427d411f8642047a167c32506350b3631c83ba85970ee419342c98a063f9a163cd3f1a3e1ed400b42bf995631ec3d88ca8857b03147fa42bb8bfe0cd450b42b9920e4c7416242b5962e0e9464a42b18072010c01f8ea085430a84152c705260e35d43d88d2885430a8404d41b7836e154c68841b7836e10642068cf4836f337c2048ce282b718442ee914b036e4962095c12b18c6056c672840b19ed0a8615082a519da105469542a58842107467142a198ce32a420c8c7a825712246708c6281cb03c402880e502550a7e3bb83f8852b1434069425d80920972146c94311a60322140c55505e509fe02f8213144104be324812e84f718f42db82078aaa010cb1c41dd8cf607720e8c0a300820a441f6832103a203b410341158426045213cc89d194509a610f807884c303c40eb953884bb02a4078802e84af4cfc7fd85551f1109561838c1880530cdc01442518a9a19dc258424d8b7617b2124c1ad0b7651d205ac54f016908ae3a4874509dd08a62449486843b42340328f4484373d2c0329092821703b40d8810a8433417c0328f128227044c1214015a83a005428a88270b8e538a108c11927f1081e3e684f12d5908160ae8ec483bf425c0328f5083a73b4c032901c83a306c407680a105220fb43e4881927b907060ec9536836b2244a86418f87da063a0c9d05f20f607a48374189a3fa496c0f49232830f1e2c04d416f851a4f620b1c291064a58d20a1d05d00ca3c4209dc5c10a5e03f209bc143034504d60329070820f03c49c48106825b0284af040f380be03ca091c8ef26a5046e0d884fc8027004c37f40898026022208cc0130ca5044e00994e6821b004c3b5410780264f4207ec0130a1d00be009802e81f306dc27e40f3868a1b0c15f40d98642531a046c6bf06420232068c345023103262aa85ea81871ddc1fe407d83ca01f2046d3c1011902fe4688803005902be0f284fc815b0cec05f409586420232048c5bb02bd01f62dd84fc80f3075c499405d87b20e5202dc4471ff500b60868003020d00ae2b48650804f16dca57402385da1f42010c05909ba16dc9c640198e160f3c3a6892d0599004e25684ab0952008c02d801b0026017400c873b0a721c7c97093bf0e224f1c383849701920ea41e0875f0eda0934114807d0afe1cd4089826500422a4454b858b0129008602d801900464efc29c8134803301740098027015a02bc00c824d0f6a030c55a401980ba02b427b80190046) (q (ReplayFast.packedGroup 6 0x3ef4752874725ee226447987cf2dee1adc3c282eb08263eba0e8d32501ef3ee47d5804509be0c04a8840878212031c07b8525288e13440f789ad264a07547bb8fff1bc23ad480a808700ae00e47d280cb201a05042a584b311263f6c1a281d08197148c06541d58a4a511c26881ef135a4c941088db51d3e021c35d867725ee3d940ea88912bba3dd2108c677264a1494a2384d10422148c04f81ef05ab1aec16a92f68423148c0f789ad1d5e363c75c80870d7619dc75181d51d66032e32080ca83ab14440a093f90a961decb4284b081ef031c292944709a204240f7932501ee3ddc0b28d57013e148c17840f7821207bc32d816d018e14943ae8683288e13444d6932501ee19dc1088f7101c63a7c7b48f7b0fee00e40ea42118a4a4c9433b81ef0cb605b43ae8683288e13444d68511013e148c10882f18d764bac16ac899112223cc3ac886483ab54443a38821065e07545ea42119d4e3f147e7874725ee35ac44c864111e63f2438996f68213031c08482f12d260d441088f03218641348db91ab22f200d4272815700ae15443ec4211ad26084488392891ea2059435d97010086138497e831f05a606946694211ad26157c341821121fa434476e910b0cee4bdc26f82ef0a650846b49804304223d148f784e3140e0b5418f924d03e2334a108c04309be0dcc503831f19a607c43cb815709be15440218677140e34cc5998d610a724c2c1088d5909ea357a1b9d6931e26281c18f832f19a607c47974351808e5ac41af813085e3031c0848f731f6a401c7c58ffb0a464cfc26f81e71d62015c0ab804309be19dc50384b31132225c44d88f31202232404c96f701060bac1778fc704223f9460c8341201650bc3a387af0b65084621084250785079e2738a0b077504262928109042227b4b4988270d06515c0f391af1e0e46648e2816509c20f2a0f3d693104e05d40f38ed12176430485e90c909ca0f2a0f3d693104e079c78084f922ee138c16a41e780865a4c413855109be12dc44c88f303ce0bc40ab85391651079e26f80430aa212dc44b8805113223ccb498827014a144417881571666249408c8b4b03ce1d1c8a784fc85e33bf477c86bb07bd08462928aad002b196c0f994df014a1444413801506c20a2c14396dd26624ff410890a2821304247d98f7f0aa2010c7dc84df1f7a1d1c33b8a0709660c7c44c88970f9e232435986b70d165aec752817502ae0bbc2d785b31f5615a431c82b911fe09b45a541098a4a511c268865b155a14441a88f7101c63d8c7bb8e9f02ae15443fc80430cee4bdc42b8f7b1132225c3a388f30f9e201435b96f705de0bc43bd87850efe0df456f913302110d46291809f0a4a511c268865b155a14441a88f8f1ffe3ad435d804302ae1544a8c88991122225c4798865100a16d41b984a303ea5054b6e91f90c0205e43bd826d28c6355cb7b43739fd233741d78fa486a31494a2384d10cb62ab41588373094607d4a0a96dd02f20f8c1a893af06c90ebe0548adf023257f21b9c2b10a46027c32d85110d76281c33b84b51132224444b88f310ca2014b7b83af0b6a1dec1b991f915be17fc0d2854b076e57a4aad8f9a876f1e14210900307863e4a1b9ceb90f0a0f320e8c5230fde23e4066942f04161e74b0e410b8b2218b2063c10b018e0744142c4471f690746063810b17a23fc4803805b09b21022063c10b264a031c7b383b71f61031e0858511264a196c0f780c71b9e3fd433b817706e613a497b850103a222620bbc1ef0861031e08581ef0cb61444992916702ee13a44ec94470a0252b430289f5018e3ddc7ff83c9201a1aec04f856d05fa4ee469e860d1a71031e06382558d6a3a7a063d6c71146237c45289010d6a0f9475780c71d7105de0f7865b264a4d1414282551bc205da142cdb502ed095632d81ef02d60a1410596c7114e1fcc6aa8345268a07bc9928dc702ed07464798e4f0c09042e08591fb0abe09540e8927724d643ccb4993870cee010c3418d332a2213a418f96b083a3042c12a855f23f60f0488391b72512144cb4985510d065c0469984e900ee1f9c90581d08783042c12a91fb00021ad418f80e726665ac43fa8f1310960d2212ad1fb1ee6401c7c58ffb1fe24cfc217410b82160f0421b8255234910de413969304aa4644a2b919f217e45d426f86bb00860cbc97e43c18782209cb498255233205948d78045065e134ca88442f808653f4b6343c1904e5a4c12a80010d6a0c7cb588ef9065e3bf212ac7df09d210ba085c51122ce09547f78f871fea3dbc7d880430d7619dc5038551013e148c32d951902be226444b85b511e62014367877b23f22b7c0fa8f9d1fc210840854255a2ce144412a8f771f723e3c7ff809f00be196ca8c8891113a540cb2c89b90b6a15a480685270c5a18bc80a822d0b22004c8fc85ff124a09c45414255a2ce0f04348851b0d761ad421980e70db61fd43ce884b04aa089c75c879f07c90f067b38fb306263dfa12ad1670d22146c35d800108664da436d83410f3a089c1a4907304aa10a460683c0885310a47ec434988664da428d86910d761b6c238867725d637e444c805f00c623cc3688348886719dc732431386265462217d44703e6196c4138e2e876f3ee47d9842f0669031e35d8e5f018e39c21c8cc0d1fa9089e32a85110a4e1704b69862d044e) (ReplayFast.packedGroup 6 0x1a6400933b00e901461ba805100d202b441381071d9241e4848811f806e138c1b9410780d2418c41380f3088e041c766907f207a40ac0ac84e1023d041e03480ad0d06418c4138247088e05d4079810702b20bbc2728b11263a2d2c3a383fd013640bc08fc1ab061d041e102832f01b102b6034816520ba3b04223815909ca4074413804d037a418c079830f206501a628a8077008e02b405d831f06a201a4083824100024212083c0d9026a41fc84384d303d1036602284df2a2101a628a804706a202ec18f905b00020592028c051104e01a404280d901be3d2206cc4f9088e037c76d81e11e4101a6079882700d20362079c8270c3501a622380690cf2037c07981071daa137c0f44107812a21ec79540f39dda032c76b40d9904e111c28a9153019b059406f8ee91da6032e26f8de2810b037c788406980d2037c799406981be3b8477a811f1e4d014628a8047015a02ec992831f00a213e41a880692e0202140b280952201021600090f103c2479a034d22900024862028c515008e02ec18f9325015a0d44042805102ca01a40b297012922134c06c405189be01440009491140e010c8664085868a01440b28069a43e0c74909405189be01440228a0680a300048e5400d801a3dcc0438051001a401c7fd84df0046282c2044023801a3dcc043802300a3037c75840239f8e401c33c8ffb20161d1c0118ff12d76139c0b3868309be351a011c4d903aa0852006c087004601a40658f750d76003474f8f7102b214441238f7709ca09547b7852525ee224444b95dd11923d940288f630aa20212065c069001a3a7c7b881591eee1394025867725ee231c44c88f32dee1decabb854b010b3dec037c64d22ad01a6006813701be01a40668525001a14441238eb51d66042403780511d46032c75c40518152171c028866f272d01be32186770d7636346c48523013e3a8403781530aa2500c44c8891112e057c30a856b0ade240404288c90db61b7c2d9868d0d260d1c11540cd81be0332025c677009503360068eb500d219dc08486bb0caa14942918511048e3ae43268747019a3aa41a2804b11d223e435b86df05d61e74a1684132cda051c0838eab1d4608ec1fb83ed090632fa025c8ef1126012cb7b40cd824a01bc0a98551264101bea8c8ea080d3003409b8069001a49bc196944b012e0d1403740979d523f4c35a8fda80df0cd40664069801a13a2025c4b10ef63842006ca0b060e012c0068f771ee23dbc26c86910d76146c0008433063e4da436d918306820d949918f7b0c9a1d1c3cf8d710caa3dd2006ca0b001a3fbc7ff9167072100365059167001a282c18382470296239c04b92dd00aa0c2c066806f201a01a4109856d00a208f45fd40cd8a463f4c7f98ff90d760d141098e710fe20332037c30700de104c079414b801a282c18385110a6214e40a58413020e060c079900d22ca05a47d241839ff23e740658ff28297012c1a18a0b029601a67fa900d03023e3a006ca0b060e012c28882470a4e195493784d1068601a40c18fdb1fea40543618345001a3e3c2099165020e06a419483d11f49003680a864d0b82378c3b294031f4a00342b48fe902165a420c1c51100960c1c293834324de134432a8a0b0296104c08380f31fa63f847ce8345065210540d583ce81e7017c9ea8691113e03cc4778fdf1fa219dc3c296f6829701bc7c38ff90cee154432687471ab609b46b5406f80be4f54348889f01e6224c3b28f8280d30c1c123814b04ce054c127826504b64c4c03490151f1e104c8b281071fb60ca41e98fa480d301a434d830700de3e1c7fc84130e8e041c60382c11a5101be34880f315de35c2011c087004601bc7b48f711d3e00dc7bb84e506f2281a037c06f01be3ad40848045269a544209bc0df1d5d0346ad4813680df037c753402380de3da46d98daf1ee23ddc0688f6f09b219ec02286910a361aec219834926d237e447586db109e11c41688061004503467bb8f712d76139c0b3867709be3dec34190e880df060c1e5806f1ffe3f140688fd487970edc7e183c3a2ce0df21e0c65507110ede02486512d7601ac273813108ba49bc98892b6875f3fd47e191671fc201141b9c32f140d01be02f84d3081a01146fc806f2a21075645287cf25bd060e0c181d4842b1364b6341d58a463ffc7e28fd5068a03447f781d52d750346291832501a1060e1b985230d06355c0c181651fea3f6cb5d834503ab0c9410a41838a22137c0ea837d0a4a1944273853b2c7a49bc6a5818308510df60c18fd283ab137c2918fc31f023efcb5d80430aa20d1434581d486e7017c25d84d306e637e40c18fda86e7022c0b2431d865e19f426992eb062722644799556801b06f42a88899112e21144028df7005a003418b840b0639046632a814102320e22187c0430aa203b49a184b6855f0cbc1bd830f055d0c061788eaf09ae3fba178c4e109a63ab200acbd10cb607cc4138e2f0029042e085862e85ab154407681b119ba553448742858ada34f2108c4e309be3c020eac6bb124212ca0e8c4e11d69042626f84e31d5d031e33b82d481173f0c1898f80810f031c0848087050a26b45e88eb101162f44803867725ee226447996f70ef64dfc8c38fe481172f447fd8fc7200e00dc272808b2a21021e0638109010e4c947d981d1264a3ee433b84df1416))))) (q (q (q (ReplayFast.packedGroup 6 0x57c05680c1001a0a7407581bf016903ae060800d1f0e08ac7c740b5813e148c060800d0d761534af7864902a65464a6c947b040e56bc07d88970f0616e407588c9016a26f40a6822b0271057e06080232d2600340568649038a15342ea855f008210041048bb91416459c0adc539174d0366060800d1f4a05ac7ce40ad80465a4c0208ea514163ec47d6815b1f7102560df8153008619242a684d306d2536407d88970f061e2c46489bd0169012633e97048047008c2238049012a01040ba85d50abe153434180d90c9202b40f48ee102a6057a0f4c4df0cf6356429c8d32815b1a0c056815fae022cca06cc0411df23c1c06c83251df502562a684470fce5ac4aaf831f034a0254324815f02ca572c44c8897108a4bbca6385f10f16484a0afc0d9012a1924128804c812b0104a2b815f02ca43148c580952331057e2a684df062612c2024c023088e01040608087024a157c02481751dba3d4478981530aa219ec098c68316650126223804113da1f9cb58955f23f60c7c0d281e90086054c2a88a0705da03ea011c26100463a9c0af8ea880470304011854d00920594ae58899108a4fa47ed40499aae1a0c02480c1004615342ea84df0962224444e821502620df47e1413189ce5aec0988d3316a24ada130c0c1004617542af80f70c921a0c2a68d571ab209840b28f8f02a600b480a426189be14e41dd42518a9a5c043c581d11876137c0b2415f9d6a19e40af423b956e4ed20b5c0c113fa0cd42dd83f882bf0f1c9f4402d837e1aec3c195b711aa23444798803248a1b3c153802c80830104b49804117a2030412380ab010e17542af854d0a26498c048c6830baa08ea020c0c1048e00c404385d500821aec0488523013e05ac0af85b7201a107c33b889911e65c1480840418d76091c06080410122148c04f8a0b0062459c04385d504c216dc4fc88ab11222284651825084c33fcc806841f00be3cc212dc1f12c9109563b687930e521c9c1bf42458cfa572c197951a8123024428992630122030412380ab010e17545e8855f0a9a1754b4982448123091c0608090848b1a0c11dc7972e02168a08cc5270231088e2918394840b12841c541d5808a50d20e8c32f06d9060e28c8acc819316ec0644127a616049a096c4d5086503a61d382ca804f146401340978d763192048c031025a02440b5852b001a175432c80971456088c2e69513267e18cc2bc879d111e06940ed9569034603a415884b31132225c4798901100a060caf38f8f0a4619dcb7b942f0f1610420c1c3931d55025e006854d02d6148c04f86bb02be16ec7518039012d057e2a6815f10ca19dc4488dd1079105ae08481d0812f1aec291809f0966226444888f310ca16ec7d286772e0a0812048c00d0a4e19641788523013e03440ea80970d86056c7ce854d0cee0242096c0f7141603dc006865922ce148c04f823b145605ac4e9887900aa060c1158fdb0d8604b211dc5270cb2459c291823b1fb63e3c36182d701a23e9211dc52304563e1c35d867705ae0b8c7ce83271fc108ae10a889f0a46027c1a94227821a1e4a0f7c647054907a686e90f3181a441a0adc4d9181904b67d285d51fd2056c09641839fc23f4c9ef8f9c82db30347e840d184461734068414b8a46027c35d816c81ef052c02080f70306148c0f7854d03d107be09a91b681ef010407b41e9807a1aec198867d0695078635d84c8808300c402040e7a8225c12045cf3b09ca136c93b404182960104006808b01ce07a40f781e903a21aec291809f201a355c0f041ef8212148c04f86bb0cfa153406c815f064a16dc7ec41e18a9a07820f4c523013e28ac0f48eb51aae3e942a684e10d7602420f4c1090a46027c35d867d03de0bbc0f482059f52153404841e98e8e07a20f7cea30a9a19f404841d59fea3ad43d08fa481cf00340458523013e26b48b381ef03aa039c2db86bb0cf215340af41ef935a05ac0458523013e28ac32c8879075e017c6b48fa51fd2056c35d812c83d3159cb8241e79d66130c7f941d5a2ce0af4806804505f5039e6b48ff28083052c006808b03aa010499f80e683c316dc0af40e78a46027c7c78d571d6a1aec21184e102be3fa416b85b709463e9480681db1acd0346a8980d10c6501060458077267e157c7c786831aae010421184b91fd2226407384a311e61ff4692970511160e620eac00d0116075499f855f02121a0c291809f0d7619e469985391ab203640af86470bb23ae41698f9283ab00340458d690786139c26f83ba835315b445188c920f9022e0458ea703aa05940d486bb0a46027c272854d0cee057a0d4c5bb0b6e06a20eac1651f02153c0458ea70d76148c04f84e50abe1a0c1dd86770a720cfc0af85d71ab1022e35d8523013e022c4d681651f86017c26c89fd004e16ec0d4cfc914563e5a045c1650116137c0f3408b9f861364045416dadc6572a0b4d2f10be1052e0b4816d0baa021c06d85d5010e052c783839f076e46920c1c13502c905b60b485d5010e05b406284d1288e149459d416d8cb607bc0b6804902d626b40bb887904c20ef439e82270489049e4838925024d05a60b485d5010e00f40189457029643142a884b90d760cc43e5416982ca052e2ea8087026b137c0624125810e01440064107815a013406f8ed300863b4c78a82d51dd102b60ac81531da5) (ReplayFast.packedGroup 6 0x794aaf40db8006037406d8f0082c355d43c183a081f3070c07c415f87da0b3a0a2c7270679046e77784d51de9005600a84b280771afc195803a8133000c87e40918cfa094a02bc6bf028900a602389ec804706f408d401591a656da001c003004602440af8447002a157c04880290006008cb49825b01f602643cb8056813300a412d96930046442486a957d21d9015e01c80570052096cb4980230aa258c40ab8899112e226c41788050132020c0b0867d05de0abc9324161809a47f4203940703b244d207dcf531dc63c642118f348123000c2238003004602441a880fa812300542af8003005210b4011969301220622085c6fd01771c043628160802b00a4001800f8fbe030400a4003805200c400780290046379c08590090176058c7fb8003201e19640b640bb8046042c0078029017605b6804901710124e2c80987470c8e19dc6b54163a01215344d684e70abe405c4048d35202502ee32c80ba8217003c01180290cb637a43bd81631fee134c0e781771f2205cc3b2900f1122149c2e084190215058e0118029155a3adc809867725ee22644798c650d9d003e0d58163004605b40dc90088007134c02f8023001e000a0dcd01720261d1c3c186470cee21346b6416d82da06e40e7c0231d6e3fdc80984e925ee49bc4488279201d06e6011816d1fee058c01480230a222b7c7d384d300be14746f48177202e404c7c887470cee010c0b9876501da403c4488897071255dc44e8805034a249413695f31ad505b60b180232026405c3a3816d201215343c186471aba24946ba416d804600a4809851115be2ab47d38eb725ee226444888f302da403c1c48fdd03ea10547f5416d804614842df95751fb9058e01481630cb619640b681ab806200a20b6c0232012403c80b8ff70f060bca0b1c0290cb200a432d80290046058c01880ba82c726b450580312012403c80b8f91267e3f3440088d30cd102ee75b84e120123adc80790170a9a00e40b140918a9a0242023c0472abe02ec13e8d448187534c06180fc82d7153c170861282d316ec0dc95f482c71e0c15b400382e6000a013c4f1004d049e0e88220804f1e0ca2440038a9a00a4123809f0b6e0bec17993fb004e4d7c651856d00061e2c3c4877d039e1af444f853f104622ba049c1ed2c6d00a601480232386049c014802309be5a4c8c6809322f9049e0148023026a3eea083d03509f903ae785815721910366aaf81f913d9033605485c701f902ee27394ec80e701cc0d681c31f4d01ce74a9008808b14440a083ad078100ae32a85c128b25b4a014c0730052029428a80d90b8202ecb498447104e03cc293926f01fa134408c86b9034a008c02280cd2e020cbc01590ec8177170428a80a5008e0dd4aa89325104e56ec05d81a5063e149c93780fd09a21ae4022c0232e0200ac97e804521a903660148073004603040759693088e209c07980d902ea08f4093810682bf138426f8f5c824f19f4b4980230d06037c586820d1ded03ae28a83752aa24c9441395bb034a0d4401180fb2e0200ac07540fb89a6137c94040eb804643e488782f721a900ae0a98551061e03ec8a6837b226900a603980dd0056008c075802302c63e4432a9013076e405c33b864d0e8e00a47d381271fd6122c3c281ab0f8a24dc1aa8fdc824f07ec0af81270d0635aa014c6550a2202a40f189c5272e00a4971811904620fd49ed819c82c7008c2a881532026405c26f80ef9b3a1522015c023201e030406f8eb72026137c33b802b1f220edc7fb827f1baa16d42df889f1f4e224c9e780ee8057008c06f8eb70c8605cca3d802b1fed057e1838412828b0ca43c2951e816b15b405a412f8cf20c9426540f782a60564750407381ba008c07b807320125a4c3f3835123f60622049c6bf0cee01148af407381ba03dc03984470c92008cb4987e72abe5ac40d2831f2e0209448768145242901ce06e80f70046057c0b480931f4e01cc807812f00d63fda039c54d0c92173480982431132225c42292ef1e4a3fac03980e51fba0fac0b18fcc82bf008c7c8815f02d3137c809415f8c9253643c1901681ef057c01180f682bf057c01180df0a9a5a4c2238f1902ea157c77180d9084601a40df8f351dee0794582415f81be008c75b414da82256da09cc54f037e054c6d288b72b6d04c601b80351f0103de06f8f5281d7037c75b40d987de054c77140b58982228c46485b080d71494273806b04b900a629383f28047008c06e8028815f136c272927c815b4b34aab407d8b9e4fda020c1cd0f1605a4aec40298046036c01180ab018203dc0208029073e46945058f06805304d4011c02301be1aec02080230052111cb4985230182021c056807d015e153c0ab85d50abe010403b81750cfa04c2057d69322e60cec27082d7015e334a03ec4472d26010485e90bb0a9a0cec0a5807d19a502b622385d50abe01dc0ba969308021e2c05681570a9e1e5c59b40ad8f1642ec2a682448053008c06f8041004603040068dd1113223cc7dc86772e0a3ef2011c0232d2600a4060800d1d6a19dc121889911e65c1475c4029816a008c5058307015a0304b49800d22ce024c07580d9005245940b68fe081d7008c505969322ce02b4060800d038a19242a68f250f1623544688c3b108a225433b84b31fb600141a29130816b008c505969322ce)) (q (ReplayFast.packedGroup 6 0x418204cc0012129016e3cf851f0c8a21fa023c47d01ad0016000800500ca087402384df212d011e000800500ca011c0628f72808f000403296930fce064a002c6bb000a3ce40628eb1088e5a4c7918edd1e26010c8f0400580023b2c79186c3014654741a0807100b63d3c28f804711f224043f1883f27ce0864b498eb106560c5c18c800507d6576443381a5030a16d4779964703423c0c07884ec80b700047658f23043a016c8b185131d62077c195800a80b70004765948f1de60874b3b8f0309a2077c06580c51dba111c758404780023b2c79186c32a3a0d0428f86dd0d16487426880c529223ac4b498218801f14e469e400b89be0f82001c04701f9000600580db00060474007814b00b60002007c00f026e0472007c11d0a2a029400780032522111c4139693039e13e4083811925324a540f9867910f646c2011c67d2a36572a007c00f088e0472007c11d01be03cc00788272d26026400580db0006030427c8125020e06f48ad929906f60cbcb2b88770855003e007828f001e045408e80df104e026429080030046464a007c0df001e047206fc0df0295044e3c2811281bf047400580030003037c0ce928b1e8a5ac4014831f000249aa0cec00b00064a220bdc32f1a91008e27e802328cd026600580990016036c0608125039d052e00580032516002c06d80c1010d04de00580db018201460288086823b002c06d80030182003480041078016036c00180c123de04948fa40e78d765c0488692a90f060cfa04fc227021a38d2042c0e72b6d017e35d82d8808f067402f862c8017002c2238047013e021400180df1e95027e04281070016000caaf809f023a13e48fa84232205047600181e522b5027e005955f2d62011c12385d502fe0cec1014085808e091c00585d5010a05fc223809f2abe1f9c101409f8016021402384470a46041c00186bb1c42037c4488f1104ba3b6a042c11d0a46041c0058003013e04dc042835123ce08240b240858006041c0428046826f002c001903509f21e2c001800b088e108c3c090da823b041c0058003225e111c859825d113223cc024915c820f5a4c00540dd8dfa172c02f817b0c59017e2e5876f01f9011e0238003252a002c023840f00be1aec291800b17a2144c001809f01ba13e43c58423045609142db85bb05f2070487f40dd84b6002a02fc00b0baa000c06e8447218238ccb4991770846052c8c985bb020d011e04f80470a3a017c09b811d01b904de0058bd100be147425d85130006027c26a811d039e04dcaaf920b03e2456c2039252826f002c5e881cf0aaa17542af867709d234ccb498682823b13541038ae6808f002c2898003026e2f44023927121e21aec33b833f299a1e2c18f924303e202f2023c00b008e2f442ea80032d26096c27c8797033e04742118eda833f17542af800b2d261a0cb80878b1ac204442aa81ce826f002c2ea800301ba467c29186bb0cee04dc86089ed067e0844a5e82d7020d04de223800a823b3c4402391e6822309b499392f681cb2194454893511f209fa017c45708b60474088802e8017036c0018fd501b6000c1538fb300163ff410985b72002088c0f58fc51fde282c09b400b81b6000c1538fb320020abc7c480e50a96002c0e281ad1fc63e7c8f2819f1f89002e00180db00163f1406d8003200203940cfcfd50a461aec1a2944105220c94130400b81b6000c801800301b60abc7c480e50a960a9c7d990010a461aec04f81451f3e479400541458b76568c124400b81b6000c8008fd5068a1e0c1538fb30a461aec2ea8fe30766122c19493df11da09447cf87ed25f60facae0819f00165b92072c00301b60a9c7d9900120061e0c07295b711aa23cc1368ffe81cb000c06d82af1f12400435d82a71f66148c801864b04763e7c3c1809f2bf216d46eb8dd30baa06940e2930d27123f8c1188fd5047a3f1419b8387274a039417f82c52652051474342af8006036c7ff80db0006400435d8677067e1e0c80142a781b6000c80085230d76027c15386591ffe19dc15788650b760ee47cf855512861abc1938fe2855f000c06d8fff0cee4004476970520050a9e00180db1ffa3ffc06d800320021aec291809f0b6e22a444f839d11224bdc33b82f51d5e250c7f789ad1f110a7635d8e7084ff1b6c34f87c084f35044922422bab9e08aa096c12d26d109b633b96f684c3176c9e4425d8cfa250a128d43d063108f6ae5883d27d108ae1979424842b155412d9693041a453402688cf0b7606cc1b5420d8aaa101c0e581d12269082626a82f5040f0d4c44f41c183b255740e040a9ab5602a20b9c65d235646cc0b991ac807b24fc01e41eb868a0c4414c41cf8006440a06ec003236102a62db836e80fb02a403e40db81ba000c01891af0062000c0e79177040e00c450580da839f00c400191b1230a148c1a2953303d6073a103c0dd0062000c8cf924f235d07ee2aa9201128507a628885fe83af327c06241cf8646242c31886a9120500f601e80ad866219e405680b083734cec3094079843e0d3413481d7094601e4141416f86ce05bc8ea41ab813a5b8c6e841a98c920dda0c3c15709b606a48ef4075837e01d4ac58608827f14b403896772a3a4abc28b813f246905de5f68187251905862db8160811b3d147888edb011a3d220b9c63d054905b619283d682c7) (q (ReplayFast.packedGroup 6 0x544128809b06f648ec10e882d105e20143ee84590012138c041425184b23d6c12892a904b23d6c1299111104e40d494f916909c653da0d7c253222206140e481af24964a7a13fc27f2d26404213fc2591eb62d34954425980ca0612129c18504a601947ad4253a526111c8eb901084a30384808424581c200320eac5252945013e02787bd0f6e31720bfc17f01e6046a0bfc511047a52ac052926f0a520ad4123932502ea05fc09e82e903aa3d1c79e8edf034e15440a98b250bf22c0a0eac1d5048a378c7728ee31db21e7c1424245a5b2134c9f2805b1db108f6016831c83ab144c3058247019652ac32e93251e9a3b6c02d8f4a8237091c1718529047a1e6c7518513295604f4b498eeb1dd23bdc08d8147864a075209ec071255e59949168147027908f617184d1018a13a4751951d2d260d0477594911dd106863cf81a083fb14a4a2341f9a40e56a412c40e58f3e1aec28f85d50b6e18f43c18add1af203949c58d6e83ef08e49b141b38c3a187c2da856905ca26720d0c51f0ada1a4453088a51146240446f86190c3e13c410595eb0dc1063605e827f0342133477f8f0109a602f4782856d1e1209fc29482e903423c2c3cf8641031a495c69e41a183420fc475241a189a213a413f951d06825a4c77d94911df102f678480bd1d4a0684781926f09a209fc288813b0d7219542e08efb0366069401f832b2dc24d2a0d9cf09017a3a940d08f0324de134428881410782152c3bd9353151623c205ec27f0a52144c0d980b9817a17dc05c41b3834a09fc0dc84fd1e123bec11e820b03663bf41f681f703f23b44076818b103a211421396931df107de22382028367144c784827f071a07dc0fe8ef91da23c0c19296450b76207440f8845053206cc99b423d84fe073e29481c581ae034c0088357259506e628985290749001e0038314834309fc0d080f91e0e3bec1958d2e83674e6477f41a19e0a16dc35d809d04fe14a478587830f3e18f49eb80711dfe28dc47693531df503e60d280f928420e6a0c8c02d05e5060e85c910b21c605c61f6819082db37b46ee8dcf1bc21d2c6c741699fd23aac7f586b51fc104de0028f5281bf088417684f925ce077a034c0a5014e0032027cc310f5e30ba016c44700d2013c028823d0cfa00b409b842304a60b0481a82e2805b01a4027805101be40d40b481510aaa108c016809a82d3037c81a844700a20be43c581110445037e034867d088e013c02880df035a16ec12994850425037e2238069009e014418581510aaa00b41914069809e014411e806902d25a4c06f4169ad2608f40348051206a01343c5811102c9037e17081ad0b7652141534069ad260aba027c04f00d2111c17d4069809e01a4b4980de80d3013c0288069084640d40e7404f80d2014428992110382013c12d81690d7615540b682b101820af43c581cb0a3e16dc05184f282db108c12e822102e20b520b4c51300d2096c908804f03822f440288183061e0be40d0867d0a3e16dc3c5816c80d3014411e80ab036601a43c5969303720abc0b482a68373014411e80ab036601a43c58bd1037204dc0b482128373014405581b3084601a20d9c051015616ec223969305f6037c0d9855506d6036e3c1826c80d3014411e8bd104b60b0417c806909f102ae27e80ab2d26096c170842305d902ae27e8bd1061501a60dc963080a3111cb498051104e096c81a80db0622071418c806904610146b4984470156021c028800501b608c416b831109c23a22028c0ab00a108f6b58831f06a201dc35d823b000a111c11e87e7299a0b3c17c821309a61e2c0be951b096108f6b588339066108ee05585d500a1060e06f8bd1051d009e00680510455003611d8245001a0c5c11e86770486153444c889711e64bbc01396fa816b06cc140400d8baa0032031c5190169018649288092aed00360068250800f15b428c84d30a9a18ec2db8891112e227445888c925de26e425f81830c3216ac20d85e9000e0024030806308e61d8438583d5146e22b443486630dcd0a4e06f939b018108761908292829b0534922413b814e04ea0c8c6bf0a0a16ec0c840018002087210dc0010435074e00081d2828700040a142418002090219ac00126a90cc60009062865b0004a454327800251c20bec00102f90c8e0009040863b00047674319800240ea071c00101c50c5e0008f728627000481743118002409a187c00120510c2e000901885f7000480d42f98002408217bc0011bdd0bd60008df085e7000484442f180024202176c001206d0bae000903e85c7000475e42e1800240ca16bc00120f50b56000906885a3000483742cf8002408a165c00121090b160008eca8583000476242bd8002415a158c00120b10abe0008ec0854f000482e428f8002407213fc0011d7d09b6000905484c30004825425180023de2122c0011eed08f60008f7a847700047b8423180024232115c001212d088e000902a84330004816421380024092108c001213d08260009052840f000484941eb800242620efc00120ed073e0009046838b000482641bd800241aa0d0c001203d067e000908e833b00048274193800242720c2c0012141052e0009086826f000475d41258002424208ec0011d99045600090a4820f000482840f18002419206fc0012085036e000905e8197000476440c18002) (ReplayFast.packedGroup 6 0xb400681c9015500d602885d501b2003404380350fbe082206cc0d9018a03c409a84d30295036608180f101b1040e06c91d7026a002c556810681b31754006808706a200d2028c051042602b40068135044502b6016821880a302b4081800b0baa014412240ad80ee091c0a180ad001a036411d81910422060410d40ad837602b2077c55102a603ba0a2c39f048102b603b8043018a02b4120839f0aa2052c3f28a0b02c902b626f8207066a02b450582a68287050c0eb800c828701a40a1802d0411050e0eb800d01ba56ec11d926f09a2081c10c8de305d504de03b8004823b0c4c0be8d34800b00140f54027801a01dc00580bf006a2d3401340dd817e00d400580dd00a203ae5a6800c81bb02fc01a800b004f037401340bf823a02fc006800b01d600c4070819c81d701a4075800c823b00d405f800d023a002a075c0e101d5048e0f684a3066e0e1c712825526fd047628f85b70d7603840d580f180620982075d1d704c1037606284e1024902fe0168035801603ac006810303d6081c09180350a9e055c08e80bf05e207c40f2820903520baa05fc1a50f16037417581d90412192405f80f0823b03ac0068103023a07aa091c0eb001a111c10c40f1ad2603c208ec4472d26592410c80f108460bc2081c2070016047410c803501d600340ab9693104e03cc07882f105d60dec07681b10206201444b9630823b03ac07dc447001903e6992800c81d7081c068d1d7001502f6070800a8163087c18d400f801e2182055c5b70a3e1aec04e803f2982543c27987eb112202c436684b8810b11fc0cc823e80471bac71a400b80460214005813701f602ac7598eb51d6e008c934889104863aba055c00b026e03ec04280ab1eba3d5c28f85b7007e00c41b181c3031902ae00580fb026e031426f80aa80ab35cc4048d70801702f402a851101a20d04042802300163acc75c8eb51d5e147c3ab879f053a190475688fd255e237c10580cb0612187a005c0bd0a22002c1f894aa801702f402a80d101f60d741ad8357010a14e4075832b26ca0d0407c800b1e9a3d1c3cf8c1b19761ac464940f986563d7c7ab829d0db223e43bd812281a3015407d835d06ae02149b280231d6e3d847ac832b1eba086c320874701a2196c0c680f918fe1b6412f85fb171103e605e8055010a4d941ab835d1ec2008c75b80fb06563d6410d86411eba1d1c068853901d7059c90e810e81a3329c40482be80ab02f4011951d00aa3adc7a0924f1eb9015605e8055031a5474042810f0a52008c7598eb91d6a3ab432281a11d5d015605e80850046547496381fd00aa134406886bb00623acc75c8eb51d5a147c3cf869118f24f52068c02300623ada065c79f0a3e14a40538071255e54741058341036652c414e40bd823a008c00681350195021607d804b063a008c00680c509a201a405e8023001a49bc16281c3065634bc08e404b809601a407d832b007e0314268926f026e03e40758f611a5e3d7a025c069017a021428880a70b82149c32a80030ad249bc03080231d6a13440fb80131d7204ec75b80fb009619dc44f953d1d5a5474757834106b60d74326874729220a940688d6b1d4e1da4209931a82370dc41ff408580463ae401180851d5102360508144810b04dc0118eb5011a008c75b8069017a19dc042854d0155046619582790491045e28d8144821f2cec06240fd8caa00aa07dcf2100463aa409a8f2681ef137c61d40d1831a008c757810902ea193407b810e811b008c0068069017a06fc0468ea0814b029c29480fc811b008c0d281ad28423a8a023c2db0466011a011c23d014a04dc2898529088e5a4c011815d206a096c19d818d2596046c00892c701a60d04105808d09a252ac31c813d178e3b6426a8ee0811b4d0476994911da9008e0529693088e04dc20080fb01a21aec3c58401065e008c2a6808c81a308f478681d31e360ca42aa81cb029a05c40c682171dd1029611e8603031a029403880d0814b08f49928375104e0574301818d01e6046c05285150a52030c96383572e021a0c08b8f0d1e5621ec76a4117865239ba046cf45011a3cb2068c4e902fd02ae0468f2d01560cac1928eaf071a050a055c6bf0146023479680cb1e9a09047a5867725ea53344768edb2a1e1fa47a38eaf00d203e401f80ea811b3c840468eaf039a0ccc3c58116811b17542239693011a3c82034c0ab178a01a4018823d001901a62938659023214ec2688069178a0754068816b001a00b45e88215043105ae08c85270cb210d208ccbc50a260462055c16b00d22f141238031001a144c5e881c1015600b42ea820705e20864193832d01b905ae5e2825b023300c400640dd8b7605aa034c0dd178a01a416886bf065600fc11595b309be08c206ecbc500d2003405dc02d03d501a65e285c10cae00c4034800d2c3e14540f986050e52537c2938bd102321124143822d00264ce4316402b8a22149c2e0800301ba02ec2bf802b076a1e9a0c2c1f5040903ae35f960c810701dc041815102b24412041c0eb23650026129911104b23d6c13f9203255200248e08083202206bc94984e505a60772041c0092382061413f920304b23d6c95482ef04a6444401a852904b6085c91d809b22d20a4419081b106f60fb4154882925f6388c0c7400984fe480c12c8f5b25520bbc1299111006a)))) (q (q (ReplayFast.packedGroup 6 0x1940188dd71faa0c047fe807924d206d47c4402d800a46ac10b80311ff500a62888655000e001400d80291e3e14bc0fb80e9004e01a42e0813b01fa0184a0d8003004654741df804526720d741ad81ff2aee11441f44029800e001478f852f03ee03a42899693000201842e086550276209c07e941b002a008c00d951d077e0e5c1ae83e8804b0014032802502ca52449184025804a47a409691fc804b002ca4892330986486a00cc0050a2602e200ac00506b60d7cb5a4001800a01a400a802d110253c401280190abe00a401f8ffb01c2000201fd4f1007e012c2aa8042807f001401f8f888087002c0ba8151160900a600a802d003200a2016c00500d201ac0dc838d040500a603494f11f66012c014800a802b0064034804323660014016800500320054021855f1102038403a96490f2e13e49469407220901d67c48fc51ff602447cf4049a3660384801404380d2006402191ab002a01240bb804b00160384b248ffa809701940024049800a01a400c80151102010c8f7867d0abe45548d590fd034e0124025868317ad012e00280690032010c8d580150f2e0194025964901c2095a024cbc1268e2eea021c00500d2006400a88810f0601dc2dd8043218245dc33e80b4808700140348019002a220403b864b0092433c2aa8bc7008601d2024c00500d2006400a888100ee0924468889511aa23cc12e8049220501de3c184fd216644bc32581bf0cfa07ea03ac24f06ed0056002801900d606e4289806904060cec96580112b9a082c03f80150a5e03541a08065001601d403b8783083a1554a2090da80ff4a3488291f717e6457202ec64b019100560028069003201ac0dc851304060cec965801100ba14bc06a834100ca002c01c81a500ea005403bd28b244a051c8f74075800a134426b807f22c6479c55f921880bb46ac8bb91b3236238cc02e804880d701a4013820080bb4b3c4784019800a019400280510a5e0714002800b00a2144c013852f00d200640ac815700ba52ac2af8e3300d60e3485d80770d0619f403d8c4280d700140348e330abe430c005852f040642f41d1807700f62da202ec00b0032056403481572186009c00280690016020c31c815909fa055c2978539027a42fc26d85bb001600e43c18302803301ac0138069040605d42af80750c4e18940438019167e161c29c8b2c8033001c00280510a26188405286250abe0e3411c806902ea002c78f80270a5e182c02e833b02364b2c00880d5013e025424f84570a720f7409e84e126e2328459e8b2b163e238c00c4095800a03a472086c50dea1c0ca54405d800a001c028838d0a26009c297833b02364b2c00880d506b2027c011805d08ad021e0058b2f010e14e498e8b250b262cd2043cb0f00fe14e45924075800a157c028802700d2080c1c681750a2614bca55868300ea2cc45998077161e0e34034833b162a515c15186490c9a47fa03bc00522464b2203ac005047201a40ba8075000e001402885130abe23fc31480a5071a1a0c297833b013e0acc987859b168e1b345a04075800a001c0288513004e14bc99189070676202408d845680d7001402885130a5e02e2028c00500a201a40138201004a00f403b806a80a3001403a8069004e0804012803d00a2002ca5b86250abe4cfc5db859502b501d60028069004e0804012803d010e01d4028800b296e082c2af933f1772099c2d284fd1efe4d047da4087800a01de032817480eb01a40138201004a00f4035c55f267e2c12028c15902ae3dfa020c005007f019405e403d800a475c016c0650015009e002802d0a5e08d406b80270a6e07e2013c005000e08d42e6801d034601b4038852f014a0dc4013857f059100d607091c6805b4954002402980d22d348d74027800e042a006c33b04060fea003c0a7000b001c01382310052003406e8005018a0edc19a4029805208c2013c005005a03e4016802701a201dc0028145076e052a016c027000e08aa013c4df004d00a69928004804f001406280fa800f001c00684470009001e2ea80270052001c016924f059500b61038005135a282c035803d054d001e0148007001500a609280278062009c002803f018a153409a91d7073e13440058a0b020e0c1c32492dd037a383c02081de804f153409a810703861f940b24007800a111c075400581ba001401a8136800b0374013800500d2001c01680510052191c0fd83310cee19f408380951416052a014c11504da00a432480f6805b036c03a8783070a0454191816309be03140064027800e001401387830131009e0288069004e041c126867709e20cfa013c0270cee0492014c6770229009e02880270c96045419f84f10499009e02881fa800f0014034822305f60c4c33b87830c96001c07b8212800f06940e1802c800b00d4013817d000a001c00680870156144c056800b00525a4c3f380bb0662482c4a180df112e4bbc53e81d1018102eeb4987e70662250c44b92ef14fa049c14940ad80ee02fa055c051017d021e00380ad0019001e00280bf010e009c002830f05ea0bdc00382cf09ce00d42af82232db60472043c005004e00d40be81c9007e021c2db863b29aa398414688d1063e19c44018aeb0661021e09a8192800b00d40024051834a0724016d55f0019009e01a802d000b001405d8026805b067c10982070aaa) (q (ReplayFast.packedGroup 6 0x49aa010c00500ca002c013800f007a19743a5928b236218f43c180210f2e40d4070900080430014032800b09ba13a46a0401f9cfa39ac73c874b1d01003e002803d007e009c3d5852901d20084017869b003e1ba43798793004a00d4002852905d201940058049001d00d6002865d0a5203a434d8e8f006a010c7414025800a1cec0138529042e087c06b835d06ae1b640128ddd0656390a012c0052c8e007401f86f30a52087c06b80410b6a0d7439d83570db20d6c10b86f50dd20eac01382e900ca19041528539004a09a4091868111c624bc6f04025800a087c2948077001605e454a8283004a06940354041a282001200fc0050a5201dc074801b007e0efc013802f05d2008401e87ab00ca002c02086410092003c10b9647043e01e4252801d01ae0d6c1ab80630a7214dc03a85b5003e2a541418797008e06940378907124a0ae40958c6b09c23214643858b162501be005802500d70e14afa40258016022c0128b27165a185c585402582ae01ec61c9106803f0014294803f00ca002c01387ab007a008401782e900820124007821f2c8e007432084a500c614dc03a85b501ae0d5c1ad8341003e00441ed827d0586066c14f93770ef6138401c83030049018e002821f01620a243cb930b0549003e320865d00d61e7c0078063234a1d1c5a4406ba34e46348dc80a3046d018e320879f0d96003c56e858b23421e0c0f04049800a1904032800b048e056432e804909ca1d1c0318b490f3e49e409c90f9088e03847fb4049800a01940058159048e190402492772502487c2db851f0f3e1e0c35d80a314e6092c0904049800a190429482e900ca002c2b68861167201bc22381748083001429480e9005e1a6c010803d004e019400580410cba00d40ac864d0092010c3c180e1201a111c81a81750f2e2d1a021c0050c9a01940058159015e14a4074869b0e8e010c03580e10d22403c09c8447221d01ae0028065001602bc09c90f5088e03847f94049a53649d494e87470d22010e7268b428083001401780650016009c057803d0a52085c10f80d706820104802929b24ea4a74917832b11f501060028529043e035c1ab9647003a129401780650016009c0578021007a00fc3d580410a7214dc03a804305062a540cb879704420e146908c91080a33fa021c0050a5200fc10f9647003a14dc03a85d10a72035c1ab835b042e03a4017869b007a009c98583db04fa066c14f93772786238c04f4041800a087c05882890f2e4c2c0f740358cba46d48d191bf237a1e0c32387470d220152017c005004200f400d803f004e1eac294807701d20194b3f935d255e54741df835d06ae00cc2be802f284e020a010c005007a006c01f80270f5614a403b80e900ca0024010967f26ba4abca8e83bf06ba0d5c019857d005e190c31d91ba806700149ae801b0dde1bf438086970d8a487429a807c805f0014003865d00e214a426796652c4e4b5c33681670a6a1c043768b51014a089cb16808502ea0f6c01782a0804300140138009007a006c29480e900ca1a6c1748035004200cc123865d010e144ca404033800a0ba40198ff9042e46a2019c005001200cc10b821f202a035c1a08756806700242b6865d2376471431d878c8043001400d803d004e002401a8065001602740708033008246ec01091c48083001400d803d004e002401a8065001614a40708033043e035c1a0804300f21d5c0354033800a001c032800b006614a4074869b007a006c03b803f1cee49ec8d49283077e3974b238079094a026c00e8011003e43ec05881db152a02240e485392616055201ac00500ca002c9528e9d250a061c88b8079088e00d201ec005004e14a403b80e900ca002c925851101e603348e68049007a02440208035806a405a048c00500e2474c2674041800a009c00480f3249614a41748041010f3fe480a8fbd0ada1a448bd8d3a80830014013852905d2002428880cd0d72492c032800b013a01048e291a90ada1a4416c82fd1a7618348b5400f8f3e136c2b6800e80df404c07091c280c70164031403d809200fc01387ab000a14a40748511019a4734079802700ca002c04a864100de00f480984e10f3e021c17484e9050a3fd2043c00500ca0242037c095007a00143a380650016139432085110a52033435c80f3249601bc002879f00ca002cb67867725ee0c7c44c89010f9e232c14e86b704521f0a037c00500ca002c272808702b219dc97b80ef1132225c7c888f311921b3c037877b25590256002852901d2144406691cd01e6009c04f803d012a403a04fc00500ca002c8eb900c812b001428885290b8e03cc925802700ee019400584e5007a3edc35a80ef02223fcc7c6877b00e2078c8e884ce8093001429480e90a2203348e680f32496009c032800b0092026404a8ffd169a4a3a04cc00500ca002c94a8b4d200102560028065012a46bc7ff86450122043a04ac00500ca002c3a58b4d1f663fbc322809181964872024c00500ca01240054087818a3eea041c6410c8e46d203fc0c5200101de002806d045e034a03ac00703460dc4554406b800a009c0048065001600b49519115030e4a0a025c51f015250e2022c54d1ffd010e0048e771d32394474e81331d1500fe0028529069e08cc06b402d800a00b400d91af042e00fc0189000807f0014b3f8217004e) (ReplayFast.packedGroup 6 0x1fc7ea8fff2d9e0444194877b008613e2009c007000a0054288813b24de019427480230a52003c0fb811b2a3a0d5c01d800b007219542e080030ad203a400d8f1f28360efc00984d100c2000401680411f723eec7d686770222015c3bd8faf00870aec22b4041800a001c00580390caa144429481590c9a4c7c152854b021a05043ca8451011e466a016c005002a49bc2688001001e01940058fa9202e3ef480a8fdf1bc65b3c7c987a30652104c04d4015800a0004007806500160054016803b2a3a0d041ab835b0082010c7d48fbd29f2400a021c00500020054016803b2a3a0d041ab835b0082003c032800b0f06011c0218fa505be504c7ff4047800a000400a802d007654741a0835706b60104007806500163e9c7dd807328260262021c0050f0600de032803680830014032800b2012401c7eb8ffb0d76042497b81112d9e0ca4a48805111321dec7f28fc7108a05ba016c00500020194005802d20123fc435a9006805b0004014800f005a3ee48098fa51fea1aec0508116805b001400080290f0614a400a81f71e3e006c0078065001601046dd8f9d1f4e130c26e92670d221aec7cb889f27260bfc4778341005a5b0ca524041801601047dd824911a2225497b40418f0600de088800a80530014007806500163ea480b90152016174c7fc4015800a00040078065001600a404b802b006e00540208fa9202e02842df8a2e8083001428c8001001e0194005874b1f4e3eec0469008806f001400d852901d2003c03892af2a3a48b414a803f1d2259949588535006900ae00280650016002480790050f060442014d00d202640547d2900705be1aec28f8ab7241d00567ce8fb11fe23fdc0d686bb0a3e3884466920f1ff100367e48fcd02ca3f3c3a58fc280030014003852901d2003c0328513088e5a4c01480190066059400a94ab027a0b9c0158001001a080c341803f002202cc18692c7245a238c1ae811b006d00ae002800f0a52144ca55813d05ce00ccb4980e900ca195401f8683061a1d744714015800a001cb498165006614a400c84470a26003c032800b0a720054020833b06c20d5c02680c304064b1ca8e804300da0b9c02381b700560ad401f80cf0092170c2c18055009e1e1403d8b1b163a100c5914055a2fe47b4904920304d6099c02f860f1641012600380050a520ad429c8165001e019400580a503d232842a58925009245fc89b90d7102a480a024c04f0f0a0b34351807b169d00ae00380052a3a00aa020c005000e00cc294801900365a4c2238513001e4b2c00892c7245a0d7408d8041009a080c021812b008f0e3c0e39577007d010e00380050a5204342fa879500460292020c0050a52003c28992cb002248b4963844701d201944138001006a00fc7488262806f0ec49e38456806b0014b13866b0a2e0292006c447001e00349654029800a001cb4984470a2614a4074800f00ca002c00c8033006a00a40008203007e0ad4341840106760c3406792cb00224b1c916835d023600dc33c82ef18a630b46128b112446099407187fb10e100de002800f00ca002c86f923f2462462c02e913e8053001401a852900320694223800f00ca002c41380370052437c91f918b24260cbc0204029800a209c01a844700ca002c01490e1023e4362014c00500ca002c1778679104e00d4014918f02264602014c005001e111c01a8827006e019400580430136485402d822102ea00a2021c2ef0cf20204857817a806f13f48569143227e44e433c887a806b0014032800b0d7e0c94a5d800f006e13f401a8827088e452c85b916d0cfa21ea01bc005006a209c19286bf0066082c2948019034a019400580372d26111c00794bb064a0a44023881d00864454875867d0f0a057a021c0ed0086062c1f6822124ca383464f93e0808f23cc70686d0808703b4ab7881d108a58d41f693f124ca016c8cc4035800a00cc105852900320694b498447001e0194005800104060cec9658011258e0d049f38841108620ac44a881b25de04bc0218035220e46dc529929a806b00d4b22920f2229010e85b825d22c10106040837b100e21f4215403f875255ca01dc03b000900f6002806500162d3480486b51fe100b61b0802c80770d74a8e403581ce4a9a019c1cf000900be002806500162d3433b811103f63e42016c0050a5203a41ae829728da4b1a013c1051ff1008608883291fb9007e80781e72019003e002852900ca002c00d803d001e0084123821f2cfe00b406b8341003e4a6493980258d76137489e401f800a091c016967f042e009c032800b003e01e40129287244e3ff401d90fe804b009428c874b251648ac0b09000804b49ac7f79219007643c2010c005000e003c01e803f004e1eac294807701d20194005865d004201c4957951d06ba00cc2be84cf2cca589c96b81670a6a1bb40528227032a05cc00c80e120063ffc7fd8ffd01ca4002010c005004e00f432e800f0a5203a4032800b0d3600840049297253246cc94692730c7e16dc02c84dd0d222b449c64021800a14a4074869b004e00f432e800f00ca002c0109287235a4a44947926d0f06509c261869123e20154b4980e128f100860028027007a1974007803f0f5601940058021235e4a5494494270f3e1e0c6bc80e10f2e40d47ff4021804e00f432e800f007e1eac010927101ca))) (q (ReplayFast.packedGroup 5 0x340008097068201a4032800b0006005400892f71132224448080131fe64da480740118142404ca84900c801b00140008027003601a429480e900ca002c963951d01ae0074008806d0416005c01e803906be4b2c01a802d1e6e0bfc2498683001a355c00f832f02d2024c01f81a503ea00a401d87830c7a012c0179012807f0a2c22f85390cb6019c18082571a6500f6002852901ae54740008027003601a40748065094a09c479b8019006900e600292c700da14a406b800100d2009c007806500160d9418f802d0a26111cb49860304b6006401c8101034a14ec268803d2e02544420b81890d7e171491c403d800a01940059693088e00e4007809b030654441068188805b001400b951d00020194005803d0516069401f941502d200540028065001600040348785001200b435d94a5002623b201fc00500ca002c000951d00d214a406b820b005200ec3c180090b8a012ca0c403d800a0194005800100d200e432d8301005200ec3c18009005a0adcb678044807700f48034017800a14a406b951d258e000403480270f56006c0748065001609dc1378275003200d479b83e722460c04a23801700520b1c92e87af001100d60b68de8804f001429483c4804b00140348529001e019489184e9258e04fc01a80910149008e00386fd0df603d414d4015804e4052004d00f02224032001c005001e01940058f9d1f4e00947d24001800a000400780650016000c0048015004600b435d851f0f3e004c44892f71f723e9432280a105b900b6002800f00ca002c7d390131fee16fc97b85190555008e00a80090002003c7d490171f7a40547fc85bf041e03fc8014015800a002400180150a22006c000852901d2003c03892af2a3a48b414a803f06823a44958868b239a02942da80231f52405c05086bb0a3e575a011c007000a0054288852901d2000c0078071052a4abc00d803f245a3a4495891cd014a599429c875d26ba547424c803b00120ad400080230c8219147d94023800a5994288806501960a9404c85f311fd002600280030036000429480e9001e01940058ddd1f6e00240118071255e5474916803f09321d74a3c8ffd1d22056432680b72cc9008e00280010006403c806806500161ad47f94013800a003c032800b0026008c7ce874b1f4d008eb0595dd1fed004e8068fa52c163fd2001c007000a0054288801b000214a4074806500161954937813b1e3e07dc2e0941b09a21ae400183bf00260d6c182953f07b24b1c00e8011029204a4abb81310ef6355cb024013800a001c00a86550a2214a42e0800324de13440fb8001001e019400584e9007654741ab811b0026) (q (ReplayFast.packedGroup 3 0xc80b8fa920224054a5c92f6800700340008097068201a4007800300223e92001c005001a0d0400080650016001c00180090f061e141568feb03ea4022004c005000606940038001012e019400594bb0012004c0fa81ed20123e44271827a80070014003809700ca002c0019688802700dc0024009804204447f54003800a000400192af044a006c9108071001a0d5c1ae852901d20194005877b0f061e140048fd11fca3fac051851f018d0026002800f00ca4ddc22d83810706053c0298022800f001400380010036000c9108027001a0d5c0348529001e0194005800900561e14288865b0442046c0c24003800a) (ReplayFast.packedGroup 2 0x10062000c0028001001e01940058b4d23ae48a494b91af252a456408c9288800700142948001001e019428880c509a214ec09e810e8003001400085290006144c3018019006609cc11280250a75000e002800100d2003c032800b012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38783 : (runProg 6 (evenMask 217) (s38783,get4 s38783 0) p38783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h54 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u54 (R u37 (R u34 Z1911 34) 37) 54)
  have u40 := (R u104 Z2011 104)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R (R Z7020 u108 108) u119 119),(R u1 Z3 1)⟩,⟨Z719,Z4332,(R Z7557 u116 116),Z719⟩,⟨Z1500,Z5278,Z1500,Z1500⟩,⟨Z2377,Z6180,Z2377,Z2377⟩⟩,⟨⟨Z161,Z3613,(R Z7126 u119 119),Z161⟩,⟨Z822,Z4536,(R (R Z7792 u116 116) u119 119),Z822⟩,⟨(R u91 Z1592 91),Z5462,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2589 u116 116) u118 118),(R (R Z6648 u108 108) u119 119),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨Z478,Z3824,(R (R Z7274 u108 108) u116 116),Z478⟩,⟨Z1018,Z4732,Z1018,Z1018⟩,⟨(R u101 Z1895 101),Z5671,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2942 121),(R Z6786 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z621,Z4148,(R Z7412 u85 85),Z621⟩,⟨Z1344,Z5093,Z1344,Z1344⟩,⟨(R Z2221 u108 108),Z5860,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3170,Z6903,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3452,Z7042,(R u65 Z27 65)⟩,⟨Z753,Z4378,(R (R Z7603 u85 85) u119 119),Z753⟩,⟨Z1518,Z5346,Z1518,Z1518⟩,⟨Z2412,(R Z6341 u119 119),Z2412,Z2412⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,(R Z7166 u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨Z894,Z4584,(R (R Z7838 u116 116) u119 119),Z894⟩,⟨Z1644,Z5482,Z1644,Z1644⟩,⟨Z2650,Z6714,Z2650,Z2650⟩⟩,⟨⟨Z505,Z3868,(R Z7300 u108 108),Z505⟩,⟨Z1100,Z5004,Z1100,Z1100⟩,⟨(R u37 Z1973 37),Z5715,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2974 121),(R (R Z6811 u85 85) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z669,Z4186,Z7455,Z669⟩,⟨(R u27 Z1377 27),Z5137,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨Z3233,Z6926,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R Z7067 u128 128),(R u1 Z43 1)⟩,⟨Z774,Z4432,(R (R (R Z7632 u85 85) u119 119) u128 128),Z774⟩,⟨Z1537,Z5383,Z1537,Z1537⟩,⟨Z2441,(R Z6430 u85 85),Z2441,Z2441⟩⟩,⟨⟨Z300,Z3719,(R Z7195 u108 108),Z300⟩,⟨Z929,Z4628,Z929,Z929⟩,⟨(R Z1787 u33 33),Z5529,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u37 Z2714 37),Z6734,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z550 91),Z4056,(R (R Z7330 u85 85) u119 119),(R u91 Z550 91)⟩,⟨Z1148,Z5036,Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z5772,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6854 u119 119),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z685,Z4242,(R Z7482 u128 128),Z685⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨(R u101 Z2304 101),Z6046,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3285 u56 56),Z6948,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,Z7090,(R u1 Z103 1)⟩,⟨(R u8 Z792 8),Z4490,(R Z7725 u119 119),(R u8 Z792 8)⟩,⟨(R u27 Z1554 27),Z5428,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R Z6528 u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u8 Z364 8),Z3756,(R (R Z7225 u85 85) u119 119),(R u8 Z364 8)⟩,⟨(R u91 Z977 91),Z4672,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u34 Z1833 34),Z5596,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2832,(R Z6760 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z590,Z4104,(R Z7384 u116 116),Z590⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5073,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R Z2166 u108 108),Z5805,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z3106 57),(R (R Z6883 u119 119) u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z703,Z4286,(R Z7518 u116 116),Z703⟩,⟨(R u91 Z1427 91),Z5190,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,(R Z6088 u116 116),Z2341,Z2341⟩,⟨Z3372,Z6983,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R Z7025 u119 119),(R u1 Z9 1)⟩,⟨Z723,Z4344,(R (R Z7566 u119 119) u128 128),Z723⟩,⟨Z1504,Z5296,Z1504,Z1504⟩,⟨Z2381,Z6272,Z2381,Z2381⟩⟩,⟨⟨Z181,Z3617,(R Z7143 u119 119),Z181⟩,⟨(R Z828 u72 72),Z4548,(R (R Z7819 u108 108) u116 116),(R Z828 u72 72)⟩,⟨Z1606,Z5466,Z1606,Z1606⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z6668 u119 119),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩⟩,⟨⟨Z483,Z3835,(R Z7281 u119 119),Z483⟩,⟨Z1029,Z4923,Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z5682,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2946,(R Z6791 u119 119),Z2946,Z2946⟩⟩,⟨⟨Z634,Z4156,(R Z7418 u85 85),Z634⟩,⟨Z1351,Z5099,Z1351,Z1351⟩,⟨Z2226,Z5953,Z2226,Z2226⟩,⟨(R u54 Z3175 54),(R Z6910 u108 108),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7048,(R u65 Z31 65)⟩,⟨Z758,Z4392,(R (R (R Z7614 u85 85) u108 108) u116 116),Z758⟩,⟨Z1524,Z5360,Z1524,Z1524⟩,⟨Z2421,Z6366,Z2421,Z2421⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3661,Z7173,(R u101 (R u65 Z238 65) 101)⟩,⟨Z904,Z4594,(R (R Z7845 u116 116) u128 128),Z904⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5492,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2657,(R Z6718 u85 85),Z2657,Z2657⟩⟩,⟨⟨Z509,Z3876,(R Z7306 u128 128),Z509⟩,⟨(R u54 Z1104 54),Z5015,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5735,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2978 121),(R (R Z6816 u85 85) u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z673,Z4198,(R Z7460 u128 128),Z673⟩,⟨(R u91 Z1381 91),Z5149,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2243,(R Z6021 u119 119),Z2243,Z2243⟩,⟨(R Z3260 u128 128),(R Z6931 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,Z7073,(R u65 Z63 65)⟩,⟨Z778,Z4446,(R Z7701 u116 116),Z778⟩,⟨Z1541,Z5397,Z1541,Z1541⟩,⟨Z2448,(R (R Z6441 u85 85) u119 119),Z2448,Z2448⟩⟩,⟨⟨(R u8 Z309 8),Z3727,(R Z7201 u128 128),(R u8 Z309 8)⟩,⟨Z933,Z4644,Z933,Z933⟩,⟨Z1812,Z5550,Z1812,Z1812⟩,⟨(R u54 Z2760 54),(R Z6741 u108 108),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨(R u91 Z558 91),Z4068,Z7348,(R u91 Z558 91)⟩,⟨(R Z1169 u24 24),Z5041,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2112,Z5777,Z2112,Z2112⟩,⟨Z3072,(R (R Z6865 u108 108) u116 116),Z3072,Z3072⟩⟩,⟨⟨Z689,Z4250,(R Z7490 u85 85),Z689⟩,⟨(R u27 Z1398 27),Z5172,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),Z6058,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3321,Z6954,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R Z7096 u85 85),(R u65 Z117 65)⟩,⟨Z796,Z4506,(R (R Z7732 u119 119) u128 128),Z796⟩,⟨(R u27 Z1564 27),Z5440,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2523 121),(R Z6532 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z406,Z3794,Z7243,Z406⟩,⟨Z985,Z4684,Z985,Z985⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5616,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u121 Z2930 121),Z6765,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z596,Z4122,(R Z7391 u128 128),Z596⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5079,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,Z5822,Z2170,Z2170⟩,⟨(R u121 Z3136 121),Z6887,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z707,Z4302,Z7533,Z707⟩,⟨Z1446,Z5212,Z1446,Z1446⟩,⟨(R Z2350 u38 38),(R Z6096 u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3378,(R Z6988 u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3436,(R Z7030 u128 128),(R u65 Z19 65)⟩,⟨Z729,Z4360,(R Z7583 u85 85),Z729⟩,⟨Z1509,Z5320,Z1509,Z1509⟩,⟨Z2389,(R Z6288 u119 119),Z2389,Z2389⟩⟩,⟨⟨(R Z188 u72 72),Z3632,(R (R Z7154 u108 108) u116 116),(R Z188 u72 72)⟩,⟨(R u1 Z836 1),Z4560,(R (R Z7825 u108 108) u119 119),(R u1 Z836 1)⟩,⟨Z1629,Z5471,Z1629,Z1629⟩,⟨Z2600,(R (R Z6693 u116 116) u119 119),Z2600,Z2600⟩⟩,⟨⟨Z491,Z3858,(R Z7286 u128 128),Z491⟩,⟨Z1047,Z4946,Z1047,Z1047⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5691,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u57 Z2950 57),(R Z6799 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z643,Z4164,Z7435,Z643⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨Z2230,Z5957,Z2230,Z2230⟩,⟨Z3203,(R Z6915 u119 119),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7053,Z35⟩,⟨Z763,Z4400,(R (R Z7619 u85 85) u116 116),Z763⟩,⟨Z1528,Z5372,Z1528,Z1528⟩,⟨Z2431,(R Z6386 u116 116),Z2431,Z2431⟩⟩,⟨⟨(R Z272 u38 38),Z3668,Z7179,(R Z272 u38 38)⟩,⟨Z909,Z4604,Z909,Z909⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5497,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨Z2667,Z6725,Z2667,Z2667⟩⟩,⟨⟨(R u27 Z515 27),Z3882,Z7314,(R u27 Z515 27)⟩,⟨(R u54 Z1114 54),Z5022,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5744,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2982 121),Z6834,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z677,Z4212,(R (R Z7472 u108 108) u119 119),Z677⟩,⟨(R u91 Z1385 91),Z5154,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨Z3268,Z6937,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,(R Z7078 u116 116),(R u65 Z69 65)⟩,⟨Z783,Z4468,(R (R Z7714 u108 108) u116 116),Z783⟩,⟨Z1545,Z5406,Z1545,Z1545⟩,⟨(R Z2460 u40 40),(R (R Z6448 u85 85) u128 128),(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨(R Z347 u72 72),Z3745,Z7209,(R Z347 u72 72)⟩,⟨(R u27 Z941 27),Z4653,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,Z5569,Z1818,Z1818⟩,⟨(R (R u54 (R Z2776 u38 38) 54) u56 56),Z6749,(R (R u54 (R Z2776 u38 38) 54) u56 56),(R (R u54 (R Z2776 u38 38) 54) u56 56)⟩⟩,⟨⟨Z576,Z4080,(R Z7366 u116 116),Z576⟩,⟨(R (R Z1200 u85 85) u119 119),Z5054,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u34 Z2132 34),Z5787,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z3076,(R Z6870 u116 116),Z3076,Z3076⟩⟩,⟨⟨Z694,Z4264,(R Z7496 u85 85),Z694⟩,⟨(R u27 Z1402 27),Z5177,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),(R Z6073 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3327,(R Z6960 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R (R Z7103 u85 85) u116 116),(R u65 Z127 65)⟩,⟨Z806,Z4516,(R (R Z7780 u108 108) u119 119),Z806⟩,⟨(R u27 Z1571 27),Z5444,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,(R Z6593 u119 119),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R Z7258 u108 108),(R u65 Z437 65)⟩,⟨Z1009,Z4692,Z1009,Z1009⟩,⟨(R u37 Z1885 37),Z5641,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),(R Z6772 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z608,Z4130,(R Z7398 u85 85),Z608⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5083,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2193,Z5844,Z2193,Z2193⟩,⟨(R u121 Z3143 121),(R Z6894 u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z711,Z4312,(R Z7547 u108 108),Z711⟩,⟨Z1470,Z5219,Z1470,Z1470⟩,⟨(R Z2355 u38 38),Z6103,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3388,Z7003,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,Z7037,(R u65 Z23 65)⟩,⟨Z739,Z4368,(R (R Z7598 u85 85) u108 108),Z739⟩,⟨Z1513,Z5325,Z1513,Z1513⟩,⟨Z2403,Z6308,Z2403,Z2403⟩⟩,⟨⟨(R Z193 u72 72),Z3639,(R Z7161 u119 119),(R Z193 u72 72)⟩,⟨(R u65 Z872 65),Z4572,(R (R (R Z7832 u108 108) u119 119) u128 128),(R u65 Z872 65)⟩,⟨(R u88 Z1634 88),Z5476,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2644 u116 116),(R (R Z6700 u116 116) u128 128),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z499,Z3862,Z7293,Z499⟩,⟨Z1066,Z4963,Z1066,Z1066⟩,⟨(R u37 Z1969 37),Z5697,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2954 57),(R Z6804 u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z660,Z4178,(R Z7440 u116 116),Z660⟩,⟨(R u27 Z1363 27),Z5131,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2234,Z5974,Z2234,Z2234⟩,⟨(R Z3209 u118 118),(R Z6919 u85 85),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3512,(R Z7061 u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨Z770,Z4416,(R (R Z7625 u85 85) u119 119),Z770⟩,⟨Z1533,Z5379,Z1533,Z1533⟩,⟨Z2435,(R Z6398 u128 128),Z2435,Z2435⟩⟩,⟨⟨(R Z295 u72 72),Z3707,(R Z7187 u128 128),(R Z295 u72 72)⟩,⟨Z920,Z4616,Z920,Z920⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5506,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2700,(R Z6730 u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z541 91),Z3891,(R Z7321 u85 85),(R u91 Z541 91)⟩,⟨(R u88 Z1133 88),Z5029,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5761,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6849 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z681,Z4226,(R Z7477 u119 119),Z681⟩,⟨(R u91 Z1390 91),Z5158,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),Z6038,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3276,(R Z6942 u116 116),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,Z7084,(R u1 Z92 1)⟩,⟨Z787,Z4480,(R Z7719 u116 116),Z787⟩,⟨Z1549,Z5411,Z1549,Z1549⟩,⟨(R u104 Z2470 104),(R Z6518 u116 116),(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨Z352,Z3750,(R Z7216 u85 85),Z352⟩,⟨(R u91 Z967 91),Z4666,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1826,Z5575,Z1826,Z1826⟩,⟨Z2824,Z6755,Z2824,Z2824⟩⟩,⟨⟨Z583,Z4092,(R (R Z7379 u108 108) u116 116),Z583⟩,⟨(R u88 Z1232 88),Z5066,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2150,Z5796,Z2150,Z2150⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6876 u119 119),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z699,Z4274,Z7513,Z699⟩,⟨(R u91 Z1422 91),Z5182,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2333,Z6080,Z2333,Z2333⟩,⟨Z3352,(R Z6966 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3599,(R Z7121 u108 108),(R u8 Z146 8)⟩,⟨Z813,Z4526,(R Z7785 u119 119),Z813⟩,⟨(R u91 Z1585 91),Z5452,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u54 Z2554 54),(R Z6636 u108 108),(R u54 Z2554 54),(R u54 Z2554 54)⟩⟩,⟨⟨Z462,Z3820,(R Z7263 u119 119),Z462⟩,⟨Z1013,Z4724,Z1013,Z1013⟩,⟨(R u101 Z1891 101),Z5664,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2938 121),Z6779,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4140,Z7405,(R Z615 u108 108)⟩,⟨Z1307,Z5088,Z1307,Z1307⟩,⟨Z2214,Z5852,Z2214,Z2214⟩,⟨Z3155,(R Z6899 u119 119),Z3155,Z3155⟩⟩,⟨⟨Z715,Z4322,Z7552,Z715⟩,⟨(R Z1495 u85 85),Z5253,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2368,(R Z6143 u108 108),Z2368,Z2368⟩,⟨Z3394,(R Z7008 u128 128),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R (R Z7021 u108 108) u128 128),(R u1 Z5 1)⟩,⟨Z720,Z4334,(R Z7560 u128 128),Z720⟩,⟨Z1501,Z5279,Z1501,Z1501⟩,⟨Z2378,(R Z6225 u119 119),Z2378,Z2378⟩⟩,⟨⟨Z165,Z3614,(R Z7127 u128 128),Z165⟩,⟨(R Z824 u72 72),Z4542,(R (R Z7793 u116 116) u128 128),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),Z5463,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R (R Z2590 u98 98) u116 116) u118 118),Z6656,(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118)⟩⟩,⟨⟨Z480,Z3825,(R (R Z7276 u108 108) u119 119),Z480⟩,⟨(R u88 Z1021 88),Z4911,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1896 101),Z5674,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2943 121),Z6787,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z624,Z4150,(R Z7414 u85 85),Z624⟩,⟨Z1345,Z5095,Z1345,Z1345⟩,⟨Z2222,Z5861,Z2222,Z2222⟩,⟨(R u54 Z3172 54),(R Z6904 u85 85),(R u54 Z3172 54),(R u54 Z3172 54)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7044,(R u65 Z28 65)⟩,⟨Z754,Z4380,(R (R Z7604 u85 85) u128 128),Z754⟩,⟨Z1519,Z5353,Z1519,Z1519⟩,⟨Z2414,(R Z6342 u119 119),Z2414,Z2414⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3647,(R (R Z7168 u116 116) u119 119),(R u37 (R u1 Z213 1) 37)⟩,⟨Z896,Z4586,(R (R Z7839 u116 116) u128 128),Z896⟩,⟨(R u88 Z1646 88),Z5487,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2651,Z6715,Z2651,Z2651⟩⟩,⟨⟨Z506,Z3873,Z7301,Z506⟩,⟨Z1101,Z5010,Z1101,Z1101⟩,⟨(R u37 Z1974 37),Z5716,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2975 121),(R Z6812 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z670,Z4188,Z7456,Z670⟩,⟨(R u91 Z1378 91),Z5139,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,(R Z6002 u108 108),Z2240,Z2240⟩,⟨Z3234,Z6927,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3522,Z7068,(R u34 (R u1 Z44 1) 34)⟩,⟨Z775,Z4436,(R Z7698 u108 108),Z775⟩,⟨Z1538,Z5384,Z1538,Z1538⟩,⟨Z2442,(R Z6432 u85 85),Z2442,Z2442⟩⟩,⟨⟨(R u8 Z305 8),Z3722,Z7196,(R u8 Z305 8)⟩,⟨Z930,Z4632,Z930,Z930⟩,⟨(R Z1788 u33 33),Z5536,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u37 Z2716 37),(R Z6735 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z554 91),Z4058,(R (R Z7331 u85 85) u128 128),(R u91 Z554 91)⟩,⟨Z1160,Z5037,Z1160,Z1160⟩,⟨(R u121 Z2096 121),Z5773,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3052,(R Z6855 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z686,Z4244,(R (R Z7484 u116 116) u119 119),Z686⟩,⟨(R u27 Z1395 27),Z5165,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),Z6048,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3289 u56 56),Z6950,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R Z7091 u116 116),(R u1 Z104 1)⟩,⟨Z793,Z4492,(R Z7726 u128 128),Z793⟩,⟨(R u27 Z1558 27),Z5431,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2499 57),(R Z6529 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z3758,(R (R Z7226 u85 85) u128 128),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨(R u91 Z979 91),Z4674,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u34 Z1834 34),Z5601,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u57 Z2915 57),(R Z6762 u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z591,Z4112,(R Z7386 u119 119),Z591⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5074,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5809,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z3112 57),Z6884,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z704,Z4288,(R Z7520 u119 119),Z704⟩,⟨(R u91 Z1428 91),Z5191,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,(R Z6093 u119 119),Z2342,Z2342⟩,⟨Z3373,(R Z6985 u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3432,(R Z7026 u128 128),(R u1 Z10 1)⟩,⟨Z724,Z4346,(R Z7579 u85 85),Z724⟩,⟨Z1505,Z5300,Z1505,Z1505⟩,⟨Z2382,(R Z6280 u116 116),Z2382,Z2382⟩⟩,⟨⟨Z182,Z3618,(R Z7144 u128 128),Z182⟩,⟨(R Z829 u72 72),Z4550,(R (R Z7821 u108 108) u119 119),(R Z829 u72 72)⟩,⟨Z1622,Z5467,Z1622,Z1622⟩,⟨Z2594,(R Z6672 u128 128),Z2594,Z2594⟩⟩,⟨⟨Z484,Z3840,(R Z7282 u128 128),Z484⟩,⟨(R u88 Z1032 88),Z4927,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1901 101),Z5687,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2947 57),(R Z6792 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z639,Z4158,(R (R Z7419 u85 85) u116 116),Z639⟩,⟨Z1352,Z5100,Z1352,Z1352⟩,⟨Z2227,Z5954,Z2227,Z2227⟩,⟨(R u54 Z3178 54),Z6911,(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7049 u116 116),(R u65 Z32 65)⟩,⟨Z759,Z4394,(R (R (R Z7616 u85 85) u108 108) u119 119),Z759⟩,⟨Z1525,Z5361,Z1525,Z1525⟩,⟨Z2427,(R Z6374 u108 108),Z2427,Z2427⟩⟩,⟨⟨Z247,Z3663,Z7174,Z247⟩,⟨Z905,Z4596,(R (R Z7848 u119 119) u128 128),Z905⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5493,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2661,Z6720,Z2661,Z2661⟩⟩,⟨⟨Z510,Z3878,(R Z7307 u85 85),Z510⟩,⟨(R u54 Z1105 54),Z5018,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R u101 Z1995 101),Z5736,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2979 121),(R (R Z6817 u85 85) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z674,Z4200,(R Z7468 u108 108),Z674⟩,⟨(R u91 Z1382 91),Z5150,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2244,(R Z6022 u119 119),Z2244,Z2244⟩,⟨(R (R Z3262 u119 119) u128 128),Z6932,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R Z7075 u108 108),(R u65 Z64 65)⟩,⟨(R u8 Z779 8),Z4448,(R Z7704 u128 128),(R u8 Z779 8)⟩,⟨Z1542,Z5401,Z1542,Z1542⟩,⟨Z2451,(R (R Z6442 u85 85) u119 119),Z2451,Z2451⟩⟩,⟨⟨(R u8 Z310 8),Z3729,Z7204,(R u8 Z310 8)⟩,⟨Z934,Z4648,Z934,Z934⟩,⟨Z1813,Z5554,Z1813,Z1813⟩,⟨(R u54 Z2762 54),Z6742,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z565,Z4072,(R Z7349 u116 116),Z565⟩,⟨(R Z1170 u24 24),Z5044,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2117,Z5778,Z2117,Z2117⟩,⟨Z3073,(R (R Z6867 u108 108) u119 119),Z3073,Z3073⟩⟩,⟨⟨Z690,Z4252,(R Z7492 u85 85),Z690⟩,⟨(R u27 Z1399 27),Z5173,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),Z6060,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3322,(R Z6955 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R Z7098 u85 85),(R u65 Z118 65)⟩,⟨(R u8 Z797 8),Z4508,(R Z7776 u108 108),(R u8 Z797 8)⟩,⟨(R u27 Z1565 27),Z5441,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),(R Z6576 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R Z7244 u116 116),(R u1 Z408 1)⟩,⟨Z989,Z4686,Z989,Z989⟩,⟨(R u37 Z1879 37),Z5632,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2931 121),(R Z6766 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z602,Z4124,(R (R Z7393 u116 116) u119 119),Z602⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5080,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2171,Z5840,Z2171,Z2171⟩,⟨(R u121 Z3137 121),(R Z6888 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z708,Z4304,(R Z7535 u116 116),Z708⟩,⟨Z1447,Z5214,Z1447,Z1447⟩,⟨(R Z2351 u38 38),(R Z6098 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3380,(R Z6990 u119 119),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R (R Z7032 u116 116) u119 119),(R u65 Z20 65)⟩,⟨Z733,Z4362,(R (R Z7584 u85 85) u116 116),Z733⟩,⟨Z1510,Z5321,Z1510,Z1510⟩,⟨Z2392,Z6296,Z2392,Z2392⟩⟩,⟨⟨(R Z189 u72 72),Z3633,(R (R Z7156 u108 108) u119 119),(R Z189 u72 72)⟩,⟨(R u1 Z842 1),Z4564,(R (R Z7826 u108 108) u128 128),(R u1 Z842 1)⟩,⟨(R Z1630 u24 24),Z5472,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2601,(R (R Z6694 u116 116) u119 119),Z2601,Z2601⟩⟩,⟨⟨Z495,Z3859,(R (R Z7288 u116 116) u119 119),Z495⟩,⟨Z1051,Z4956,Z1051,Z1051⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5693,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2951 57),Z6800,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z647,Z4166,(R Z7437 u108 108),Z647⟩,⟨Z1356,Z5112,Z1356,Z1356⟩,⟨Z2231,Z5959,Z2231,Z2231⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z6916 u128 128),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,Z7054,(R u1 Z36 1)⟩,⟨Z764,Z4410,(R (R Z7621 u85 85) u119 119),Z764⟩,⟨Z1530,Z5373,Z1530,Z1530⟩,⟨Z2432,(R Z6388 u116 116),Z2432,Z2432⟩⟩,⟨⟨Z290,Z3670,(R Z7181 u108 108),Z290⟩,⟨Z911,Z4610,Z911,Z911⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z5498,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R Z2668 u56 56),Z6726,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3886,(R Z7316 u116 116),(R u27 Z518 27)⟩,⟨(R u54 Z1115 54),Z5023,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5755,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6835 u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z678,Z4216,(R (R Z7473 u108 108) u128 128),Z678⟩,⟨(R u91 Z1387 91),Z5155,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2249,Z6031,Z2249,Z2249⟩,⟨Z3270,(R Z6939 u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3563,(R Z7080 u119 119),(R Z87 u98 98)⟩,⟨Z784,Z4470,(R (R Z7716 u108 108) u119 119),Z784⟩,⟨Z1546,Z5407,Z1546,Z1546⟩,⟨(R Z2461 u40 40),(R Z6508 u108 108),(R Z2461 u40 40),(R Z2461 u40 40)⟩⟩,⟨⟨(R Z348 u72 72),Z3746,(R Z7211 u116 116),(R Z348 u72 72)⟩,⟨(R u27 Z945 27),Z4656,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u34 Z1820 34),Z5571,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R u54 (R Z2777 u38 38) 54) u56 56),Z6750,(R (R u54 (R Z2777 u38 38) 54) u56 56),(R (R u54 (R Z2777 u38 38) 54) u56 56)⟩⟩,⟨⟨Z578,Z4082,(R Z7369 u128 128),Z578⟩,⟨(R u88 Z1228 88),Z5057,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u34 Z2134 34),Z5788,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨Z3077,(R Z6872 u119 119),Z3077,Z3077⟩⟩,⟨⟨Z695,Z4266,(R (R Z7497 u85 85) u116 116),Z695⟩,⟨(R u27 Z1403 27),Z5178,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2325,(R Z6074 u108 108),Z2325,Z2325⟩,⟨Z3337,(R Z6962 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R (R Z7105 u85 85) u119 119),(R u65 Z129 65)⟩,⟨Z807,Z4518,(R (R Z7781 u108 108) u128 128),Z807⟩,⟨(R u27 Z1572 27),Z5445,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u34 Z2544 34),(R Z6594 u119 119),(R u34 Z2544 34),(R u34 Z2544 34)⟩⟩,⟨⟨(R u65 Z443 65),Z3816,Z7259,(R u65 Z443 65)⟩,⟨(R Z1010 u24 24),Z4700,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5642,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2935 121),Z6773,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z612,Z4132,Z7400,Z612⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5085,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2194,Z5845,Z2194,Z2194⟩,⟨(R u121 Z3144 121),Z6895,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z712,Z4314,(R (R Z7548 u108 108) u116 116),Z712⟩,⟨Z1476,Z5221,Z1476,Z1476⟩,⟨Z2361,Z6116,Z2361,Z2361⟩,⟨Z3390,Z7004,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3446,Z7038,(R u65 Z24 65)⟩,⟨Z749,Z4372,(R Z7599 u85 85),Z749⟩,⟨Z1514,Z5326,Z1514,Z1514⟩,⟨Z2404,Z6328,Z2404,Z2404⟩⟩,⟨⟨Z194,Z3641,(R Z7162 u128 128),Z194⟩,⟨(R Z878 u85 85),Z4578,(R Z7833 u116 116),(R Z878 u85 85)⟩,⟨Z1635,Z5478,Z1635,Z1635⟩,⟨(R (R Z2645 u116 116) u119 119),(R (R Z6710 u119 119) u128 128),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨Z501,Z3863,(R Z7294 u85 85),Z501⟩,⟨Z1067,Z4989,Z1067,Z1067⟩,⟨(R u37 Z1970 37),Z5699,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2955 57),(R Z6805 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z665,Z4180,(R Z7442 u119 119),Z665⟩,⟨(R u27 Z1364 27),Z5132,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2235,(R Z5978 u85 85),Z2235,Z2235⟩,⟨(R (R Z3210 u118 118) u128 128),Z6921,(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3515,Z7062,(R u1 Z40 1)⟩,⟨Z771,Z4420,(R (R Z7626 u85 85) u128 128),Z771⟩,⟨Z1534,Z5380,Z1534,Z1534⟩,⟨Z2436,(R Z6406 u85 85),Z2436,Z2436⟩⟩,⟨⟨(R Z296 u72 72),Z3713,Z7188,(R Z296 u72 72)⟩,⟨Z923,Z4620,Z923,Z923⟩,⟨Z1765,Z5507,Z1765,Z1765⟩,⟨(R u54 (R u37 Z2703 37) 54),Z6731,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R u91 Z544 91),Z4050,(R Z7323 u85 85),(R u91 Z544 91)⟩,⟨(R u88 Z1135 88),Z5033,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5763,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6850,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z682,Z4228,(R Z7478 u128 128),Z682⟩,⟨(R u91 Z1391 91),Z5159,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z6040,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3277,(R Z6944 u119 119),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,Z7086,(R u1 Z99 1)⟩,⟨(R u8 Z788 8),Z4484,(R Z7721 u119 119),(R u8 Z788 8)⟩,⟨Z1550,Z5415,Z1550,Z1550⟩,⟨(R u104 Z2476 104),(R Z6520 u116 116),(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R u8 Z354 8),Z3752,(R (R Z7220 u85 85) u108 108),(R u8 Z354 8)⟩,⟨(R u91 Z970 91),Z4668,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1827,Z5576,Z1827,Z1827⟩,⟨(R Z2827 u56 56),(R Z6757 u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z586,Z4096,(R (R Z7381 u108 108) u119 119),Z586⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5067,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2162,Z5799,Z2162,Z2162⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z6877 u128 128),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z700,Z4276,(R Z7515 u108 108),Z700⟩,⟨(R u91 Z1423 91),Z5184,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2335,Z6082,Z2335,Z2335⟩,⟨Z3355,(R (R Z6967 u85 85) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3602,Z7122,(R u8 Z158 8)⟩,⟨Z815,Z4528,(R Z7786 u128 128),Z815⟩,⟨(R u91 Z1586 91),Z5457,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u34 Z2557 34),(R (R Z6638 u108 108) u116 116),(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨Z471,Z3821,(R Z7264 u128 128),Z471⟩,⟨(R Z1014 u24 24),Z4726,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1892 101),Z5667,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2939 121),(R Z6780 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4142,(R Z7407 u116 116),(R Z616 u108 108)⟩,⟨Z1324,Z5090,Z1324,Z1324⟩,⟨(R Z2217 u108 108),Z5854,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3158,(R Z6900 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z716,Z4324,(R Z7553 u116 116),Z716⟩,⟨Z1496,Z5269,Z1496,Z1496⟩,⟨Z2371,(R Z6154 u116 116),Z2371,Z2371⟩,⟨Z3395,(R Z7016 u108 108),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,Z7022,(R u1 Z6 1)⟩,⟨Z721,Z4336,(R (R Z7562 u116 116) u119 119),Z721⟩,⟨Z1502,Z5287,Z1502,Z1502⟩,⟨Z2379,Z6252,Z2379,Z2379⟩⟩,⟨⟨Z175,Z3615,(R Z7138 u108 108),Z175⟩,⟨(R Z825 u72 72),Z4544,(R (R Z7796 u119 119) u128 128),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),Z5464,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6660 u116 116),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨Z481,Z3830,(R (R Z7277 u108 108) u128 128),Z481⟩,⟨(R u88 Z1026 88),Z4912,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1897 101),Z5675,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2944 121),Z6788,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z628,Z4152,(R (R Z7416 u85 85) u108 108),Z628⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨Z2224,Z5862,Z2224,Z2224⟩,⟨(R u54 Z3173 54),Z6906,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R Z7046 u108 108),(R u65 Z29 65)⟩,⟨Z755,Z4384,(R (R Z7612 u85 85) u108 108),Z755⟩,⟨Z1520,Z5357,Z1520,Z1520⟩,⟨Z2415,(R Z6344 u119 119),Z2415,Z2415⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3649,(R (R Z7169 u116 116) u128 128),(R u101 (R u65 Z227 65) 101)⟩,⟨Z898,Z4588,(R (R Z7842 u119 119) u128 128),Z898⟩,⟨(R u88 Z1649 88),Z5488,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2655,Z6716,Z2655,Z2655⟩⟩,⟨⟨Z507,Z3874,(R Z7303 u116 116),Z507⟩,⟨(R u54 Z1102 54),Z5012,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5719,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2976 121),(R Z6813 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z671,Z4192,(R Z7457 u116 116),Z671⟩,⟨(R u91 Z1379 91),Z5142,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,(R Z6014 u116 116),Z2241,Z2241⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6928 u116 116),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3524,(R Z7069 u85 85),(R u34 (R u1 Z45 1) 34)⟩,⟨Z776,Z4440,Z7699,Z776⟩,⟨Z1539,Z5388,Z1539,Z1539⟩,⟨Z2445,(R (R Z6434 u85 85) u116 116),Z2445,Z2445⟩⟩,⟨⟨(R u8 Z306 8),Z3724,(R Z7198 u116 116),(R u8 Z306 8)⟩,⟨Z931,Z4638,Z931,Z931⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨(R (R (R Z2748 u85 85) u118 118) u119 119),Z6737,(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R (R Z2748 u85 85) u118 118) u119 119)⟩⟩,⟨⟨(R u91 Z555 91),Z4062,(R Z7346 u108 108),(R u91 Z555 91)⟩,⟨Z1164,Z5039,Z1164,Z1164⟩,⟨(R u121 Z2102 121),Z5774,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3066,(R Z6863 u108 108),Z3066,Z3066⟩⟩,⟨⟨Z687,Z4246,(R (R Z7485 u116 116) u128 128),Z687⟩,⟨(R u27 Z1396 27),Z5167,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),(R Z6050 u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3290 u56 56),(R Z6952 u108 108),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3577,(R Z7093 u119 119),(R u65 Z115 65)⟩,⟨(R u8 Z794 8),Z4502,(R (R Z7728 u116 116) u119 119),(R u8 Z794 8)⟩,⟨(R u27 Z1559 27),Z5432,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R Z6530 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z3762,(R Z7241 u108 108),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨(R u91 Z980 91),Z4676,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1838,Z5606,Z1838,Z1838⟩,⟨(R u57 Z2918 57),(R Z6763 u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z592,Z4116,(R Z7387 u128 128),Z592⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5076,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z2168 u98 98),Z5818,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z3118 57),Z6885,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z705,Z4290,(R Z7521 u128 128),Z705⟩,⟨(R u91 Z1429 91),Z5200,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,(R Z6094 u119 119),Z2345,Z2345⟩,⟨Z3375,Z6986,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3433,(R Z7027 u116 116),(R u1 Z15 1)⟩,⟨Z726,Z4348,(R (R Z7581 u85 85) u108 108),Z726⟩,⟨Z1507,Z5301,Z1507,Z1507⟩,⟨Z2385,(R Z6285 u119 119),Z2385,Z2385⟩⟩,⟨⟨Z183,Z3619,(R Z7152 u108 108),Z183⟩,⟨Z830,Z4552,(R (R Z7822 u108 108) u128 128),Z830⟩,⟨(R Z1627 u24 24),Z5468,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2595,(R Z6674 u116 116),Z2595,Z2595⟩⟩,⟨⟨Z485,Z3841,(R Z7283 u116 116),Z485⟩,⟨(R Z1039 u116 116),Z4931,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1902 101),Z5688,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2948 57),(R Z6793 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z640,Z4160,(R (R Z7421 u85 85) u119 119),Z640⟩,⟨Z1353,Z5106,Z1353,Z1353⟩,⟨Z2228,Z5955,Z2228,Z2228⟩,⟨Z3181,Z6912,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3493,(R Z7051 u119 119),(R u65 Z33 65)⟩,⟨Z760,Z4396,(R (R (R Z7617 u85 85) u108 108) u128 128),Z760⟩,⟨Z1526,Z5367,Z1526,Z1526⟩,⟨Z2429,Z6378,Z2429,Z2429⟩⟩,⟨⟨(R u8 Z259 8),Z3665,(R Z7175 u85 85),(R u8 Z259 8)⟩,⟨Z906,Z4598,(R (R (R Z7851 u116 116) u119 119) u128 128),Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5494,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2662,Z6722,Z2662,Z2662⟩⟩,⟨⟨Z511,Z3880,Z7309,Z511⟩,⟨Z1112,Z5020,Z1112,Z1112⟩,⟨(R u101 Z1997 101),Z5737,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2980 121),(R Z6832 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z675,Z4206,(R Z7469 u108 108),Z675⟩,⟨(R u91 Z1383 91),Z5151,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2245,(R Z6026 u128 128),Z2245,Z2245⟩,⟨Z3265,(R Z6933 u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,Z7076,(R u65 Z66 65)⟩,⟨Z780,Z4460,(R Z7712 u108 108),Z780⟩,⟨Z1543,Z5403,Z1543,Z1543⟩,⟨Z2454,(R (R Z6444 u85 85) u119 119),Z2454,Z2454⟩⟩,⟨⟨Z326,Z3742,Z7206,Z326⟩,⟨Z935,Z4650,Z935,Z935⟩,⟨Z1814,Z5556,Z1814,Z1814⟩,⟨(R u54 Z2771 54),(R Z6744 u116 116),(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z567,Z4074,(R Z7351 u119 119),Z567⟩,⟨(R u88 Z1180 88),Z5045,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u34 Z2128 34),Z5780,(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨Z3074,(R (R Z6868 u108 108) u128 128),Z3074,Z3074⟩⟩,⟨⟨Z691,Z4256,(R (R Z7494 u85 85) u108 108),Z691⟩,⟨(R u27 Z1400 27),Z5175,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),Z6066,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3325,(R Z6957 u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R (R Z7100 u85 85) u108 108),(R u65 Z125 65)⟩,⟨Z800,Z4510,(R Z7777 u108 108),Z800⟩,⟨(R u27 Z1566 27),Z5442,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),(R Z6586 u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3810,(R Z7246 u119 119),(R u1 Z411 1)⟩,⟨Z1004,Z4688,Z1004,Z1004⟩,⟨(R u37 Z1880 37),Z5636,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2932 121),Z6768,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z603,Z4126,(R (R Z7394 u116 116) u128 128),Z603⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5081,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2175,Z5841,Z2175,Z2175⟩,⟨(R u121 Z3138 121),Z6890,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z709,Z4306,(R Z7538 u128 128),Z709⟩,⟨Z1455,Z5215,Z1455,Z1455⟩,⟨(R Z2353 u38 38),(R Z6100 u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3382,(R Z6991 u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R (R Z7033 u116 116) u128 128),(R u65 Z21 65)⟩,⟨Z735,Z4364,(R (R Z7586 u85 85) u119 119),Z735⟩,⟨Z1511,Z5322,Z1511,Z1511⟩,⟨Z2394,(R Z6298 u85 85),Z2394,Z2394⟩⟩,⟨⟨(R Z190 u72 72),Z3635,(R (R Z7157 u108 108) u128 128),(R Z190 u72 72)⟩,⟨(R u65 Z859 65),Z4566,(R (R (R Z7828 u108 108) u116 116) u119 119),(R u65 Z859 65)⟩,⟨(R Z1631 u24 24),Z5474,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2641 u116 116) u119 119),(R (R Z6696 u116 116) u119 119),(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨Z497,Z3860,(R (R Z7289 u116 116) u128 128),Z497⟩,⟨Z1063,Z4957,Z1063,Z1063⟩,⟨(R u101 Z1940 101),Z5695,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2952 57),Z6801,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z648,Z4168,Z7438,Z648⟩,⟨Z1357,Z5128,Z1357,Z1357⟩,⟨Z2232,Z5969,Z2232,Z2232⟩,⟨(R (R Z3206 u118 118) u128 128),Z6917,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3509,(R Z7055 u85 85),(R u1 Z37 1)⟩,⟨Z765,Z4412,(R (R Z7622 u85 85) u128 128),Z765⟩,⟨Z1531,Z5376,Z1531,Z1531⟩,⟨Z2433,(R Z6393 u119 119),Z2433,Z2433⟩⟩,⟨⟨Z293,Z3697,Z7182,Z293⟩,⟨Z914,Z4612,Z914,Z914⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5500,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R Z2670 u56 56),(R Z6727 u116 116),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3887,(R Z7318 u119 119),(R u27 Z522 27)⟩,⟨(R Z1116 u24 24),Z5026,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5758,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6837 u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z679,Z4220,Z7474,Z679⟩,⟨(R u91 Z1388 91),Z5156,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z6032,Z2276,Z2276⟩,⟨Z3271,Z6940,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R Z7081 u128 128),Z88⟩,⟨(R u8 Z785 8),Z4472,(R (R Z7717 u108 108) u128 128),(R u8 Z785 8)⟩,⟨Z1547,Z5409,Z1547,Z1547⟩,⟨(R u104 Z2463 104),Z6510,(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R Z349 u72 72),Z3747,(R Z7213 u119 119),(R Z349 u72 72)⟩,⟨(R u27 Z954 27),Z4662,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u34 Z1821 34),Z5572,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u54 (R Z2778 u38 38) 54),(R Z6751 u85 85),(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨Z579,Z4084,(R Z7377 u108 108),Z579⟩,⟨(R u88 Z1229 88),Z5061,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u34 Z2135 34),Z5789,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),(R Z6873 u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z697,Z4268,(R (R Z7499 u85 85) u119 119),Z697⟩,⟨(R u27 Z1404 27),Z5180,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,(R Z6075 u108 108),Z2329,Z2329⟩,⟨Z3339,(R (R Z6964 u85 85) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R (R Z7106 u85 85) u128 128),(R u65 Z130 65)⟩,⟨Z809,Z4520,Z7782,Z809⟩,⟨(R u91 Z1580 91),Z5448,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u34 Z2551 34),(R Z6598 u128 128),(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨Z455,Z3817,Z7260,Z455⟩,⟨(R Z1011 u24 24),Z4704,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1889 101),Z5656,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2936 121),(R Z6775 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4134,Z7402,(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5086,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2195,Z5850,Z2195,Z2195⟩,⟨(R u121 Z3149 121),Z6896,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z713,Z4318,(R (R Z7550 u108 108) u119 119),Z713⟩,⟨Z1483,Z5228,Z1483,Z1483⟩,⟨Z2365,Z6134,Z2365,Z2365⟩,⟨Z3392,(R Z7005 u116 116),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3447,Z7039,(R u65 Z25 65)⟩,⟨Z751,Z4374,(R Z7600 u85 85),Z751⟩,⟨Z1515,Z5334,Z1515,Z1515⟩,⟨Z2406,(R Z6334 u116 116),Z2406,Z2406⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3642,(R Z7163 u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨Z883,Z4580,(R Z7835 u119 119),Z883⟩,⟨(R u88 Z1640 88),Z5479,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R Z2646 u119 119),(R (R Z6712 u119 119) u128 128),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z502,Z3864,Z7296,Z502⟩,⟨Z1068,Z5000,Z1068,Z1068⟩,⟨(R u37 Z1971 37),Z5700,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2956 57),(R Z6807 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z666,Z4182,(R Z7443 u128 128),Z666⟩,⟨(R u27 Z1365 27),Z5133,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2236,(R Z5980 u85 85),Z2236,Z2236⟩,⟨Z3211,Z6923,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R Z7064 u116 116),(R u1 Z41 1)⟩,⟨Z772,Z4424,(R (R (R Z7628 u85 85) u116 116) u119 119),Z772⟩,⟨Z1535,Z5381,Z1535,Z1535⟩,⟨Z2438,(R Z6414 u85 85),Z2438,Z2438⟩⟩,⟨⟨(R Z297 u72 72),Z3716,Z7191,(R Z297 u72 72)⟩,⟨Z924,Z4624,Z924,Z924⟩,⟨Z1773,Z5508,Z1773,Z1773⟩,⟨(R u54 (R u37 Z2706 37) 54),Z6732,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u91 Z546 91),Z4052,(R (R Z7325 u85 85) u108 108),(R u91 Z546 91)⟩,⟨Z1138,Z5034,Z1138,Z1138⟩,⟨(R u57 Z2067 57),Z5767,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6851,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z683,Z4230,(R Z7479 u116 116),Z683⟩,⟨(R u91 Z1392 91),Z5160,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2290 37),Z6042,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3280,(R Z6945 u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,(R Z7088 u108 108),(R u1 Z100 1)⟩,⟨Z789,Z4486,(R Z7722 u128 128),Z789⟩,⟨Z1551,Z5417,Z1551,Z1551⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z6525 u119 119),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z355 8),Z3753,(R Z7221 u85 85),(R u8 Z355 8)⟩,⟨(R u91 Z971 91),Z4669,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1828,Z5587,Z1828,Z1828⟩,⟨(R Z2829 u56 56),Z6758,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z587,Z4098,(R (R Z7382 u108 108) u128 128),Z587⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5070,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5800,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R Z6879 u116 116) u119 119),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z701,Z4278,Z7516,Z701⟩,⟨(R u91 Z1424 91),Z5185,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2336,Z6084,Z2336,Z2336⟩,⟨Z3357,(R (R Z6969 u85 85) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3603,Z7123,(R u8 Z159 8)⟩,⟨Z816,Z4530,(R Z7787 u116 116),Z816⟩,⟨(R u91 Z1590 91),Z5458,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u54 (R u34 Z2560 34) 54),(R (R Z6640 u108 108) u116 116),(R u54 (R u34 Z2560 34) 54),(R u54 (R u34 Z2560 34) 54)⟩⟩,⟨⟨Z472,Z3822,(R Z7272 u108 108),Z472⟩,⟨(R Z1015 u24 24),Z4728,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1893 101),Z5669,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2940 121),Z6782,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4144,(R Z7409 u119 119),(R Z617 u108 108)⟩,⟨Z1329,Z5091,Z1329,Z1329⟩,⟨(R Z2219 u108 108),Z5855,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u54 Z3166 54),Z6901,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z717,Z4326,(R Z7555 u119 119),Z717⟩,⟨(R Z1498 u85 85),Z5271,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2374,(R Z6156 u116 116),Z2374,Z2374⟩,⟨Z3397,(R Z7017 u108 108),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R Z7023 u116 116),(R u1 Z8 1)⟩,⟨Z722,Z4342,(R (R Z7563 u116 116) u128 128),Z722⟩,⟨Z1503,Z5295,Z1503,Z1503⟩,⟨Z2380,(R Z6268 u108 108),Z2380,Z2380⟩⟩,⟨⟨Z176,Z3616,(R Z7141 u116 116),Z176⟩,⟨(R Z827 u72 72),Z4546,(R Z7818 u108 108),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),Z5465,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z6665 u119 119),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨Z482,Z3833,(R Z7279 u116 116),Z482⟩,⟨(R u88 Z1027 88),Z4913,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1898 101),Z5677,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2945 121),(R Z6789 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z630,Z4154,(R Z7417 u85 85),Z630⟩,⟨Z1350,Z5097,Z1350,Z1350⟩,⟨Z2225,(R Z5946 u119 119),Z2225,Z2225⟩,⟨Z3174,Z6908,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,Z7047,(R u65 Z30 65)⟩,⟨Z757,Z4388,(R (R Z7613 u85 85) u108 108),Z757⟩,⟨Z1521,Z5358,Z1521,Z1521⟩,⟨Z2418,(R Z6350 u85 85),Z2418,Z2418⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3651,(R (R Z7172 u119 119) u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z901,Z4592,(R (R Z7844 u116 116) u119 119),Z901⟩,⟨(R Z1655 u128 128),Z5491,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2656,Z6717,Z2656,Z2656⟩⟩,⟨⟨Z508,Z3875,(R Z7305 u119 119),Z508⟩,⟨Z1103,Z5013,Z1103,Z1103⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5732,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2977 121),(R (R Z6814 u85 85) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z672,Z4194,(R Z7459 u119 119),Z672⟩,⟨(R u91 Z1380 91),Z5148,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2242,(R Z6016 u116 116),Z2242,Z2242⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6930 u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z7071,(R u65 Z62 65)⟩,⟨Z777,Z4444,Z7700,Z777⟩,⟨Z1540,Z5390,Z1540,Z1540⟩,⟨Z2447,(R (R Z6436 u85 85) u116 116),Z2447,Z2447⟩⟩,⟨⟨(R u8 Z308 8),Z3726,(R Z7200 u119 119),(R u8 Z308 8)⟩,⟨Z932,Z4640,Z932,Z932⟩,⟨Z1800,Z5548,Z1800,Z1800⟩,⟨(R u54 Z2758 54),Z6739,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨(R u91 Z557 91),Z4064,Z7347,(R u91 Z557 91)⟩,⟨Z1168,Z5040,Z1168,Z1168⟩,⟨(R u121 Z2106 121),Z5776,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3069,(R Z6864 u108 108),Z3069,Z3069⟩⟩,⟨⟨Z688,Z4248,(R (R Z7488 u119 119) u128 128),Z688⟩,⟨(R u27 Z1397 27),Z5169,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),(R Z6052 u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R Z7094 u128 128),(R u65 Z116 65)⟩,⟨(R u8 Z795 8),Z4504,(R (R Z7729 u116 116) u128 128),(R u8 Z795 8)⟩,⟨(R u27 Z1560 27),Z5436,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),(R Z6531 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z3763,Z7242,(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨(R u91 Z982 91),Z4682,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1851 104),Z5615,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2929 57),Z6764,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z593,Z4120,(R Z7388 u116 116),Z593⟩,⟨Z1254,Z5078,Z1254,Z1254⟩,⟨(R (R Z2169 u98 98) u108 108),Z5820,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z3132 121),Z6886,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z706,Z4292,(R Z7532 u108 108),Z706⟩,⟨(R u91 Z1430 91),Z5205,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2348,(R Z6095 u119 119),Z2348,Z2348⟩,⟨Z3376,Z6987,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3434,(R Z7029 u119 119),(R (R u1 Z18 1) u33 33)⟩,⟨Z728,Z4358,(R Z7582 u85 85),Z728⟩,⟨Z1508,Z5317,Z1508,Z1508⟩,⟨Z2388,(R Z6286 u119 119),Z2388,Z2388⟩⟩,⟨⟨Z187,Z3620,(R Z7153 u108 108),Z187⟩,⟨(R u1 Z833 1),Z4556,(R (R Z7823 u108 108) u116 116),(R u1 Z833 1)⟩,⟨(R Z1628 u24 24),Z5470,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2598,(R Z6676 u116 116),Z2598,Z2598⟩⟩,⟨⟨Z488,Z3854,(R Z7285 u119 119),Z488⟩,⟨Z1044,Z4943,Z1044,Z1044⟩,⟨(R u101 Z1904 101),Z5690,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2949 57),Z6795,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z642,Z4162,(R (R Z7422 u85 85) u128 128),Z642⟩,⟨Z1354,Z5108,Z1354,Z1354⟩,⟨Z2229,Z5956,Z2229,Z2229⟩,⟨Z3194,(R Z6913 u116 116),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R Z7052 u128 128),(R u65 Z34 65)⟩,⟨Z761,Z4398,(R Z7618 u85 85),Z761⟩,⟨Z1527,Z5371,Z1527,Z1527⟩,⟨Z2430,Z6380,Z2430,Z2430⟩⟩,⟨⟨(R u8 Z261 8),Z3666,Z7177,(R u8 Z261 8)⟩,⟨Z908,Z4600,Z908,Z908⟩,⟨(R u34 Z1726 34),Z5496,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2663,(R Z6724 u108 108),Z2663,Z2663⟩⟩,⟨⟨Z512,Z3881,(R Z7313 u108 108),Z512⟩,⟨(R u54 Z1113 54),Z5021,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u101 Z1999 101),Z5741,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2981 121),Z6833,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z676,Z4210,(R (R Z7470 u108 108) u116 116),Z676⟩,⟨(R u91 Z1384 91),Z5152,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2247,Z6029,Z2247,Z2247⟩,⟨Z3267,Z6935,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3539,Z7077,(R u65 Z67 65)⟩,⟨(R u8 Z782 8),Z4464,(R Z7713 u108 108),(R u8 Z782 8)⟩,⟨Z1544,Z5405,Z1544,Z1544⟩,⟨(R Z2457 u40 40),(R (R Z6446 u85 85) u128 128),(R Z2457 u40 40),(R Z2457 u40 40)⟩⟩,⟨⟨Z343,Z3743,(R Z7208 u108 108),Z343⟩,⟨Z936,Z4652,Z936,Z936⟩,⟨Z1817,Z5566,Z1817,Z1817⟩,⟨(R (R u54 (R Z2774 u38 38) 54) u56 56),(R Z6746 u119 119),(R (R u54 (R Z2774 u38 38) 54) u56 56),(R (R u54 (R Z2774 u38 38) 54) u56 56)⟩⟩,⟨⟨Z569,Z4076,(R Z7352 u128 128),Z569⟩,⟨(R u88 Z1182 88),Z5049,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2130,Z5782,Z2130,Z2130⟩,⟨Z3075,Z6869,Z3075,Z3075⟩⟩,⟨⟨Z692,Z4260,(R Z7495 u85 85),Z692⟩,⟨(R u27 Z1401 27),Z5176,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),Z6068,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3326,(R Z6958 u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R Z7101 u85 85),(R u65 Z126 65)⟩,⟨Z804,Z4512,(R (R Z7778 u108 108) u116 116),Z804⟩,⟨(R u27 Z1570 27),Z5443,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2532 121),(R Z6588 u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R Z7247 u128 128),(R u65 Z434 65)⟩,⟨Z1005,Z4690,Z1005,Z1005⟩,⟨(R u37 Z1881 37),Z5640,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2933 121),Z6770,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z605,Z4128,(R (R Z7397 u119 119) u128 128),Z605⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5082,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2177,Z5842,Z2177,Z2177⟩,⟨(R u121 Z3142 121),Z6892,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z710,Z4308,(R Z7546 u108 108),Z710⟩,⟨Z1469,Z5216,Z1469,Z1469⟩,⟨(R Z2354 u38 38),Z6101,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3384,(R Z7002 u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R (R Z7036 u119 119) u128 128),(R u65 Z22 65)⟩,⟨Z738,Z4366,(R (R Z7587 u85 85) u128 128),Z738⟩,⟨Z1512,Z5324,Z1512,Z1512⟩,⟨Z2401,(R Z6300 u85 85),Z2401,Z2401⟩⟩,⟨⟨(R Z192 u72 72),Z3637,(R Z7159 u116 116),(R Z192 u72 72)⟩,⟨(R u65 Z866 65),Z4568,(R (R (R Z7829 u108 108) u116 116) u128 128),(R u65 Z866 65)⟩,⟨(R Z1632 u24 24),Z5475,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R Z6698 u116 116) u128 128),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨Z498,Z3861,(R (R Z7292 u119 119) u128 128),Z498⟩,⟨Z1065,Z4959,Z1065,Z1065⟩,⟨Z1958,Z5696,Z1958,Z1958⟩,⟨(R u57 Z2953 57),(R Z6802 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z654,Z4172,Z7439,Z654⟩,⟨Z1358,Z5129,Z1358,Z1358⟩,⟨Z2233,Z5971,Z2233,Z2233⟩,⟨(R (R Z3208 u118 118) u128 128),Z6918,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,Z7057,(R u1 Z38 1)⟩,⟨Z768,Z4414,(R (R Z7623 u85 85) u116 116),Z768⟩,⟨Z1532,Z5377,Z1532,Z1532⟩,⟨Z2434,(R Z6394 u119 119),Z2434,Z2434⟩⟩,⟨⟨(R Z294 u72 72),Z3699,(R Z7184 u116 116),(R Z294 u72 72)⟩,⟨Z918,Z4614,Z918,Z918⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5501,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2673 u56 56),(R Z6729 u119 119),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3888,(R Z7319 u128 128),(R u27 Z531 27)⟩,⟨(R u88 Z1132 88),Z5027,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5760,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6838 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z680,Z4224,(R Z7475 u116 116),Z680⟩,⟨(R u91 Z1389 91),Z5157,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z6034,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3274,Z6941,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R Z7082 u85 85),(R u1 Z89 1)⟩,⟨(R u8 Z786 8),Z4476,Z7718,(R u8 Z786 8)⟩,⟨Z1548,Z5410,Z1548,Z1548⟩,⟨Z2465,Z6512,Z2465,Z2465⟩⟩,⟨⟨(R Z350 u72 72),Z3749,(R Z7214 u128 128),(R Z350 u72 72)⟩,⟨(R u91 Z964 91),Z4664,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u34 Z1822 34),Z5574,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R u54 (R Z2779 u38 38) 54) u56 56),Z6753,(R (R u54 (R Z2779 u38 38) 54) u56 56),(R (R u54 (R Z2779 u38 38) 54) u56 56)⟩⟩,⟨⟨Z580,Z4088,(R Z7378 u108 108),Z580⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5064,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2140,Z5793,Z2140,Z2140⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z6874 u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z698,Z4272,(R (R Z7500 u85 85) u128 128),Z698⟩,⟨(R u91 Z1421 91),Z5181,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2332,(R Z6076 u108 108),Z2332,Z2332⟩,⟨Z3341,(R Z6965 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3598,Z7119,Z141⟩,⟨Z810,Z4524,(R Z7783 u116 116),Z810⟩,⟨(R u91 Z1584 91),Z5451,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u54 (R u34 Z2553 34) 54),(R Z6600 u128 128),(R u54 (R u34 Z2553 34) 54),(R u54 (R u34 Z2553 34) 54)⟩⟩,⟨⟨Z459,Z3818,(R Z7261 u116 116),Z459⟩,⟨(R Z1012 u24 24),Z4722,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u101 Z1890 101),Z5661,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2937 121),(R Z6777 u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4136,(R Z7404 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5087,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2196,Z5851,Z2196,Z2196⟩,⟨(R u121 Z3150 121),(R Z6897 u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z714,Z4320,(R (R Z7551 u108 108) u128 128),Z714⟩,⟨(R Z1494 u85 85),Z5248,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2367,(R Z6141 u108 108),Z2367,Z2367⟩,⟨Z3393,(R Z7007 u119 119),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R Z7040 u85 85),(R u65 Z26 65)⟩,⟨Z752,Z4376,(R (R Z7601 u85 85) u116 116),Z752⟩,⟨Z1516,Z5335,Z1516,Z1516⟩,⟨Z2407,(R Z6336 u116 116),Z2407,Z2407⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3644,(R Z7165 u119 119),(R u37 (R u1 Z207 1) 37)⟩,⟨Z887,Z4582,(R Z7836 u128 128),Z887⟩,⟨(R u88 Z1643 88),Z5481,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2649,Z6713,Z2649,Z2649⟩⟩,⟨⟨Z504,Z3866,Z7298,Z504⟩,⟨Z1095,Z5002,Z1095,Z1095⟩,⟨(R u37 Z1972 37),Z5710,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2973 121),(R Z6809 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z668,Z4184,(R Z7454 u108 108),Z668⟩,⟨(R u27 Z1372 27),Z5135,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2237,Z5993,Z2237,Z2237⟩,⟨Z3219,(R Z6925 u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3519,(R Z7066 u119 119),(R u34 (R u1 Z42 1) 34)⟩,⟨Z773,Z4428,(R (R (R Z7629 u85 85) u116 116) u128 128),Z773⟩,⟨Z1536,Z5382,Z1536,Z1536⟩,⟨Z2439,(R (R Z6424 u85 85) u108 108),Z2439,Z2439⟩⟩,⟨⟨Z298,Z3718,Z7193,Z298⟩,⟨Z927,Z4626,Z927,Z927⟩,⟨(R Z1786 u33 33),Z5525,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u54 (R u37 Z2710 37) 54),Z6733,(R u54 (R u37 Z2710 37) 54),(R u54 (R u37 Z2710 37) 54)⟩⟩,⟨⟨(R u91 Z548 91),Z4054,(R (R Z7328 u85 85) u116 116),(R u91 Z548 91)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5035,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z2086 u33 33),Z5771,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6852 u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z684,Z4232,(R Z7481 u119 119),Z684⟩,⟨(R u91 Z1393 91),Z5162,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),Z6044,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3283,(R Z6946 u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,Z7089,(R u1 Z101 1)⟩,⟨(R u8 Z791 8),Z4488,(R Z7723 u116 116),(R u8 Z791 8)⟩,⟨Z1552,Z5425,Z1552,Z1552⟩,⟨Z2488,(R Z6526 u119 119),Z2488,Z2488⟩⟩,⟨⟨(R u8 Z358 8),Z3754,(R (R Z7223 u85 85) u116 116),(R u8 Z358 8)⟩,⟨(R u91 Z973 91),Z4670,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u34 Z1832 34),Z5591,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2830 u56 56),Z6759,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z588,Z4100,Z7383,Z588⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5071,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5804,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z3105,(R (R Z6880 u116 116) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z702,Z4280,Z7517,Z702⟩,⟨(R u91 Z1426 91),Z5186,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2339,(R Z6086 u116 116),Z2339,Z2339⟩,⟨Z3359,(R (R Z6970 u85 85) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3604,(R Z7124 u116 116),(R u8 Z160 8)⟩,⟨Z819,Z4532,(R Z7790 u128 128),Z819⟩,⟨(R u91 Z1591 91),Z5461,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R Z6646 u108 108) u119 119),(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩⟩,⟨⟨Z475,Z3823,(R Z7273 u108 108),Z475⟩,⟨(R u88 Z1016 88),Z4730,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1894 101),Z5670,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2941 121),Z6784,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z618,Z4146,(R Z7410 u128 128),Z618⟩,⟨Z1330,Z5092,Z1330,Z1330⟩,⟨(R Z2220 u108 108),Z5856,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u54 Z3169 54),Z6902,(R u54 Z3169 54),(R u54 Z3169 54)⟩⟩,⟨⟨Z718,Z4328,(R Z7556 u128 128),Z718⟩,⟨(R Z1499 u85 85),Z5276,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2376,Z6178,Z2376,Z2376⟩,⟨Z3412,(R (R Z7018 u108 108) u116 116),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38783 ok38783)
