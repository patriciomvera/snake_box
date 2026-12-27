import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s31773 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 8560289146082511536176) (lf 57349)) (node (lf 97318121824393) (lf 7379562415175108132908) (lf 97318121824393) (lf 97318121824393)) (node (lf 647179) (lf 1112503468981616688) (lf 647179) (lf 647179)) (node (lf 139104396091621) (lf 990868890010189836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10470137988) (lf 6346436649659320827928) (lf 1062963869859545168) (lf 10470137988)) (node (lf 91882494649641645491191848) (lf 9150666023434607001652) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 48934106505241) (lf 1112519965414375528) (lf 48934106505241) (lf 48934106505241)) (node (lf 1085498367919587536) (lf 8117504222524730900500) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268876937) (lf 6862999529118679597084) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 9371981935014948159574) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 9127526408) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114833147) (lf 8781587012478017601562) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100797085) (lf 8855274917277769089064) (lf 15100797085) (lf 15100797085)) (node (lf 12819325103) (lf 806241099718197260) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 8191020978444014092300) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 116061638510497148659695712) (lf 122058407919676) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 89070240841860) (lf 3375457) (lf 8560280145480326545468) (lf 89070240841860)) (node (lf 8560118009301034123400) (lf 9150539918246993887276) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449862223) (lf 999907980940656710) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567834702) (lf 8781695091172493295628) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1812111379) (lf 7084360455804573614104) (lf 999920072146010204) (lf 1812111379)) (node (lf 434227) (lf 8265096213702441074752) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 7674476113383164837896) (lf 6241869851) (lf 6241869851)) (node (lf 2023635) (lf 8707863083279293595668) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952621714) (lf 8855392004271011168284) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548349) (lf 9372063005305799114848) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 846751502642413576) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852675792889672658288700) (lf 999883788262293530) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15235080355) (lf 9298059825442386935848) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118384) (lf 1071955127001006092) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62129454227497) (lf 693631317019148300) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293453) (lf 127557308317776) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3309935) (lf 8707854103567829532742) (lf 1351813)) (node (lf 103915728511117) (lf 9371981911925203976236) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 1062963873282097232) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 8117306064141126238228) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840616371656237060) (lf 8486466127796380549144) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 8855392028460266979400) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 105180088500219139439820828) (lf 8117233999950018412552) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980582645) (lf 114359544709146) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832345243) (lf 9298275991627431346204) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311901) (lf 1112466082901360648) (lf 68723839311901) (lf 68723839311901)) (node (lf 1053968771944571042) (lf 8707800026287440527368) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023726687) (lf 6936768495413189017636) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99517413531813) (lf 9150593959243499175976) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 12013830180) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 127552744914956) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326235) (lf 129757271130206) (lf 3326235) (lf 3326235)))) (node (node (node (lf 92919001325703) (lf 1144006672784883723) (lf 1062963868517204048) (lf 92919001325703)) (node (lf 16040468655) (lf 9297996781644673400884) (lf 16040468655) (lf 16040468655)) (node (lf 16443416725) (lf 1044956071842349148) (lf 16443416725) (lf 16443416725)) (node (lf 70926084186161) (lf 8191147083631627206676) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5838675991) (lf 9298275989428408090648) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 9298276015816687157320) (lf 2023615) (lf 2023615)) (node (lf 1008927827197329564) (lf 8707556831907562078216) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2089207) (lf 8117414153830718210074) (lf 2089207) (lf 2089207))) (node (node (lf 10551960982613777399830) (lf 8264916056523206393896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472861) (lf 135798813556744) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613413) (lf 8781650052977196253192) (lf 16443613413) (lf 16443613413)) (node (lf 70927023808625) (lf 8191345250811324891172) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11342766215) (lf 9372062974519473537064) (lf 11342766215) (lf 11342766215)) (node (lf 14027399367) (lf 16577593424) (lf 14027399367) (lf 14027399367)) (node (lf 16846266603) (lf 8781496932788888633356) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 8781541988576371720240) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 8781695110963702595632) (lf 155655)) (node (lf 97318121808009) (lf 9298023798844391161900) (lf 97318121808009) (lf 97318121808009)) (node (lf 1917146) (lf 1062946276330856496) (lf 1917146) (lf 1917146)) (node (lf 1135039063399416036) (lf 1071933684510818316) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745353863) (lf 7895963151853741735960) (lf 120954869743704) (lf 11745353863)) (node (lf 132503030849705) (lf 8855301948771138011194) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287332377) (lf 1112519965682810988) (lf 53332287332377) (lf 53332287332377)) (node (lf 1085498367650955440) (lf 8781587009179482718228) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 32437673631771) (lf 9297969746852769595420) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 9372062999808240975958) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 129751499767816) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114816747) (lf 1044919782925336602) (lf 17114816747) (lf 17114816747))) (node (node (lf 12953297049) (lf 8265006128515753967656) (lf 12953297049) (lf 12953297049)) (node (lf 17114325167) (lf 1112497969007476748) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 666609719254876172) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 12617515068) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 936857580050448454) (lf 1409392645)) (node (lf 26941055082509) (lf 9371909854331165917228) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487368) (lf 1112518863621029958) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361574202983892762670) (lf 1071933685718958092) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10403111059) (lf 8855301930079440338968) (lf 1062970466929311836) (lf 10403111059)) (node (lf 1466531) (lf 9150548936441364922432) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 8559919828922833928200) (lf 16846135515) (lf 16846135515)) (node (lf 2056371) (lf 1044916486001197076) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069845) (lf 8855446047466539712540) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311931) (lf 9150666049822886068324) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450662480) (lf 7674737322161552801800) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 139104664527069) (lf 8781713113267584204826) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528088969251) (lf 8855392010868080934952) (lf 55528088969251) (lf 55528088969251)) (node (lf 15369576581) (lf 12013699092) (lf 15369576581) (lf 15369576581)) (node (lf 66528037642313) (lf 7674584201973245181964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195157) (lf 14764703832) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 8707863110767084290118) (lf 10134560903)) (node (lf 130304812884133) (lf 9298276000423524368428) (lf 130304812884133) (lf 130304812884133)) (node (lf 51133264076883) (lf 114361222824016) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129856946257) (lf 108861583835156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283283) (lf 8855446045267516456984) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 9150548940839411433544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105181121531399715324264476) (lf 8781316786604770230280) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16980549861) (lf 129752707727386) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572230797) (lf 7895981169550786134046) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570745373) (lf 806234502379896840) (lf 68723570745373) (lf 68723570745373)) (node (lf 13134604257418583777316) (lf 999873890375893000) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 115457138711704186634616894) (lf 8117360116132747804708) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905424130181) (lf 8855464068462118993960) (lf 125905424130181) (lf 125905424130181)) (node (lf 126458200121478) (lf 936847139790258212) (lf 126458200121478) (lf 126458200121478)) (node (lf 132506789388457) (lf 7305703363693911605260) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227941) (lf 130857453863016) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900803497552822404) (lf 1144052852273938499) (lf 8560280156475442823248) (lf 900803497552822404)) (node (lf 1450033) (lf 9298023803242437673012) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 1071977669606621276) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129454063665) (lf 7305757411287486660628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429659287) (lf 6346436651858344083484) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 9150548947436481200212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 6936714436824497684488) (lf 1826911) (lf 1826911)) (node (lf 66528306077785) (lf 891797394520850458) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14966579355) (lf 9150359772062875484200) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808194401697964) (lf 1044933528968298504) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9003074085041039229092) (lf 1044909888931430408) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023743041) (lf 114361021104176) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11745419399) (lf 6862999537914772619308) (lf 11745419399) (lf 11745419399)) (node (lf 114912455614601) (lf 16577691740) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 8191246158425383026700) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 8560226095687728234544) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3277149) (lf 8117459208518689669180) (lf 548883)) (node (lf 128104447385737) (lf 8486403088396713525292) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315628109) (lf 1112497972228702268) (lf 7315628109) (lf 7315628109)) (node (lf 1135039063399366828) (lf 8707854071681992327180) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1425566) (lf 8855193843688383250456) (lf 122054381387864) (lf 1425566)) (node (lf 132504104607917) (lf 8486466146488078221370) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 135805658988654) (lf 66526963769369) (lf 66526963769369)) (node (lf 111830139851395718072385586) (lf 1071938082557329428) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87421711769747) (lf 7822284264148849655836) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 8855473106447699329120) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088606) (lf 7674638242969750470664) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16846119099) (lf 8191345245313766752282) (lf 16846119099) (lf 16846119099))) (node (node (lf 105563720745112) (lf 9150449844055423057960) (lf 105563720745112) (lf 105563720745112)) (node (lf 11806492703664705601592) (lf 135799081992204) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731273498665) (lf 7305604284502109274124) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211529) (lf 122059079008326) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 8707800060372300988486) (lf 10000343173)) (node (lf 59926672416781) (lf 9150593961442522431532) (lf 59926672416781) (lf 59926672416781)) (node (lf 16107839688) (lf 114361222496336) (lf 16107839688) (lf 16107839688)) (node (lf 140203907735727) (lf 7674539170375017906196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004497941) (lf 9150485864056349065240) (lf 8781713150650979549278) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 9371954901322555981888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 5682263782215928414216) (lf 14967070875) (lf 14967070875)) (node (lf 9224480056518695862450) (lf 90170288537626) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537050976269) (lf 8486529180390187106332) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 9298276032309361573990) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305041) (lf 8560181037701221892104) (lf 15101305041) (lf 15101305041)) (node (lf 1139548161054703836) (lf 103365099356196) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274378863047984037892) (lf 8486466136592473571368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358554284164) (lf 1112503467102568468) (lf 125358554284164) (lf 125358554284164)) (node (lf 108807751488355205487820872) (lf 738667313292935180) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326229) (lf 15972810840) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3416479) (lf 8781695123058330501190) (lf 1368199)) (node (lf 1062952877965025444) (lf 8855301942174068244526) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 102762974726248130400632852) (lf 127555362160728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 122055723565076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6641530511650192507012) (lf 8486529178191163850776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 8486529204579442917448) (lf 1515687) (lf 1515687)) (node (lf 139103053766869) (lf 6493947543058389352456) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547829) (lf 792718202718519322) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832345237) (lf 8855337962174994251806) (lf 14832345237) (lf 14832345237)) (node (lf 106115557187765) (lf 806241099449761800) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906676963) (lf 74775381344264) (lf 15906676963) (lf 15906676963)) (node (lf 1148555360443678910) (lf 8707709969688055742500) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6641602578041397330052) (lf 8855473075661373751336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 1071955128611618852) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835670185) (lf 8191147079233580695564) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473717) (lf 8117414165925346115632) (lf 3473717) (lf 3473717)))) (node (node (node (lf 900812294652502148) (lf 7895909108658213191704) (lf 8560289163674697580624) (lf 900812294652502148)) (node (lf 4362477615) (lf 8265105214304626065460) (lf 4362477615) (lf 4362477615)) (node (lf 9076798001593970114710) (lf 1062971569863491678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107185) (lf 7674737328758622568468) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642887) (lf 8855193845887406506012) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 9372026969911710318676) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 8191093033839028895752) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643491687329514818043960) (lf 8707755000186771390490) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14966841503) (lf 8412499016312405999656) (lf 14966841503) (lf 14966841503)) (node (lf 4362592315) (lf 1112519958971924488) (lf 4362592315) (lf 4362592315)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (node (lf 70926889590849) (lf 127555160834096) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 26940786647049) (lf 8855247897879028072492) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012041) (lf 16577790056) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630434348) (lf 891789700623810572) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3195211) (lf 999895880608448560) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 891816088902877244) (lf 1335429)) (node (lf 128105521160329) (lf 9371846803936382615596) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376005711) (lf 1112503470458011718) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 8707863078881247084556) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219405) (lf 8264916047727113371672) (lf 130850474541144) (lf 5436219405)) (node (lf 1080961229026328744) (lf 9298239979323086733370) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103972048137830297584074776) (lf 76974940848136) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007251) (lf 8707854076080038838292) (lf 2007251) (lf 2007251))) (node (node (lf 837756402579759250) (lf 8486403079600620503068) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004373065261234) (lf 9150666047623862812768) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329693) (lf 8560081958509419560968) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492541) (lf 990876589007536154) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123158188490904) (lf 8412616109902717845544) (lf 123158188490904) (lf 123158188490904)) (node (lf 106115557171377) (lf 1044933529236733964) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 8191048000041778364428) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178765) (lf 13288603718) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 1044943972181147718) (lf 11074117765)) (node (lf 59927477723149) (lf 9298185928430976794668) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430150867) (lf 999913478498795600) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 8781343814799604269076) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 83417800140907063963435012) (lf 8265096191712208519192) (lf 1062977063999078504) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 9372026958916594040896) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 6936642379230459625480) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 8781388854094412939290) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020038606860) (lf 9150620974244193681436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738221977629) (lf 9372063014101892137072) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789603) (lf 936823495189987336) (lf 15369789603) (lf 15369789603)) (node (lf 9335178535360133824700) (lf 120957285662756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905424130211) (lf 9371909852132142661672) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768226848834) (lf 936847139119169562) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132506789404901) (lf 114358605185036) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195163) (lf 129757136912476) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3211649) (lf 1071965571556163654) (lf 1122313)) (node (lf 8707709976289488437388) (lf 9371972905825460846638) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916693) (lf 130853897093208) (lf 14295916693) (lf 14295916693)) (node (lf 70926084186217) (lf 9933160468) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822230220957683957892) (lf 9150620972045170425880) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466535) (lf 9371981927318366765128) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 693629115311538184) (lf 123709890928797) (lf 123709890928797)) (node (lf 1040503) (lf 8707655920994969059354) (lf 1040503) (lf 1040503))) (node (node (lf 121508719730837) (lf 9372026940224896368670) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138605) (lf 1112497968739041288) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906709733) (lf 8781641045777941495816) (lf 15906709733) (lf 15906709733)) (node (lf 70927023841401) (lf 936838888352776228) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526040113556504708) (lf 9150666016837537234984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 12617932860) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925227) (lf 7305757406889440149516) (lf 1925227) (lf 1925227)) (node (lf 3309885) (lf 8117459201921619902512) (lf 3309885) (lf 3309885)))) (node (node (node (lf 3020136461) (lf 7379409281792660979736) (lf 8707908152260916215888) (lf 3020136461)) (node (lf 4362477609) (lf 9150593965840568942644) (lf 4362477609) (lf 4362477609)) (node (lf 53332287348809) (lf 135804585246814) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507057856721) (lf 8707754996888236507156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48932092846089) (lf 7084324429206577840156) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416622761) (lf 9371954913417183887446) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 96766150443016) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1121531563521933496) (lf 8117504225823265783834) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966579351) (lf 8264952085320225423400) (lf 14966579351) (lf 14966579351)) (node (lf 12953575611) (lf 1112473779751305228) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 7305577262904345001996) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926621089889) (lf 108864268189756) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 89464347826477860678582308) (lf 7084387488397454164012) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 745549) (lf 1466496) (lf 745549) (lf 745549)) (node (lf 132507057873069) (lf 8560226075896518934540) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178833) (lf 8191345257408394657840) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 8707863098672456384560) (lf 155653)) (node (lf 128104984289447) (lf 8265006130714777223212) (lf 128104984289447) (lf 128104984289447)) (node (lf 876635) (lf 135801497911344) (lf 876635) (lf 876635)) (node (lf 132507057823917) (lf 999876089399148556) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11543879812) (lf 7084306412609045069848) (lf 999920069864292440) (lf 11543879812)) (node (lf 97318524526761) (lf 9298239976024551850036) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526426882073) (lf 127555362357352) (lf 66526426882073) (lf 66526426882073)) (node (lf 1085498367919587504) (lf 8191291198819703324692) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393365) (lf 7084360458003596869660) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 9150666042126304673878) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 120955406614536) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599019) (lf 936833393478991898) (lf 16980599019) (lf 16980599019))) (node (node (lf 12953313433) (lf 9297996775047603634216) (lf 12953313433) (lf 12953313433)) (node (lf 12819325087) (lf 1112485874379390988) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 8559955859918876213260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 116061638510497148122693696) (lf 127555966140476) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 872488965) (lf 3514795) (lf 8707854098070271393852) (lf 872488965)) (node (lf 8560118009301034107016) (lf 8265105209906579554348) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1712209) (lf 1044943977214443590) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 1044912087954685964) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 8264952076524132401176) (lf 8707908158857985982556) (lf 10134659219)) (node (lf 483379) (lf 8265105220901695832128) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 630578720528236552) (lf 6376087579) (lf 6376087579)) (node (lf 2023603) (lf 8781650059574266019860) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 9372081019704308629600) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313305) (lf 8117414143935113560072) (lf 70925010313305) (lf 70925010313305)) (node (lf 139105067180253) (lf 8707908122574102265882) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1017911383462019235) (lf 9371846801737359360040) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 581699) (lf 1112519959240359948) (lf 581699) (lf 581699)) (node (lf 66527500738633) (lf 90169349013516) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326221) (lf 129756331606096) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3482023) (lf 8781641079862801956934) (lf 1105927)) (node (lf 130304812916909) (lf 9150666019036560490540) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698569875) (lf 1112518864292118608) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 8781388850795878055956) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 8855401009271242670104) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 8265105225299742343240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105181121531399715726983196) (lf 8191020976244990836744) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16712114405) (lf 10335485978) (lf 16712114405) (lf 16712114405))) (node (node (lf 86322065875085) (lf 9372062967922403770396) (lf 86322065875085) (lf 86322065875085)) (node (lf 33538661785629) (lf 806225706286743560) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 8781587002582412951560) (lf 1876069) (lf 1876069)) (node (lf 70927023595583) (lf 7305703376888051138596) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 95119098552453) (lf 9298167911833444024360) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200129735) (lf 1112485875990003748) (lf 126458200129735) (lf 126458200129735)) (node (lf 128108608430249) (lf 129751768203276) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490077) (lf 130856782774366) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001325701) (lf 1080987063388209163) (lf 1071971067906162768) (lf 92919001325701)) (node (lf 16040452263) (lf 7822284277342989189172) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364884) (lf 1112516666074136668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722499121) (lf 8560081965106489327636) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893331) (lf 9372062965723380514840) (lf 10268893331) (lf 10268893331)) (node (lf 1368215) (lf 9372062992111659581512) (lf 1368215) (lf 1368215)) (node (lf 1135030266232520860) (lf 8781343808202534502408) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023655) (lf 8560136011600552755226) (lf 2023655) (lf 2023655))) (node (node (lf 10671579287) (lf 8412490009113151242280) (lf 10671579287) (lf 10671579287)) (node (lf 139100905971885) (lf 990890333439754248) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079461) (lf 999873892657643528) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808609) (lf 8707863092075386617892) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503532199) (lf 9372080988917983051816) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 1466456) (lf 15638012103) (lf 15638012103)) (node (lf 16040943843) (lf 7674737324360576057356) (lf 16040943843) (lf 16040943843)) (node (lf 3162439) (lf 936845485422542896) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3178845) (lf 8781713125362212110384) (lf 286727)) (node (lf 128104984289445) (lf 9371810775139363586092) (lf 128104984289445) (lf 128104984289445)) (node (lf 6241787981) (lf 1112518862144634928) (lf 6241787981) (lf 6241787981)) (node (lf 1080994218402152620) (lf 76974404599820) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11678236806) (lf 8264898033328603856920) (lf 1044957166320730200) (lf 11678236806)) (node (lf 132504104607919) (lf 9298023806540972556346) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426865689) (lf 129754385612908) (lf 66526426865689) (lf 66526426865689)) (node (lf 1085497268139327664) (lf 936830094944108564) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 50031738724379) (lf 7084387479601361141788) (lf 50031738724379) (lf 50031738724379)) (node (lf 9150449853405299277976) (lf 8855464099248444571744) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008928926708973726) (lf 130851011411976) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17114816731) (lf 1062934181703254042) (lf 17114816731) (lf 17114816731))) (node (node (lf 15100780697) (lf 8412580081105698816040) (lf 15100780697) (lf 15100780697)) (node (lf 17114325151) (lf 936847138179645452) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 84671790792716) (lf 62129454243941) (lf 62129454243941)) (node (lf 3318163) (lf 114362497499206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 8117504250012521594950) (lf 2483134469)) (node (lf 59926672416805) (lf 8412724198492798189612) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353737) (lf 1071965574978715718) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735787) (lf 6493947549655459119124) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161240211) (lf 9298023787849274884120) (lf 1071977666184069212) (lf 14161240211)) (node (lf 1466515) (lf 8855446067257749012544) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 8707493781512778776584) (lf 14832853147) (lf 14832853147)) (node (lf 1859795) (lf 8781713109969049321492) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 9150593952646429409308) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 9372026978707803340900) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212113) (lf 891787498916200456) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664527037) (lf 1062934183045595162) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894308389) (lf 9150539916047970631720) (lf 55528894308389) (lf 55528894308389)) (node (lf 15302557896) (lf 1112485874916261908) (lf 15302557896) (lf 15302557896)) (node (lf 66528037642281) (lf 738667310608580620) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 14898937944) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 8781650087062056714310) (lf 11208302727)) (node (lf 130303739076749) (lf 9372062976718496792620) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327672078421) (lf 135803645722704) (lf 64327672078421) (lf 64327672078421)) (node (lf 62129856946225) (lf 114359142055956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190661) (lf 9150593950447406153752) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123072213014) (lf 9298122893429356281928) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890978005) (lf 666607520231620616) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549845) (lf 130852219371546) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730843) (lf 8264916051025648255006) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 1112479277041090568) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307766132963) (lf 1044909887320686600) (lf 130307766132963) (lf 130307766132963)) (node (lf 140204578824415) (lf 8191147092427720228900) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99517413499013) (lf 9150611973642008690728) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 98417297260580) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 7674638245168773726220) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408169) (lf 15570305128) (lf 3408169) (lf 3408169)))) (node (node (node (lf 900812293645844612) (lf 6346382606463792283672) (lf 8707854109065387671632) (lf 900812293645844612)) (node (lf 3288719405) (lf 8855337974269622157364) (lf 3288719405) (lf 3288719405)) (node (lf 1108007568553951382) (lf 120958292590684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926083956785) (lf 8117414150532183326740) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10671546515) (lf 7379454319987958022172) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 8855446078252865290324) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 7305649318299359805448) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926621024345) (lf 8117459189826991996954) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1302679) (lf 9297933724652820332584) (lf 1302679) (lf 1302679)) (node (lf 9298023808194401697948) (lf 1112516660436992008) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 8781713103371979554824) (lf 1892455) (lf 1892455)) (node (lf 70927023611969) (lf 11811881008) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503581351) (lf 7084360466799689891884) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 14899634270) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016824881924623630630988) (lf 8560181039900245147660) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 8707800048277673082928) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293533) (lf 8191246184813662093372) (lf 77978150488493595035746308)) (node (lf 101716705222793) (lf 8855337969871575646252) (lf 101716705222793) (lf 101716705222793)) (node (lf 6241755149) (lf 103366106218556) (lf 6241755149) (lf 6241755149)) (node (lf 1957999) (lf 8781641047976964751372) (lf 1957999) (lf 1957999))) (node (node (lf 11678236806) (lf 7379472332187444281368) (lf 1071984262045827160) (lf 11678236806)) (node (lf 132504104607913) (lf 9298167921729048674362) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526426767385) (lf 5460866824533992112136) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023669) (lf 81372451110932) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 8265006121918684200988) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528627387) (lf 9150621011627589025888) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843297) (lf 792708307113869320) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 8560280126788628873242) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123155906789528) (lf 9371810772940340330536) (lf 123155906789528) (lf 123155906789528)) (node (lf 11806492703664705568816) (lf 990890333708189708) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66528037642343) (lf 7674539165976971395084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 127556637229126) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3260781) (lf 8781587036667273412678) (lf 11074084997)) (node (lf 33538124849165) (lf 9371954890327439704108) (lf 33538124849165) (lf 33538124849165)) (node (lf 16107962577) (lf 135803645395024) (lf 16107962577) (lf 16107962577)) (node (lf 131407411994799) (lf 693635712381304852) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46731190542357) (lf 9298059816646293913624) (lf 1062971566440939614) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9150620994035402981440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569883) (lf 6051198663690790535176) (lf 14698569883) (lf 14698569883)) (node (lf 8389599349) (lf 6493992588950267789338) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237020685) (lf 8855464061865049227292) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 9372063008604333998182) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709958095056) (lf 8707754990291166740488) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139548161054703804) (lf 108862657576996) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274414894044026257412) (lf 8855401018067335692328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15302557828) (lf 1062947928283119636) (lf 15302557828) (lf 15302557828)) (node (lf 108807456308923179341512744) (lf 96766418878476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408153) (lf 1048664) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1630343) (lf 3539325) (lf 1044943973791891526) (lf 1630343)) (node (lf 1062946280693858444) (lf 9371954891426951331886) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262711230484) (lf 135805256138840) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 70926084202577) (lf 127553281785876) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7822122132367603810436) (lf 8855464059666025971736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 9150611991234194735176) (lf 1515671) (lf 1515671)) (node (lf 121510733455517) (lf 6936669400828223897608) (lf 121510733455517) (lf 121510733455517)) (node (lf 16443416757) (lf 8117360110635189665818) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861581) (lf 8855446048566051340318) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187757) (lf 1112485874110955528) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497681061) (lf 8191345235418162102280) (lf 130307497681061) (lf 130307497681061)) (node (lf 1148555360443547838) (lf 7674737337554715590692) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412526040113757855906) (lf 9150620980841263448104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745223) (lf 1112519960850972708) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150666052579048063144) (lf 8560081960708442816524) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408183) (lf 8707709976285125509168) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106507) (lf 8264843990133075312664) (lf 8707863116264642429008) (lf 106507)) (node (lf 7583703087) (lf 8855401024664405458996) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348821) (lf 1112518865231642718) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192074449) (lf 8117459186528457113620) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 9150341751067296202780) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 8486511197877514797142) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 8707601867903835865096) (lf 69825364418591) (lf 69825364418591)) (node (lf 136905708437736) (lf 8781541976481743814682) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671579287) (lf 8855220874082240544808) (lf 10671579287) (lf 10671579287)) (node (lf 8523358271) (lf 98415418540040) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777123) (lf 81373255860236) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926889525345) (lf 129754184122416) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 57727649128485) (lf 9150395803058917769260) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 15839158380) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016824868412175078228012) (lf 936825694213242892) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3244363) (lf 1044931877553242160) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 990895278289256508) (lf 1204359)) (node (lf 8560118009301034123428) (lf 7896161321232462676012) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449747535) (lf 108863664357446) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 8781650055176219508748) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436219401) (lf 8855211858086892765208) (lf 8560289170271767347292) (lf 5436219401)) (node (lf 1080969475564880044) (lf 9372026955618059157562) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103972048137830297449857048) (lf 6493884492663606050824) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007219) (lf 8781641052375011262484) (lf 2007219) (lf 2007219))) (node (node (lf 981871590655615122) (lf 8855337961075482624028) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9224227824150620029082) (lf 9298240000213807661152) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018385) (lf 8707655911099364409352) (lf 53332690018385) (lf 53332690018385)) (node (lf 70926889361469) (lf 8560289133987883630618) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1335331) (lf 8486403086197690269736) (lf 1335331) (lf 1335331)) (node (lf 12953559225) (lf 1112516660705427468) (lf 12953559225) (lf 12953559225)) (node (lf 66527500754985) (lf 8559982881516640485388) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195149) (lf 13959364688) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3211631) (lf 108860241805382) (lf 1155205)) (node (lf 103915728511141) (lf 9371972904725949218860) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 1112511167710609488) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317913796782) (lf 693635715065659412) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 83418980732527781374738436) (lf 9150539907251877609496) (lf 1071986462277091436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 9298276011418640646208) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057693) (lf 7305577260705321746440) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564565) (lf 96767358402586) (lf 7852564565) (lf 7852564565))) (node (node (lf 10537361557) (lf 9150666010240467468316) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311925) (lf 9372081028500401651824) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 8117504215927661133832) (lf 15772475619) (lf 15772475619)) (node (lf 1139544861982818492) (lf 127554355527716) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 99517413499043) (lf 8412724196293774934056) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1112503467505221658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659657) (lf 9395961868) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244315) (lf 130856648556636) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2751668233) (lf 3277185) (lf 990906273405534288) (lf 2751668233)) (node (lf 1433647) (lf 7084387492795500675124) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 135805658841176) (lf 16443482325) (lf 16443482325)) (node (lf 62129722695761) (lf 7305703368091958116372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309060) (lf 9150666008041444212760) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466519) (lf 9150666034429723279432) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 8117261021547782684680) (lf 139103322218653) (lf 139103322218653)) (node (lf 974951) (lf 8781442897289941483546) (lf 974951) (lf 974951))) (node (node (lf 8117414155484147122316) (lf 6420241649148895789096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472885) (lf 936847137911209992) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132901) (lf 990866693402886152) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841393) (lf 8117504231320823922724) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8412526040113757855876) (lf 9298239969427482083368) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 48933703852041) (lf 13289021510) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 846753701665669132) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 8191246178216592326704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 81000834017453136196747268) (lf 7822131139562495524888) (lf 8781695128555888640080) (lf 81000834017453136196747268)) (node (lf 62126769446953) (lf 9298167918430513791028) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769431) (lf 1062977067421630568) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507057856689) (lf 8781541973183208931348) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573028832560988180) (lf 7895981168451274506268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 8855473100950141190230) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424395685918) (lf 103363220307976) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 136905708339384) (lf 8191291202118238208026) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14966841503) (lf 8855247895680004816936) (lf 14966841503) (lf 14966841503)) (node (lf 12953575599) (lf 806234502648332300) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 7674512144379207122956) (lf 131407143526599) (lf 131407143526599)) (node (lf 70926621089857) (lf 114361826410556) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 97318121824421) (lf 7379535393577343860780) (lf 97318121824421) (lf 97318121824421)) (node (lf 876621) (lf 2023552) (lf 876621) (lf 876621)) (node (lf 139104127639781) (lf 8707800028486463782924) (lf 139104127639781) (lf 139104127639781)) (node (lf 3211601) (lf 8560280138883256778800) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 8781650074967428808752) (lf 548869)) (node (lf 128104447402121) (lf 8855301941074556616748) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233317385855844362) (lf 1112511165563125808) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 139104396091565) (lf 1044912086343942156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11544002701) (lf 7379454317788934766616) (lf 1044956066809086040) (lf 11544002701)) (node (lf 106114751783085) (lf 9372026952319524274228) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332425) (lf 135805256335464) (lf 53332287332425) (lf 53332287332425)) (node (lf 8892402629997261095088) (lf 8560226080294565445652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393353) (lf 8855247889082935050268) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 9298239994716249522262) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 122054918258696) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599003) (lf 990876586591584282) (lf 16980599003) (lf 16980599003))) (node (node (lf 15100797081) (lf 7822284270745919422504) (lf 15100797081) (lf 15100797081)) (node (lf 17114325179) (lf 1112492471449255948) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 8707529812508821061644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 116061638501487749844697152) (lf 129754989428796) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 8781641074365243818044) (lf 1409359877)) (node (lf 1417261) (lf 8855401020266358947884) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 1112516664597741638) (lf 6510223439) (lf 6510223439)) (node (lf 110621361578709332567638062) (lf 8781713105571002810380) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403094675) (lf 7822284261949826400280) (lf 1044956068419797084) (lf 10403094675)) (node (lf 1482931) (lf 8486466149786613104704) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 8117197971152999383048) (lf 14967087323) (lf 14967087323)) (node (lf 2056419) (lf 999880489727410196) (lf 2056419) (lf 2056419))) (node (node (lf 15944730714125) (lf 8486466129995403804700) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026797) (lf 8855473108646722584676) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313297) (lf 8560136001704948105224) (lf 70925010313297) (lf 70925010313297)) (node (lf 139105067180221) (lf 8781695098869074690074) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1351717) (lf 7896161319033439420456) (lf 1351717) (lf 1351717)) (node (lf 15369674953) (lf 98415686975500) (lf 15369674953) (lf 15369674953)) (node (lf 66527500738601) (lf 6493992581253686394892) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490065) (lf 130855843250256) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3391859) (lf 990900778263347270) (lf 4764803079)) (node (lf 130304007577741) (lf 9298239971626505338924) (lf 130304007577741) (lf 130304007577741)) (node (lf 981902380739747986) (lf 1071971072536854608) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 62129856946281) (lf 96766955749396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626131) (lf 9150548914451132366872) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 8486466154184659615816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105181121531399715726917660) (lf 8559955857719852957704) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16712114389) (lf 120956614574106) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386186389) (lf 9372080982320913285148) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810925) (lf 806229004821676040) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930430971941) (lf 936823497874341896) (lf 59930430971941) (lf 59930430971941)) (node (lf 69827243663455) (lf 7674638258362913259556) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 125905692598437) (lf 9371954888128416448552) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661167575174) (lf 846775147242684452) (lf 117661167575174) (lf 117661167575174)) (node (lf 136905372803301) (lf 130851279847436) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 14899216478) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261243017) (lf 1144046255204073539) (lf 114357799944272) (lf 110512261243017)) (node (lf 16040583343) (lf 8265006135112823734324) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 1062970470351863900) (lf 1761367) (lf 1761367)) (node (lf 70926084153425) (lf 8707655917696434176020) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10671562903) (lf 9372080980121890029592) (lf 10671562903) (lf 10671562903)) (node (lf 2023591) (lf 8265105231896812109908) (lf 2023591) (lf 2023591)) (node (lf 1135028616763703452) (lf 693629117995892744) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023639) (lf 8781496940485470027802) (lf 2023639) (lf 2023639))) (node (node (lf 1302683) (lf 8486276985408123666472) (lf 1302683) (lf 1302683)) (node (lf 139100905906333) (lf 999897532694511624) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901)) (node (lf 70927023808577) (lf 103365904662576) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745419427) (lf 7084333445201925619756) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 2023512) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 891789697939456012) (lf 16846282987) (lf 16846282987)) (node (lf 3211591) (lf 8117504237917893689392) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3195229) (lf 7674737350748855124028) (lf 548871)) (node (lf 101716168319113) (lf 7896107278036934131756) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315529805) (lf 1112519961656279088) (lf 7315529805) (lf 7315529805)) (node (lf 1135039063399415980) (lf 8191345237617185357836) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1294470) (lf 8412471985918548705304) (lf 1062971565098647640) (lf 1294470)) (node (lf 106114751766697) (lf 9298059835337991585850) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526963769417) (lf 135805524770924) (lf 66526963769417) (lf 66526963769417)) (node (lf 958563) (lf 990873288056700948) (lf 958563) (lf 958563))) (node (node (lf 85232590831888008332066826) (lf 8855274910680699322396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 9150612004428334268512) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479582) (lf 9127854088) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17114816699) (lf 1071941381092212762) (lf 17114816699) (lf 17114816699))) (node (node (lf 15101075613) (lf 8486367057400671240232) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 1112503466565697548) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 6493947545257412608012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 13288276038) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3178861) (lf 8191291226307494019142) (lf 2483200005)) (node (lf 33538393350157) (lf 8486511174787770613804) (lf 33538393350157) (lf 33538393350157)) (node (lf 131956429430984) (lf 108863664685126) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192090799) (lf 6936669407425293664276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 7896107267041817853976) (lf 8707908159957497610334) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9150593972437638709312) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 8781280757807751200776) (lf 14967070931) (lf 14967070931)) (node (lf 1859763) (lf 1062930884510711828) (lf 1859763) (lf 1859763))) (node (node (lf 51129237069837) (lf 9298167905236374257692) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 9150666050922397696102) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321437) (lf 8117459179931387346952) (lf 15101321437) (lf 15101321437)) (node (lf 139104664395965) (lf 1071941382300352538) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894341157) (lf 8265105207707556298792) (lf 55528894341157) (lf 55528894341157)) (node (lf 14228717700) (lf 891811142442729492) (lf 14228717700) (lf 14228717700)) (node (lf 62129453998121) (lf 8191093036038052151308) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 15570108504) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 999907977518104646) (lf 13355786375)) (node (lf 130304812884109) (lf 9372080991117006307372) (lf 130304812884109) (lf 130304812884109)) (node (lf 51133264076821) (lf 120958292295768) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926084202601) (lf 9932832788) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136316053) (lf 9298167903037351002136) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515699) (lf 9371909869724328706120) (lf 1515699) (lf 1515699)) (node (lf 139103322218715) (lf 6051225685288554807304) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549813) (lf 7305703371390492999706) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312397) (lf 8855211861385427648542) (lf 10537312397) (lf 10537312397)) (node (lf 95509714816837451367415836) (lf 12013600776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638241507) (lf 1062924286098604040) (lf 15638241507) (lf 15638241507)) (node (lf 140203773386943) (lf 8707655926492527198244) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229502117) (lf 9298185926231953539112) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 999897534573559844) (lf 48933703852103) (lf 48933703852103)) (node (lf 136905372803273) (lf 792710506137124876) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211569) (lf 15838740588) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7379454317793297612932) (lf 7084252369413516525592) (lf 8781641085360360095824) (lf 7379454317793297612932)) (node (lf 3288719401) (lf 9298059832039456702516) (lf 3288719401) (lf 3288719401)) (node (lf 1108003719927611542) (lf 1044957171353976926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507192107241) (lf 8560136008302017871892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642899) (lf 8412471988117571960860) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 9150593983432754987092) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 7674584199774221926408) (lf 69825498701911) (lf 69825498701911)) (node (lf 66527500640313) (lf 8191246166121964421146) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1564831) (lf 9371720700947792756776) (lf 1564831) (lf 1564831)) (node (lf 9298023808194401632412) (lf 1062947927477813256) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731273482311) (lf 1062924287440945160) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926889590897) (lf 120958090969136) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15503515783) (lf 7379508371979579588652) (lf 15503515783) (lf 15503515783)) (node (lf 15638077641) (lf 16577708126) (lf 15638077641) (lf 15638077641)) (node (lf 110016824881924623630630956) (lf 8707754992490189996044) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342663) (lf 8781587024572645507120) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 8707755018878469062716) (lf 1106053)) (node (lf 128105521225897) (lf 9150485875051465343020) (lf 128105521225897) (lf 128105521225897)) (node (lf 7315496973) (lf 1044938479656304700) (lf 7315496973) (lf 7315496973)) (node (lf 62129856929895) (lf 990868892426141708) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288440841) (lf 7822194189957278826520) (lf 127551939608664) (lf 3288440841)) (node (lf 864788446912544936) (lf 9371954898024021098554) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 103972048137830297584173128) (lf 5682227753418909384712) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056437) (lf 8191345242015231868948) (lf 2056437) (lf 2056437))) (node (node (lf 120407194837147) (lf 8855301932278463594524) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 9298194964217533874272) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690051161) (lf 8117360100739585015816) (lf 53332690051161) (lf 53332690051161)) (node (lf 2072701) (lf 8707854079378573721626) (lf 2072701) (lf 2072701))) (node (node (lf 123158188507292) (lf 7822320299542938452008) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575613) (lf 999897532962947084) (lf 12953575613) (lf 12953575613)) (node (lf 62129454243913) (lf 693631314334793740) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260681) (lf 129755660517446) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122437) (lf 3309933) (lf 936857582734803014) (lf 1122437)) (node (lf 59927477723173) (lf 8486529189186280128556) (lf 59927477723173) (lf 59927477723173)) (node (lf 131956429430984) (lf 990906279244038224) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773485231) (lf 8117261028144852451348) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 9371846792941266337816) (lf 1071978765695696990) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 9150666030031676768320) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846119067) (lf 81372987424776) (lf 16846119067) (lf 16846119067)) (node (lf 8121131093) (lf 8117306067439661121562) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569877) (lf 9150611967044938924060) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 9372081023002843512934) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779)) (node (lf 1139548161054572732) (lf 114360215797796) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274414894044227608580) (lf 9150548923247225389096) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 1112518860265586708) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 103363488743436) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490073) (lf 122060555403356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 8781713137456840015942) (lf 13355901063)) (node (lf 1062952877965025420) (lf 8486529190285791756334) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832804051) (lf 129754385449048) (lf 14832804051) (lf 14832804051)) (node (lf 70926084202545) (lf 129752305074196) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7822230220957885309074) (lf 9150611964845915668504) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023609) (lf 8855473093253559795784) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 7305604282303086018568) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298276040562678857908) (lf 8191147086930162090010) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14832345229) (lf 9150666011339979096094) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472891) (lf 846775145363636232) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789605) (lf 8560280116893024223240) (lf 15369789605) (lf 15369789605)) (node (lf 1148553160883421374) (lf 8117459195324550135844) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8412490009117514285188) (lf 9298194933431208296488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 98417297588260) (lf 48933166964745) (lf 48933166964745)) (node (lf 9150634525732254580904) (lf 8707655913298387664908) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506491) (lf 7674737344151785357360) (lf 3506491) (lf 3506491)))) (node (node (node (lf 221195) (lf 8855139800492854706200) (lf 8781650092559614853200) (lf 221195)) (node (lf 4362477613) (lf 8412724202890844700724) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 1071978769118249054) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507192074417) (lf 8191246162823429537812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 48929945346057) (lf 6641602571436743295004) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120639529) (lf 8855446079352376918102) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 8781388844198808289288) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1121531563521933496) (lf 891797397205205018) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12819095707) (lf 6862999535715749363752) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 135798813884424) (lf 4228341791) (lf 4228341791)) (node (lf 128108608643271) (lf 6493920523659648335884) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889525313) (lf 130853695766576) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 57727112224777) (lf 9297969755648862617644) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 15973376110) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 110016824881924623227781164) (lf 8117504218126684389388) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3260747) (lf 1062946276331159600) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1044938474623008828) (lf 1335431)) (node (lf 8560081976655523119240) (lf 8265096202707324796972) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6375989319) (lf 135802974306374) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 999876091680899084) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 149538950479884) (lf 9150359763266782461976) (lf 8707863122861712195676) (lf 149538950479884)) (node (lf 1080969475564880040) (lf 8855337980866691924032) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1794139) (lf 6936606350433440595976) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 990873290472652820) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952629915) (lf 9150485866255372320796) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126003273486450842) (lf 9372026976508780085344) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329689) (lf 8781442887394336833544) (lf 70925010329689) (lf 70925010329689)) (node (lf 68726792364093) (lf 8707863086577828479002) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11208532131) (lf 8855337967672552390696) (lf 11208532131) (lf 11208532131)) (node (lf 12953559217) (lf 1062947927746248716) (lf 12953559217) (lf 12953559217)) (node (lf 57731273269289) (lf 8707556834106585333772) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244301) (lf 120960238452816) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 8191345269503022563398) (lf 11074183301)) (node (lf 97318390243469) (lf 8855473077860397006892) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1044949474772582480) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374702) (lf 90169885884436) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 83418980840616371656237074) (lf 9371900836136794882072) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702591025317) (lf 9372062987713613070400) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718556701) (lf 7674512142180183867400) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 103364428267546) (lf 7852564533) (lf 7852564533))) (node (node (lf 10537361549) (lf 9298239962830412316700) (lf 10537361549) (lf 10537361549)) (node (lf 35738221912093) (lf 9372081032898448162936) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 8191291192222633558024) (lf 15504007331) (lf 15504007331)) (node (lf 2089087) (lf 129753378816036) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565667) (lf 8486511172588747358248) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 999897533902471194) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659625) (lf 120955675049996) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277083) (lf 14764998748) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4899282953) (lf 3309953) (lf 999913472794493008) (lf 4899282953)) (node (lf 11879702695) (lf 8264979113515059462196) (lf 11879702695) (lf 11879702695)) (node (lf 14832803989) (lf 12013535320) (lf 14832803989) (lf 14832803989)) (node (lf 62129722695729) (lf 7674638249566820237332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 9298239960631389061144) (lf 1237015) (lf 1237015)) (node (lf 1564839) (lf 9298239987019668127816) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 8191047997842755108872) (lf 139103053717661) (lf 139103053717661)) (node (lf 974935) (lf 7305757414586021543962) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 7084324435803647606824) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 1112503466297262088) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443580645) (lf 8560289124092278980616) (lf 16443580645) (lf 16443580645)) (node (lf 70927023841377) (lf 8707800041680603316260) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 3154452519) (lf 9372026945722454507560) (lf 3154452519) (lf 3154452519)) (node (lf 57729796874249) (lf 16577511494) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 8117414146134136815628) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 8560181059691454447664) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95118293049477) (lf 7895918115857467949080) (lf 1044949471350030416) (lf 95118293049477)) (node (lf 7583703081) (lf 9371954894725486215220) (lf 7583703081) (lf 7583703081)) (node (lf 53332287348761) (lf 1112518865902731368) (lf 53332287348761) (lf 53332287348761)) (node (lf 132507057660081) (lf 891794098670321684) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893333) (lf 8855211860285916020764) (lf 10268893333) (lf 10268893333)) (node (lf 16711622837) (lf 9150621006130030886998) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 108860778528776) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389615675) (lf 8560226083593100328986) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671595673) (lf 9297969753449839362088) (lf 10671595673) (lf 10671595673)) (node (lf 12953575583) (lf 12013633548) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 666609716570521612) (lf 131407143297191) (lf 131407143297191)) (node (lf 70926620958785) (lf 12617187388) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 92919941079177) (lf 8855274919476792344620) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 1112497971423395888) (lf 745551) (lf 745551)) (node (lf 130307900350637) (lf 8781587004781436207116) (lf 130307900350637) (lf 130307900350637)) (node (lf 3244369) (lf 8707854091473201627184) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3227993) (lf 8707908134668730171440) (lf 90119)) (node (lf 101716705222821) (lf 9150449846254446313516) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 1112516663121346608) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 1062926485121859596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 94568470126724) (lf 7822176175558769311768) (lf 1062970465587003480) (lf 94568470126724)) (node (lf 132503030849709) (lf 8265006138411358617658) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 1071986465699643500) (lf 66526963769429) (lf 66526963769429)) (node (lf 1085498367919390896) (lf 8707800032884510294036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 828746454143238280) (lf 9150395794262824747036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622825) (lf 9372026971011221946454) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 127552476479496) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980598971) (lf 999883785980543002) (lf 16980598971) (lf 16980598971))) (node (node (lf 15101075615) (lf 7896071247040891846696) (lf 15101075615) (lf 15101075615)) (node (lf 12819226783) (lf 891811141905858572) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 8781316788803793485836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162371) (lf 130854501072956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 8781695117560772362300) (lf 2483101701)) (node (lf 33538393350181) (lf 9150548925446248644652) (lf 33538393350181) (lf 33538393350181)) (node (lf 7583965257) (lf 1062958375723958342) (lf 7583965257) (lf 7583965257)) (node (lf 110621361578709332299202606) (lf 1062926486464200716) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161191059) (lf 8265006119719660945432) (lf 8781713149551467921500) (lf 14161191059)) (node (lf 1532083) (lf 8855401031261475225664) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 8190984947447971807240) (lf 14832853203) (lf 14832853203)) (node (lf 2056403) (lf 8707908119275567382548) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025429) (lf 8855401011470265925660) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026781) (lf 9150621013826612281444) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010280529) (lf 8781496930589865377800) (lf 70925010280529) (lf 70925010280529)) (node (lf 139105067049149) (lf 1044919784536080410) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 29139809902627) (lf 8265096200508301541416) (lf 29139809902627) (lf 29139809902627)) (node (lf 14295834757) (lf 135799082319884) (lf 14295834757) (lf 14295834757)) (node (lf 57731139051561) (lf 7305649320498383061004) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178773) (lf 13959692368) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122439) (lf 3252619) (lf 8560289158177139441734) (lf 1122439)) (node (lf 103915460010125) (lf 9372026947921477763116) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1112519963803762768) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 103364025614356) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108525670547) (lf 9371909843336049639448) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 8855401035659521736776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105181121517887267174711324) (lf 8707529810309797806088) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16712114357) (lf 122056126218266) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186381) (lf 7379454321087469649950) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810909) (lf 1112473779482869768) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134568226422340206628) (lf 990866690986934280) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 69826438225983) (lf 792723700276658212) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 125906229469349) (lf 8486529186987256873000) (lf 125906229469349) (lf 125906229469349)) (node (lf 126457260597382) (lf 891811143516471332) (lf 126457260597382) (lf 126457260597382)) (node (lf 132506789388489) (lf 9396289548) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195173) (lf 129757942218856) (lf 3195173) (lf 3195173)))) (node (node (node (lf 756688309476966532) (lf 1144050653250650179) (lf 8191345275000580702288) (lf 756688309476966532)) (node (lf 1071961176731410598) (lf 8855301945472603127860) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 52232775721031) (lf 1112518865097424988) (lf 52232775721031) (lf 52232775721031)) (node (lf 70926084153393) (lf 8781442893991406600212) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10268893319) (lf 8855148809891132719132) (lf 10268893319) (lf 10268893319)) (node (lf 2023575) (lf 8855401042256591503444) (lf 2023575) (lf 2023575)) (node (lf 1135030266232471708) (lf 90169080578056) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2039929) (lf 7674737332057157451802) (lf 2039929) (lf 2039929))) (node (node (lf 12819095707) (lf 8855211866882985787432) (lf 12819095707) (lf 12819095707)) (node (lf 7084401006900703232156) (lf 1112511162878771208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547813) (lf 8781695088973470040072) (lf 16443547813) (lf 16443547813)) (node (lf 70927023743073) (lf 108863462883376) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15503515811) (lf 8855220876281263800364) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035271) (lf 14765416540) (lf 128107132035271) (lf 128107132035271)) (node (lf 1126030764565946594) (lf 8117459182130410602508) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3227975) (lf 8191291214212866113584) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3244381) (lf 891816086218522684) (lf 286739)) (node (lf 128105521160357) (lf 8412616112101741101100) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436448781) (lf 891816092325429308) (lf 5436448781) (lf 5436448781)) (node (lf 1135037413930598572) (lf 8560280119092047478796) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1425542) (lf 8486258962213521129496) (lf 1071978764487606360) (lf 1425542)) (node (lf 132503030833321) (lf 8265105217603160948794) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287234073) (lf 130853897240686) (lf 53332287234073) (lf 53332287234073)) (node (lf 958547) (lf 999880487445659668) (lf 958547) (lf 958547))) (node (node (lf 85232590957988797898440714) (lf 9297996768450533867548) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 9371972933313251541088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446814) (lf 7305703361494888349704) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16846250171) (lf 84670985994266) (lf 16846250171) (lf 16846250171))) (node (node (lf 15101075609) (lf 8855301938875533361192) (lf 15101075609) (lf 15101075609)) (node (lf 70922862567473) (lf 98415686647820) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731273498697) (lf 6936669403027247153164) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178761) (lf 120959567364166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3195245) (lf 8560226107782356140102) (lf 9463472261)) (node (lf 59927477755949) (lf 8855446056262632734764) (lf 59927477755949) (lf 59927477755949)) (node (lf 15034097864) (lf 135802974634054) (lf 15034097864) (lf 15034097864)) (node (lf 132507192058031) (lf 7305604288900155785236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 8855337958876459368472) (lf 1044957167931424862) (lf 1220629)) (node (lf 33538661720085) (lf 9298167925027583557696) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846151899) (lf 630578723212591112) (lf 16846151899) (lf 16846151899)) (node (lf 1728691) (lf 1071938083765469204) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569883) (lf 9371954881531346681884) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 9372026979807314968678) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321425) (lf 8191246156226359771144) (lf 15101321425) (lf 15101321425)) (node (lf 139104127525053) (lf 96768029491236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88253503491431971867082756) (lf 8412679160297501147176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15302459524) (lf 936847138716516372) (lf 15302459524) (lf 15302459524)) (node (lf 66527500509225) (lf 8781388846397831544844) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 15838576728) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3219847) (lf 8707908146763358076998) (lf 1237127)) (node (lf 846773498580074636) (lf 8412580084404233699374) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544200349672429731860) (lf 135804584968280) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856913489) (lf 120956211920916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136348821) (lf 9371954879332323426328) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 8855446071655795523656) (lf 1564857) (lf 1564857)) (node (lf 123709890977949) (lf 84671522357256) (lf 123709890977949) (lf 123709890977949)) (node (lf 16443547861) (lf 7674638252865355120666) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861589) (lf 9371720695450234617886) (lf 12684861589) (lf 12684861589)) (node (lf 95509714830349899516968988) (lf 16577003528) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108474425509) (lf 1071931485487562760) (lf 128108474425509) (lf 128108474425509)) (node (lf 1148555360443678942) (lf 8781442902787499622436) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125906229436549) (lf 9371972902526925963304) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 1062947929356861476) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803241) (lf 8117360102938608271372) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391797) (lf 15972958318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294652502150) (lf 7822122132363240767512) (lf 990906275821486160) (lf 900812294652502150)) (node (lf 62125695688745) (lf 8855392017465150701620) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553853078) (lf 1112516666208354398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507192107217) (lf 8781496937186935144468) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429708439) (lf 8486258964412544385052) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 9150666041026793046100) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001951) (lf 738665111585325064) (lf 53332690001951) (lf 53332690001951)) (node (lf 113643749955258445950943288) (lf 8560181047596826542106) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1826975) (lf 7084333443002902364200) (lf 1826975) (lf 1826975)) (node (lf 9298023808193998979228) (lf 1071955126732570632) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029942616135) (lf 1071931486695702536) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889590881) (lf 122057602613296) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1384489) (lf 8264952087519248678956) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 15570722920) (lf 14027399305) (lf 14027399305)) (node (lf 110016382146554406048989228) (lf 8781541968785162420236) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162443) (lf 990888681219489840) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 8781541995173441486908) (lf 1204357)) (node (lf 128104984289417) (lf 9298059827641410191404) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 936857586157355078) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 8560289126291302236172) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435924489) (lf 7895981166252251250712) (lf 129750962896984) (lf 5435924489)) (node (lf 8855301943827497320616) (lf 9150620990736868098106) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 103971162662587912732344344) (lf 6051162634893771505672) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007267) (lf 8560280123490093989908) (lf 2007267) (lf 2007267))) (node (node (lf 120409073885339) (lf 9298023790048298139676) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 9371981940512506298464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051153) (lf 8191147077034557440008) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889492573) (lf 8781641055673546145818) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123158188507288) (lf 7896107275837910876200) (lf 123158188507288) (lf 123158188507288)) (node (lf 12953575601) (lf 1112511163147206668) (lf 12953575601) (lf 12953575601)) (node (lf 62129454243881) (lf 8117261023746805940236) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326217) (lf 130855172161606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 999907975236354118) (lf 10000375941)) (node (lf 59926403915789) (lf 9150611975841031946284) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 1112510068198965328) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 8707556838504631844884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 7896161310237346398232) (lf 8781713156148537688168) (lf 46732801187861)) (node (lf 103916265447589) (lf 9298239982621621616704) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 6493920521460625080328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131061) (lf 8191093043734633545754) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569869) (lf 8855473069064303984668) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 9298276037806919712880) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772459235) (lf 891787501600555016) (lf 15772459235) (lf 15772459235)) (node (lf 1139548160517701820) (lf 11006574628) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 95119098552483) (lf 9298122875837170237480) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687899719) (lf 1112485875318915098) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205353373736) (lf 108861046964236) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162395) (lf 127558113624156) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 1062958372301406278) (lf 13356032135)) (node (lf 1062952877763625100) (lf 9150611976940543574062) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510330785941) (lf 135805524607064) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856716849) (lf 130851816718356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230218758660702340) (lf 8855473066865280729112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 9150620998433449492552) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 7674539163777948139528) (lf 139103322218709) (lf 139103322218709)) (node (lf 991351) (lf 8560081968405024210970) (lf 991351) (lf 991351))) (node (node (lf 14832607389) (lf 9298239963929923944478) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021037) (lf 891811141637423112) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081112293) (lf 8707854069482969071624) (lf 134706081112293) (lf 134706081112293)) (node (lf 9408965512754617893054) (lf 8707755005684329529380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 9371981909726180720680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 12013928496) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 8781442889593360089100) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277117) (lf 891809489148756016) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1155085) (lf 9150287705672744402968) (lf 999913475076243536) (lf 1155085)) (node (lf 7583703085) (lf 8855446060660679245876) (lf 7583703085) (lf 7583703085)) (node (lf 48934106603545) (lf 1112519964743286878) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507191877809) (lf 8560181044298291658772) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945329673) (lf 6862963500321660567580) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 9150593984532266614870) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 738665114269679624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 136905708437688) (lf 936833390794637338) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14966579355) (lf 7084360464600666636328) (lf 14966579355) (lf 14966579355)) (node (lf 8523341883) (lf 806229005090111500) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 6936642381429482881036) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926889394241) (lf 11812208688) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 57727649128457) (lf 9371756731943835041836) (lf 57727649128457) (lf 57727649128457)) (node (lf 647245) (lf 16577839214) (lf 647245) (lf 647245)) (node (lf 139104396091627) (lf 8191291194421656813580) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342667) (lf 1071953475720118320) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1071960072789884988) (lf 1335443)) (node (lf 8560118005452542083208) (lf 8855392013067104190508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449731143) (lf 990900781685899334) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 8707908114877520871436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 9371720692151699734552) (lf 8781650099156684619868) (lf 1204243)) (node (lf 1080969475564863656) (lf 9298059838636526469184) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6376104027) (lf 7305541231908302716936) (lf 6376104027) (lf 6376104027)) (node (lf 2023651) (lf 8560289130689348747284) (lf 2023651) (lf 2023651))) (node (node (lf 981886983818403986) (lf 8265096193911231774748) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126004372998078618) (lf 9298276029010826690656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 7305757404690416893960) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658419772) (lf 8781650062872800903194) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15235063971) (lf 9150485872852442087464) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 1112518859728715788) (lf 12953526449) (lf 12953526449)) (node (lf 66528037642341) (lf 8781343810401557757964) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260685) (lf 122059750096976) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3285391) (lf 8560280150977884684358) (lf 1220741)) (node (lf 130304007577765) (lf 9150620983040286703660) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 1112516665268830288) (lf 14698602707) (lf 14698602707)) (node (lf 1144046262788341934) (lf 7674584206371291693076) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 83418980840616371454885892) (lf 8265105198911463276568) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996881045) (lf 9372081002112122585152) (lf 103915996881045) (lf 103915996881045)) (node (lf 105181121531399715726983244) (lf 666607517547266056) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 7852433461) (lf 108861986488346) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684861595) (lf 9372026939125384740892) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311917) (lf 806221308240166920) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772442787) (lf 8560226073697495678984) (lf 15772442787) (lf 15772442787)) (node (lf 70927023824991) (lf 130852890460196) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 125906229436579) (lf 8855446054063609479208) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 1112516661644951578) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 122055186694156) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293467) (lf 127558247841886) (lf 3293467) (lf 3293467)))) (node (node (node (lf 79791760605869319544422404) (lf 1134999473395925003) (lf 1044949469739286608) (lf 79791760605869319544422404)) (node (lf 12819243183) (lf 8855274923874838855732) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206549) (lf 16576938072) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084186193) (lf 8117360107336654782484) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 2080579607) (lf 9372026936926361485336) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 9372026963314640552008) (lf 1564823) (lf 1564823)) (node (lf 1135030266232520916) (lf 8559982879317617229832) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2040055) (lf 846761398247063578) (lf 2040055) (lf 2040055))) (node (node (lf 52231030431771) (lf 7379472340983537303592) (lf 52231030431771) (lf 52231030431771)) (node (lf 139101174472877) (lf 98415418212360) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638241445) (lf 8707863076682223829000) (lf 15638241445) (lf 15638241445)) (node (lf 70927023841345) (lf 8781587017975575740452) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11745435815) (lf 9298275998224501112872) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745161) (lf 13960110160) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726115) (lf 8560136003903971360780) (lf 15906726115) (lf 15906726115)) (node (lf 3522881) (lf 8707755012281399296048) (lf 3522881) (lf 3522881)))) (node (node (node (lf 94568470126724) (lf 9150296712871999160344) (lf 8781713142954398154832) (lf 94568470126724)) (node (lf 7583834161) (lf 8855473082258443518004) (lf 7583834161) (lf 7583834161)) (node (lf 66526426882121) (lf 1071984266676387944) (lf 66526426882121) (lf 66526426882121)) (node (lf 132506789224625) (lf 936830092259754004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893321) (lf 9297933718055750565916) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 9298194958719975735382) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862875) (lf 114358336749576) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523833403) (lf 8707800036183045177370) (lf 8523833403) (lf 8523833403))) (node (node (lf 12953313437) (lf 7084387486198430908456) (lf 12953313437) (lf 12953313437)) (node (lf 17114341567) (lf 16577036300) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 8117234002149041668108) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 70926084087873) (lf 120958896275516) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 128104447402149) (lf 9297996777246626889772) (lf 128104447402149) (lf 128104447402149)) (node (lf 876623) (lf 936847140595564592) (lf 876623) (lf 876623)) (node (lf 139104127639725) (lf 936825696897597452) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260753) (lf 8781641067768174051376) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p31773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d342864071806604141068070a02713542044f578e0e0c62212cf79084a3d5c0918269236d3d5e2128f5707fe0fdc809915702ca3bc42f88833107e204401d816502de3bb41fe83f7232e3bac26285191de9455e1ff83fd07ee46ac046801522ae3bc477585f1106600dc41f8e2f1022131c2268ee8a2af04f40405013884a3d5c809815d006e0ffc1fb8f950be220b442687b722ae3922809c4251eae46740468091002a007412d808320260e3c7cc501384d20ffc1fb825119fa3e542f8882f1066213c41f87cd0fae0a041a781ef03ee0ab40eb855f1f2525f64c1832312f930463168408906b14642624425884a0ffc1fb91bb202a30446078dd9201a08c404a85f11a3e011c8ce808f02ba05bc0b6816502d6404c76e8421106a04940969017024639a480882630062040429882e922b606628ddc425237646fc0b681651b6e048c1348095026e04ac0988eeb19aa3b9c7178531008e00c4080819900ce0bfc1d051bfa3764674046801b1b6e048c04a8137025634b439d8cd4a37746bc8dd815d02ca36dc75f83ff07ee20d42f88f94a37b011c047483588020ff41fb882d106a213440e87b70f420434001807aa377467467e80951b6d44160919104a2af10041fe9156a373040403451b7810246d6042803904a146ce0f88da6a20b023400a80809eaf0894113822f220a3d5a8d8c83f0fad46be117822d1bd91e8e3ed87a2884b109420c816f1f21466e04c8de8901b213c40644258836466c21251ad809e11b28d5d197002a02328d4c83321d613128d3c4a50a19466e7bc822f1f2910961ff83f7233617c4419883f1022109404c809b07fa0fdc0468091233a006c00a8051009e327c69a8b571a3e2d648cb82651a5a0ba425f84c5026a111c0918cbb234b040c06951a38d961cca8d0c03b0abe0eba8cfc0a50e754676023808ca337026c04680471a65466605284b10235465e0aa8080a32b1b943708510a3270b643568580a32319d431d518f82ae06628c6c261011d1ef641f87bca31708ec14a5189a2da204a8c3c2ab055200828c2d0c70be1460e0828068a30338342908e02a2ff14846a4517d8aee0f8c1e3517b82de142a8bcd17922f6146c29090a0a2f745e4837851520ed45e628e85270a46419a8bbc1c9078d45d601f845d075945ce0b5816d05d145c601a83aea2df1054014807b218e17ba8b6c81d106945ae02083b0a2d3101c285462b8c5610228b3c0ed08d544ce370838522651d4e3708752a2cb0c1c1104317854e0c5a8b1c42b075d458622c86b0a2bf14b427147f78fee101218bc383062d1bde36f86f6a1ef1b7c87b4793908e1e4a8aec6df0b9a43fa37dc6df0df5456e17f8066a2b3213c41750df8dbe437a187c30921bd0a8e1518109061d215e151830e90ab215c42a5157814204328aac72f09c544ee08690c90f3143de2e890f690a710e423647e1902e21343fc47df8fbe1f84429512f8dbe0c1c89742b3a2760aca8a9c66b0cc2195483f51518dbe44ba8a7c6c90c021cc28a6c6a70e69452e1c4863aa2931b341635147826a365a159c2a10565451637087010e9d450e4288802a2830a941ad82f70d9a0b12425c6c90e691e363c6884a85930a941644849854a0bdc16247cf8f9e2122716ce2d025a39aa89fc6cd0e6944f636f86c705fa1bd289dd13701f544e642887b2a26f1f3c3d951358a6a160a3e7c8510f9d44ce3868752a26307ac3178584a25f1b0437a512d8d520ba23dac6d1058d1e363c687b485870a9416142c7854a0b1a895cf73046e36ca894c2391ec9449e3808750a24b038c0834487913a121c44a47ad907e1eb239dc4ab02350b0615282c08e6f1cec34a8736a2470a9c383831ca2431b94074843908d522ee36f86c31175447e3648739223b1a942b4511b854e0c5a37cc6df0df14466365873891c71b7c47149878dc6079c29e8580930b26444c384751309445e34a86a708c5264e4c989890ec6264237cc3070d8a1be288acab1163a1dec5905113956a2cdc3af8b38a223054422e84e0a21f029408d510d82aa442e01d8080a2130c14110482b820e00de0a6803701011e2e3c5882aa20f092c882c0390105440e17f822122030b741d050ff86061bea87ec03b075d43ee36f90f6a1f300ec04150f7860e1bea465c2ff060a065a414c82f109e20a211ec23d0105088e0f18584843b0874168822291770c1c37c48b9917222ec4628473119526ae18486fa91c70c2437c48c7918e26d44e084731355231e46389ad08ea269a463c47b090e269245cc8b7117e11d445c48b788f6121c45b48bd91c6231c23a88bca1eb07ac29a8580a1e71b0c37950f1811a023c035806901de0e1c18281c8a1df1314876c79f21d720fc40850e98d921ac2873c5dd0811439633e8432a1c712b435850e18ce610c286fc6c10ded085e10b806aa1bb01ac03490db860a086a3f1c84d0fc5436632585eea1af082403550d58cde10c2869c56f142143461c587012181433e33e8430a19b159430550cb81fe0ba2864c84d0f6d431e41a881d0f4143163ce87c9908e1f22861c5450bdd430637085030ea5072637181e305d106e60dc81c9004142fe0f58586a17b42f459685a113a542f62c5859113b11b760f1858085db0bb415081ad066e0ac236dc0e908d5080e10a820305d1070e36d86dd15f906de0db81c30041) (ReplayFast.packedGroup 6 0x1c1c1cb828102821cd2915c381050148a627b881b0fd1489e2b0860f0d960eca912c6cb0e69488e22a83b2a4431f8c3c7521f8cf61564305521d887a02b290dc0a10252043290cc0a1021905560aa8084a42f104438b86610be9485600d8068a427145426052118d9e15a20dac02d036a02fc2a184470765483e0268020a41b1fd4407520b844a43e22a7c19f0a9d443e09d910ea4131a9c23652078e22024412f810ea3ff01348ff51b7833a00828cfc133005201ea8c9c403098945be2aa85670d61459e01e9206a27700d40269208a2734324250810d00221e22878c56f05613d5e15889df8c4622de42087ea90bb00cc104806690b700fc22e83b290a30f8c8ba484f89461d2207ec0fd02060ba22a7c54f0ae61502426c26101211c863ef8720908f014c04945778aee0f1a109c05322f90806100821305d1210e029808c907f011c878483980e645ba3a4c02922751bc6117919e8ddf124445b46d78dae1bba36cc6d70de10ef636c874887730e8c1dc42b187460ef2086c07502190a8615082b0856b0a8415a43bb87460eea03dc07300f5209e09d89de90470a9c7ab47dba36e105c89c47c18fb61f023d8c7db0f611f4e42787d28f8f213c3e347c390461f0a3d2c8230f49209642188268d232144348481d90a2209240bc81d10b91f6640e87d8901320fc42d4807907e2022009c84700251fd642388068fcf211c3f34789909a1e223c3c84d0f0d1fce42688388fe3213440b44058fea10123f7c7f308091f4e3f884048f131fbc20242cb8fa60b2a009c78900251e1e3c38012861f1b7c18751358882459a893c6e1224d44c63719130a1ff1b8c89a50f38dbe43ca87ac6df21fd42fe37190f484471b8c111474f8dc21d3a18fc2a7063d0c76153831c8eaf1b843ab47518dc21d4237ac6df0de91bce36f86f28eab1b843aa40ad855602b2162c2a50589160e371858291771b8c85f45878dc6161a2bfc6e30afd0bb635e82ec8dbb1b8c36e45818dc616022c2c6e30b09068e15481a28db71b9436d44698dca11a2238c6e508e111ae372846a88df1b9423746a38d46464a2e5c5cb1175070e36b81c2907b189427c883d103720fc40d513b80e60494050913b00f548261f2806aa40f0ba408182bb01a14816020845b2407159c1d952018e822ce28ecc4a923b147fe1f28068a3fb05948ce51fb88ce10141dd87f1109e1f928fcc25d05d1210640e8840a3ef15342ae86b0a3eb0fd48ba51f387ea0eba8f8c165201a1cea8f7c7410c4945ee252852d22f5069e02f81a7017147a608091e901a547b62ed8624a3d715bc2d851e98036019a8f3c15523cb00bc04047978fb61e5a8e0c4dd2381478e3648732a3c31c7426241db841e0ba20e9c1db0032074a8efc05104c6023a8eec2f901a1476e21d84b6a3b3129c35851b7a36e107420f9074a3ab05748ce51d1a31217ca8e7c21905d146be1578f5e8f73213c3dc51ab84aa076a608c4b102ee30428cfc2311b691e6e427879a80df011c0375105838a0872840c041075d3046806811a93bf05948cf49ab8e161d4a472c71d0be1238604a8e1c908b277c4e1876313c520be1f68682902314bc21947d7808e00c403347cd9c061bac70b431b854e0e0c18d45c787fe0ff41fb871d10890d3e36f89aa863330440484281854e0c6a087c2a70631017608784171ef6043c20e841704d2475402e828102de059477d91af025e419a140d1d5220a0176087841d082e47640878417233a33fc8ea810f082e47448d583ff07ee420402e85f11f450176087841723aa024412d808d002a107c7d291d123b646ac8408265003a09a41fe83f7105e20cc427883f0f9a1f5c4088281069e07bc02d805d055a3e7426287371f4e171c1d083010606238446e87630c6223922e3ca09153e2adc128868b0b8e075a840d1cf20d61c6c84051db821e105c1c78fa688db1b9423651d5821e107420b91d523b305bc7cf51d7832a064c18083a0a3ab4674087841719fe043c20b91d3812a36e28e8c22f1f4546a621c86b0908b46a42f84691908a1a428e7c71d1f39473600e81d4a03300740e850158242403600d808c8f8b208c3e246358c6a10226ecc3f122e910962a185ee821f10940879015203240340878269239a46bc6ec51cda2ae02541f78d1ea01b043c80a8425201a406680887172031472e26091c9901a1fea8ccc1772331466e417884f0ff5403613491af021e403404c8dd8821f1094087919aa38f1e443d4c84f0f51043e88691c71bda043c8ab83ef012a34ca8e0d1c109bd471e212810f0e32455c6f883ef012a34da8e2c1df04cd470e01f83b2a383116c8dac45510a510b6339842ca35b142437280ef08d91eae42387aaa32b4654285808d087246b2087c425021e466e8cd90450e3a415a087c10f04d246be0aa91b5232d457e252915e90a7100420447b78dca214a200c5e50bc61ac2087c425021e100404c87b6a3371c6438d90408f6f40c438e902a880337b438e8de6821f1094087919b1f15043e8d7871508020ff41fb84a50a5a138c26f812302a2050422387b71bc639c477380290142043c03d47b782de467404c809b193d043e3cc879d109a211c3db87ab021e0cbc05f519b8832466a8dfc0991bd946ee0eb82bb05d146de89c9033084240b289cc41b0832412a401d1391005455e298842e8e9b)) (q (ReplayFast.packedGroup 6 0x3dca9b1d1291b654d069a08dc8a6c3055c1b64f31846e3cc29aec9ff26ba370c9afc2331e794d764ff82350472368a4ffd35d141227d419189fea6bb4d744fc832f13d54d76194833b13d13f4e0fb81f5178517d60668fd281cf006404040e381ce038c01045ed8bda0fec2fa535b82a2117401f80d8a6b318bc1e3535783e627229aac7bd0ffd152e2a591d8a6a703b40104ac388ce2b0a9a8c57b07914d3e37186e10c813f4e36982c69e8308e411b8f409ea33d447e982331e993d4611682291ea124de20c851b0851069e35b81a68b5b166c49b45a98b56165c56b45958b2a16a42d689d2a69b101c9a5c6e30dc218e29a4c055078d4d1e01e80d0a68b0f341e88d4a95db2bb49a283d307ae34e29a2caed20520f7c6944aed879e0f741ec8d2a917322e43778ae595ca11f423b8aec95cb2ba42448af68ddf122c377848315c94d0e2dd90fea57b00f406a80d3054a4af29a0cdd108ce373299fc5db08361e2299ec15d08ca13ea99dd0ed09814ce624f84190fa54cde034806b03be436a95bc02f256d0e0e08f838302354cd61208084a6670c1410f5185882a461403d5331873a0a6a997c1410e754cb60238068907f00d441f532b820a47e290dc4a124354ca61f790d4a64f113490953258f822052991c79900f54c86081839f03314c7e3a0892ea63b0594046531b85a2041a98cc2b901a14c5e02283baa62b011c8c653138c5e4c460f58580a61f12c408e41e58042461c0f282e88e0b1c0c382530d802a00740ec530b84ca15de0b6809087d70fac0268576a613172c37c83b0a60f14c421946d98d6e1b62982c053011d4c0e1c48631224d0dce3af837307212b4e06f848b15a302d407d499995a2267c4cd858d13312b4656985a50b362b42569cad70b222b4a980c5dd0c194bfe3808752906b127c41a52fd894a1022967c041259d4bee338863aa5a70e8c96952f98a2e10a297bc56f25eb16cc979c78b0fd54b5e292865308514a7601c9196a49745a4284838b0ea145862ee860887070e0c41150238cea492a40ec4070c151f2e40e87caa01f101c2704fd188c2458211ec67b007609142ac8fd0802733ec96b8f7b0026102c206823c9fa3021c1d984dd0c2108f611e910d1fa108f6886902280274b5c01b92d71ef6004c734910d004a4044885900f0a421134091813d01ee08f476e4013a5ae3dec1e5803b0026442a11ec4a101424a72009c123008a0e8c7238f7d047a465c01280f7027a3dfc75e8521089a1284009880f0981466609d9198a5e304b425084c0a5df43ac25f52ed8dbe174a936c6110c161c0c93652eb8ab2216a96bd2d719f54ba633d85590c22082c974914103a54ba6105823f053d48be2ac922ea44701049029222a5cf05bc04652d7a5ae3dea202d213093e1012972c6ab0bcd4b8e020855f07654b8612d8090a5bf137c96ec5e10bbe116c22a86b0a5b7376c07b8d76a5b303dc05d52d7812e36d296ac7890ff1408e91f9022a5a743c42ed87eea5a30574426423d9eca08f479852cf8aca47ca966c7e70ff94b2e8c6805125894b2625087d28fef02843fb52c782de2132962c84d04c245cc1cf820705294b0e29a83c6a583006c03652bf8bba18f2386c6d10e194af605182e882f305e404652bb8036035a95cc4af095a4ac293fc4af08111fbe3f387ee8e1b073416146d787e249fa0a4c02f029202020d3c2f10dad004e05080750f261eac0d38012870b1c341c28750a56f091404152b5900e1fa2959c4b509664ac62a885610d6110168758404907f013441f52438f72490a957c48508e60eea956c55f03ad4aae2338ac6a55300ec11e52a787ca45d241fc3e5107d4a963d1807aa54703bc23750d98bb643628e7c205239d4a862108788907f0f1441f83c6a3f302348fc808ea53f0bec162529d89824a6e05d87b18f62205294cc26304ca0ba294bc17902f60ba28fcc38723f1435e019804721ad4a56220846ca52712742045223a44649ba948c4a509bd06fe0df8020821b128c086528f808212d4259916f076543c620f90f0a51b0e14386810ea51700740eb528980ae0ba222fc72908be139292ad2550d614a1e2b29230a50b159442d52838a3212fa940c7ab0f75495e3639256a4ff15648b8527188ce49c293ec56f158949ee17f821aa4f3034436980d2a4ef05bc8ce527588ce484c9319270a4e7477c8b9919ca4e3107c2b783b8a4df1784936c5df0d6149ae3759200a4d3034406986d30585499e36882c8a4cb00d42b2823f04120ecc0e981d50da600740338101020a0b12931c7e7101d498623383baa4bf476435885e10811494633685dd0ab6494292ec58124b71aac23552598c9a1bac3c0525785fa1bda92ac0a70889494e00f81d481b7159484040d581b6005c06a52518a9e4922140c4a909560a02927c5510ac20e948ec84e50bf61022926c4b30d61492e426826123be05b40b5917304060e7c14e52498c1248e63949238a21f059488752478702208a90cc125243148c62ee823f246149160be8842a487206427b51ff806a47fa100c20100cd49061f2856522e148fe12290f8a47b01042b283b28eaf0e143868756a47714d42c05239a3b2102291bc08d009e0ba291ac43908d548ce2ee92318ce2182a917c5dd0cda182a3fbc4a30fee1f0408647058e0a1022865c1052195484e24f9212a45b) (ReplayFast.packedGroup 6 0x527e0238033230d073e12f809106fa0a6a0dfc1cf037d494e00b9252a93b0a9415481d8a93714141e4549991760f9c2c0549784663cd2a4ad0ed00f505e60278178a927128409684c4a9231b84372816f0a21523e15f814f291b0e741b7548b880e18328fcc05123f15226029884302d647e2a43c6e30dca014c1e4548582ca0472a3cc23f0cf6156c10592ed03a60a94a3c5483825604c46584f879f0e3cfaa40c25f02da022aa3fc4a1093e3372a3ec41b082e34d28bfc51722fd3e1e1198f86a8f351e412e825f246e51ee1cf8215053d51e604780910532013c0b682028faf04043eb5477882e10646975475848651ce3978610a8e31b8c1e4546f84864f42a36c609080e137aa35c41b0c9e10a2a34c4a30f11519e0e9930d0512023aa32c67b27055136103944ca8c7128424f8efaa8c30aac153811ea8bf03ac0729346a8bb15bc3a08467160147c60a091f0a8b70834033524d896a4932a2cc0472371515e203860ea8ab1bac24d545382de0242a28c56f13bd513e236851095b31d0456c544d856e074aa25c6d1058551261b4813f063d48de8b9923682270da4089836ea5db1b8c9765447829e03f40c851ef884247ba9cfc56f0c9a1d04597535f87320a7a9a2c3f327314cfe11c939ea27301d489c51959086465235bd1450d6d0bce3b882f2a453107491449f9a6be27e296bc40d267d2b4e1778ad2a45b106c96b5129873a48b20d3c2f1034d3dce1e793449e830c847b94f3184623d022d4c231225116562ca85a88ddf03cc37743bd84723cc21bbc37707791b6617886d8a33f104c8cf53ef86b64fbaa22c03b075917d617d85f4a88703a43db454f8bc6153a89ac6e5226951061ce829ea87f12ac204543d87ce4e62a1dc52f21c950e6255814109c550de24f84f6a86b1c3c2f354338ea618f2a18c0fd01a1452e8a5863887d30fa48ab46dd8a6a16f436e542f894a138629684e0a2d7157c8b5542d87ca45c2a15c3ef22e150a625492b0a71f105c1e8938ea84f12ac0a584e4a84b04fc18881670231508e0b484b1027e046a126c24d010550862958432a83f144c21751b9806246e242ec10110b950761c38266a8370c2437b4217806a0fc410b51e9806247a2a0cc44d0981505e09e910a8187030c0105415899a1022a09c203053d504636286f2a81f104440691590982100c2f7485388aa132c429540d8a864202a05c3ed2813157c84054078746127c20e8788a1c30fb48705405888e2282860c63b0c7e0e2c2f290c0a8070f5c96954018a860eaa8f9c03f23e54ffe1f68559075d4ff601a83e507594fee88b9224a7f310e423453f7808e467401a83ef085e061403453f58a62138a950c49f25414fce1e790f0a7e30f5c878529f8bb619142f747cf80d617249c942a186ae491a0d3c2a10f9e069a930c0a5023146de02b91b68fbf1074930471f826604c469146b78eaa44cc1bf836c8d6704940948e1087231b4c066929e85e70bcc35983290dfa0e443ef871e8b9f173c87d42a18d6e0a829f7c2f727db1b3416153eb8606437a9f4c6eb1c3d4f9e11b8f34a7cb1b0437953e387121d529f0c4d907654f7e1b593dd87020c7a9edc3810c794f6688b936ea18b1b0c47141b3a18a06ca1dec6ff07794f5e17c86d1038e0b1a9eac2fd0d8e0b0a9e9c677260d4f46397860ca2ab055c8aa53cf882a01ea9e6c1291b290f0607883c10f6d4f2e1a790fb00dd4f2617182668f070e3c38d87828e5b1cb435853c3894a4f0a9e3c11901220c4413353c580a600829e1c52b0a19021e01c8086848f00e41238082810f091c04353c180a6210c1e2815d08ca13da9dfc2fb05814ef60d1802089f3014c40084f91082100c310533988164ce29ddc44d092d47268e484c4a773098498253b7846601ea96ad2d508514ed607b8884a39b00548e653b3883e4e3a4efc41f13be4e3a9d8c74116414ebe559876b16254eb629a857ea757017c8e380b8a443488402f53a9811e4e9e00a8082a31f0e748c753a582a6090403f41638152058c08d483d85f20b022b1c5630aa61ac2313c08d011e057412d883c89f320043fc88410fe213e427a815d08ca024c1e4825b0ad6189a9d1c18110854e8601a83b0a73f1c742ed9184a73b0bec0668106a2cf06748b3539b86be1cda8c8c26123214e6633c8430a72f177497e89ab081102161268084a4530f54022846724520eea9cac15d25c14e4e1f89170a7230f841d5538f808a0ac29c6c7150bd54e2e1f08430a71315442b091d909bd0fde1ff83f7046e17ba9c3c37b04cd4e16077846aa707156c308533b82ca210a944c3e107592b4699d807a94c71b2c231468f82de210a229c399040e0a7a227c4530d1e113a488c2ef15a1015602a9288914b05dc09048a180760eca228c01f0032035a21bc43708a121b6488886d016602c4531486d90da228405b88a4a703014c1e2537f81d211b29bec01525154dee01e80d726f3007c0eb5377a516019a95dc0312576019a9bac5e708114dce01a83b2922321b448180b512214dc60ac80d4a6df135c36587308a07140c9b6c38b0ea94dae23588b8a6d345bc9b3c04107654d7e19e83430662296a47bc8f713f223d419188f893f323dc193832d13d5266e11c935e8b5316a44cf8593133527a623583c891ef23dc4f4833913f14d965eb8bdf01362d327b9c22d2252))) (q (q (ReplayFast.packedGroup 6 0xc3409055b18ab20eaaa39c2430ab251caad7c41f08ce531c3a095ad8fd2206c27a5531905a17baa01c045083e500a952d2a5106d4efe1d1849f0fde531a98ac4112a614ade38b85eaa44315bc32283d703ea151497a93b291eb0f5c02281f5244243c217ac86b277e23d20fcc2f503f1435e09a8bdd8e3a132242ec49f2451080636682c882934c540a48bf70401085e375846715ed0526100948717ba052493b8201008e4adc86b82172552217463e8c5718e6564c2078b9e90bb0524104804710ba0804350869d0d260b8491e823f0aca49942319253073a1cbca6a831f26c14ade86b840d24ee0804ad695af17d9435e0a492770402521c86b8047042e0fbc95b55aba4de55320a4d31504022fdc10094870dbe1b8c3728047042e052493b95ab17222e245cd8b9708ce15bc57e86eb174d56ae100948717ba0804ad595b0ab671e2c2da55b1a4ee2fb2ad5c201290e011c10b95ab24ee4adc20795ad2b5f564c5f255ad8402011c10b8bf0a56f1b7c37186e5183230fc61d856f1866119c57e86eb1895052601a8047042e0804350869f0d260b9417392b7221615a40d188a10042031c2318149015956ae023821704021a7c34983ef2856433c2b452438946490c90c55a98266467c87693268403011c10095a7806a461aad2c41f0e82147423384faab4704ac9dbc02b276d56863d287dcab3f0abc53e559d8fde49c2100c047006a0804046532b8772185449b4201808e52040b5932b0401566e0159322ab33261c0d1925b0791565e29b85e70d2a15a2acacb21069e233a40fc6eb16311f063e0881eab270f3c32794d324e30f4c93854d38fce534a2d9c3cf0b6556462a28a34926724cc47881ab1209563e3538732ab1b27bc4b081ab1455562e2338af481d303a4237535f84864d7a0d9c131055e06cc03d4bb585ce48da5d9cbb517660ba2ac4cb7916ee0ba2ac3c1652add56165bf8b7d05d1560e3a08b06ab0326c457d85ab15f955fe019954aaafb15bc375864d165955ee20d84191c3555e63328e28aaef4efc0374a35946a258c2cd8a369dc304947705575990e3224174553f8cca54d28a6c1652a7d38d634c914c93d31abc35189e89c5b38b409581371c6955ce2f08750aae32104310556f8242046c09f810e8e5b1c9c396556d922624b43af892ea25b1a74896556b8d2e179a47fc33b11fd266e1de899a8bf717ec26f5569829e0afc1b3445788ae029c069499d8b2a2b6c56a859b1339520ea418cd3024a32e24cdc99b1f0951562919454aacf07ec8c5514985f245220fdc20703f60ba20b3c16706225282ab2c4a1098d558e1198f7aa5d308fc9745497a92e3dea0f4c1e503d20ba271ece47046638f2ab0ccfb0466339a919c48b091228c214cc67b0c22182c919829f0532177c9f588bb0ba5557e18793eb033149568bf8d530a3e356a22fc45f09ca1c8c92a555d89ae1822aadc2430c221cac93644e1894a05442705559826e5254aabc71b1069555623395538a3a1d0457c5551880e1392aa7c2331e755536397860ea8e719eca39554b854a0aa40e85549847233eaaa3d0df0dee1b1427251bb807a52c400e804f237555161f38430886b144c21a55438476052c929873aaa830594090553f827e0642a9ec09716dd54ee09b812b1df154e625b8408aa6f44f45028a470eca290a3a5c7190e95513611d944c9e7f08dc79f518b873a462aa9ac51f085154ce1b6914906cd54c638b874aaa5f055c1b5552da1d6131aa95c6a70e6154a6a59882caa4f2dac5b482e88bd7176c32385eaaa4b44cc1b555238dc218faa90c49f097d547e15c82e8aa3b007c00c80d8aa37100c25f55198c8e176ca8bc719026246123a5c6470e95545638c812b2309542e1ce950aaa2354440cc5513a2721e62a88c0e50329523e11d948eaa1f176c32485f0aa1b176c32485eeaa1708ec14f533f826e4cfa948c52b252153c604b8d1ca6470494a789322aa131e6c3fd8936aa0f011ca2d9272a9430504a50550582a2139aa42c14109565212a81c1330e2e4612a34c41d28d154060cf8020a9ff169449954fd83d61612a7dc2b7061553ae20d94eaa9f3025c68d480382ae139a21bc0fb100610da79ec2291e7953de02983c729eb4c140f5941ca9e70ae406a54f1884251a2a77c0f7025202ea3a6c52d094a1d32a76c6310c6e174aa75c5db0c4546268c485eca9d3023400d80d105ee0642a73c2bb01a953968cd8428a39f432c8e78066a9c70aec18554e18dca1b8428754dfa3be4c2c15282f7246d5376117871d0bd9536e0e080d4a9b3473c865806e8b6715bc2d954d78e3a04bc26252f988324be2a6ac165265d534e3fe8936a9a326fc13c8aaaa99f44d41e4545b80660414a2d54cd8852532e8cd85eca9930dec1d054c7808a1f7aa62c5db2541530e2ed841f0f111f4e2ed841f0fa553061bf8754a97f1c3c18e54bd833e1502a59c075296552ee38e874b8bb617c2389c74b0e2552e60fb8e1ea96f144c21454b582ee210aa59c4a125ad07fe0ff8428a7930b7c9e447f780ea1fdaa58c2a50552075a0a2c41708323f6a08fc145023d52be07282e8a95b195c33490b6a9570e0413354a984ca211a472c22f11c940560bb9014a94f44d401054a5801e02fa0ffd2d70ff1076e0ff81daa9471d0455c54a189560472a34c07528d15076421941d2609) (ReplayFast.packedGroup 6 0x11bab3dc1ab1e7559e695c85fd081159de2fb84088a1714bc0b781790a160242b3ac63d0c7207ac2c149eb87c200fc1d6842f13d64e02b39c03f2bdd599e1f39156ab930544ae4564fa98e498c99347c1a4361f04a1b5419814212840129418ac77128c914561588764dd29f6c0a1024e02ea285c4330a1611b41a4426584ca024a91dd10b21f23d460a9825093eb20b4a4c49eba2ee210a285c6a7095a3d4428643498a16143c2578f5086730ce44f58349068629a24f5c33914120d1c4f54339867a0d0419c89f4a2570be49f6501b854a0be41744a5b8b7648ea514c76916450d161a28f850e2e406a1a2c7190e36421a199c3450666296a4a7c7650ed227624a5c4e922f258524a4d12b1e5d13be2778a23129613cc51944ef89de2524276894e89df13bc2788a2894c30c9419f833714c158e6b0491132c722ae2b1bc55124bd56cead987eaac43111c25f4ce999d23d060f881f71e7533a669281f319d116a67a085a8ac131cf4b1d55f58eca58daaf9c0412c1156a602095f4aa1f08a4b1052b788224adaa86c4132b5151a61d19468a95b1034a865499881a543aa44c66329594be620592f888a708ec2294ae583d652621b8d48729110bce1b882f28ddf1bbc57255ed8aa6599aabfc1532bd9519602095f28d7f0104abf42b58d7e0ad241fd5a7107d1d360b8874ca52b08fca32517781de593a076c0ed25293106b028c408c4f1084313405580aa45da27cc42109f14eae01293aaa5a7107c96956718e121022a63c3d5298d23d601388f4a4fb0f4c93e5419889a4eec3d894eea777102c2909418a4d314549dd41c180de485493481c101a159be8ef930b246d53ae32494eaa77f0f549df566d8746530a2d4c5a91f09460e023918324e559ae1f891a0acd3094487c5667833e15ec98d517da2fa0054af756658d5615a2b31c639229626aab30c67f07da10c2b2fc6ab0d2e118ab2ed0f32822470a216c3ed0859596e1f09156acb319cc9835657807e4a22b2ac3ed22e9594e1e19349246959460c981950602041ab27c5012469485600b92149e7b08c479e564d854a0be48b9564b8e0e0c7ab24c101029e0642877c13321de467ab23c6eb07a62b6ab22c137276d22de45b96438c8a15bc2ed841f0c4549d61e992749ea318c41c487509e633cc47a85641a516099ab1fd639222658f6b1c963cac7758fc88996392c7558fe3b087690eb62aeab1ec775167958e63bd87652c7158ee3b08759156d58e63b88b3aac6f1d643b18aaeac6b0b6c357846aaa670b3c1ca83812a65496e9c08053078e10c4421808f01de496c989563387360662b18c63303d6576208fc4b5023d464ea1683e5009a4b0c8c9562fa3b2117ab16c543114158ae96e8408ac5301341e386dd00d5138622e84e0ac4f005402b923b075d589602894ab0121588e2ed84110c962392b0fc6c50de905de0bb850ca927150c8e15359a6b210c28c9d42d24224ff2547c843085e14049c04a718cde10ca0a3c4132925021e0a380868a7b011c04941e783ce14f42c145f3a32617ca4fcc6c5124710e423142b585de02d415a45c58b8a43ca485c923151e0cb453848f791ee27e44858901064a240a485c3370656242ab0ed61d2c3e2ab43b48b20ac4308cc7b2561f8ece1dfc55e561d8ef61de43b08ab0ac37147cb095619807a0afc0ec56179bba35dc0948d8eac2b5854844851720c9585628c851f20b5584e8bc909120ba1494841531b8bbe1502088c2e3263503ae0758111018e4872b08c65f1f114a2e0478387011901b6019928b00d9583e0a691e48883110407680ac92e71b1437b496f92e609fc139896e92e725cc138898ea55b010410592acac1b014c1e3560b854e0aac0b2813b0231582615296012be95816ad39605012e2d32b02d5a717e658142119364ac0f2e0404d8b3eac0b48fcb01c2d7059a0b6c16c9584ac0308fc105855b03a557fe15482a5007a075aafec41b185502160a98084a78b0aa415593c4a8c30504a3055fb8bba4bf2afcc21b00cd57b615382a5048257b2afbc13d23c957d616c82cd2afe57cc11f8220abe70aa4152856503ad57c634d86af0abe118c45055ef8ab20f8c1d755ed873a0d9a031cbd704522f02030c06300c20082af5c5590c1157a620184c6abcf00ec8c3557f85520a942b281d8a55b0aa415292ac84130824abf55b187c656c2af2c56907654bee13085dd25f5483e15482ab241d40562589014abc7245c197890aab4f011cad3546189565182af0c2a7054a5784af18a93064629eaaf1c2a7054a0ca419d8a5cabc30a9c1528a65150e0cbc55753bda4da1ca430852d780a64e041e391350af24ef2006c3dd07b63812003c007001a4b5aaefc6eb0f09047e0528315023d1d2e20a82390e9557761f19408abb711ac35392e4abb314ec2c055d788d6575635385e6aba7150c00990fca52714842144557a5261e222a5c5570a95574611193ad130e0752ae7d2ed24dd57363a095cbaae21faaaadc03f0ab219ec1d984592ab505660ac91752b93493c42d55c7a2ea216c2af83f4ab8b552c1058b98ab870fd487e55c188164ce43fd92f8ab7f052467355bd8fc61e9aaddc3f5075956e61da92ceab6f0fd4840538d8c92193c6b253158a864e32916c40b2459466e206922d23364c52a14c4a72851534e1e894d3298d4fc602293f0ab6b)) (q (ReplayFast.packedGroup 6 0x884a328b550d361bd45f795e1105557c634d86af006e44342314bef978a317433c8beeabc30b6416b82cd05b60254ac254f785b20b5c01c8266a8ef1a3c4f443f387e610ba62ecc5d2c060b5c01c82d904ce46f45eb809516993d4620a884e98bb00e435686a905b20b5c13385e7011e102400a919705ae00e416c82670122023c00a8081022a1aa4357816f096d304e13391bc979b0f84b06497f802a099c047497d8bb62fd24bbc2a7054a25dc197897e92eb0a9c152897d054e0a94194833b12e92f1601c8687174b17a44c5d60517bd258e1f090fc8ce70104a584039ab4e19cc34d82d905ae0b3435782db0dea262c134822100722d444b18b732a4e27345af850b08da2d5c37583d316ca14742338b8195ee10ac5644b778c5e4c12415cb730d5e0b6c4e68b5f0a1611b45ab86eb10562d924b1c269059a1a6c37a86af05b602545d28b9903ee27345c7850b08da2e1c3758b951057119c4da4039859a0b64339898b04d20884415803916aa258cb5c960504d20b5c16682a507422ddc3378c4917923dec01b838f175e0abc4bb4b77859a0b5c1d086a90d360a9c152873317023e124b1c67313160b3416c8269044220ac01c8b550bd200e413486730d521a6c16b82cd054e0a945bb96b90e660e844b18b8184a227fa4b1c5e9178a1514128896296ef09a46418b772d7230525bbc5e90d521a6c19087190e6609444b54b559e820b6416b82cd05b6549c0f98b4890570b3416c82690d361bd435686a905ae0b6c5e68569048e1ccc1d0882b16da2d545b995270e320e3c55d88ab8dd62d7a415c269059a0b5c5e6869b0d5a15a412383a10d521ccc16d8b7700b607dc13c8c83182a31ec38c882b11552dde13482cd05b208845e6803716ee2e025e6c60321f12e0613482cd0d361bd435682d70d5e0b6c2b48c8b2bce4434123805318aa118c1d08f8508da0e3c4c24b77859a0b64110869b0dea1ab435482d70d5e0b6c2f4868b0ad200ec88682470e62118c1d692890856142c23688c70ea6304c62e8719108900e601c94b09317262c5eb49cd87c253da4c5c98b0cee2f7a4c5c6730c861ab435482d905ae0b3416d84232c0a10342f4868b13164b1c8c6884d04c21d4c02981650b0619042ec89cd16e62cfca938b6516ae51dc5a280730a3e0e8c1e78b80939b58142068097174a2e645ca8b8716ee0f7420c953528d21fe24c5c6732c0a17a434d86a908461a2cabf87330d5a4aa42b482d9059a087c37a92c7231a213400a8053232e160c0418081052206044c595e107ea168c60a498bac0a17a434d86ad0ad20b64166821f0dea49545e68f510a8a07d44c58bf9139a1dc44e54f519906147c6364bcd979a147c5ea46738cea19b433995a716a22ffe01b910d221643e4af88f509703128c96a48a5854e0aac24e84a1114a2ee25a8d60717022ffc04b8b50ac0f5aec04c9606ad772e2c04a8b5aad73054c88556b7879a10a2b5acd15193604cc65b56b39daa049473056b18eb6250ab57c15d0a795ab63508462929325241158da280ff00bc03f56ab86fa0dec29e46b39d321acc78a4c638dc64bb44e48c62ad531dbc3ae8a4aa79b12ac25380ac9e7b3cf44a451f984ce024272fc2e523f135fe64d8dd303ea3692592cd7f1d02026472f4931926204b40948d88926338540928e9c91df35f49e68e0083c3077c0f0808e85470dd415145a58b4a2c9449a45a58b4a23b42c688ee8b4b166c2d28930ac2f1c1489f4855812a382a1bbc85506ed584e4b685a5147524763b7875d128523ae475891cac233dec09a812f1c61451e66d8ca50256348a770cb9716ce0254602494b9296584a4a2c763128924b6495892d0eb224ba716c59d18df1db43ac893e93a34bb46374999833a075249cc999127238b40998ee092732664b0b45af9f0a58447bd459d927a25043b089448b2b16744ce85950b3216bc4e845ad927216b4477859311e116b62d585ac927323cc49d8597127123ae47585990b5e23ba475c8eb0b3624622cec99d0b2a2cb42ce89d8923b2474479859d127126664cc91471ae204bc6bf5147824e451a4ccc1311c59169e3ac89c48b4726642c7d6a90b1e169c2d189d2ad535aa42cc859d13955aa64e385af164d42f64b085a514612c9649c859111e527264e490bd16522c9459356a786f2043ab52c0510119032e028825d0115030e06580c283ff10340ff54ef804a1134a7756a387da10bab50d31107915a7e375899ead3b00e4040569b808e019a90ac4650f8147762338a24838301bc90a91dd038153de9ac94f6ad3319343758b38ad2f17fc39b56958c62099ab49c5e508115a462918717028d20d638b88348bf74b742fd88a0a6b3014c9ac9304a6074a8cb3e52918dd62cb28cac52b094a05bca109453278646549819290a687452c97f50d18bba477c13092fb2686024431e90d10c115a3e37990f30d821822b46c7090e9d5a2e233851d09295a268b793690d621b4c0ec568787c234aab3ec8432cfa0232aa3c3032a8d52fe18e8711297e102288ec695223914e629c81a294f729ec1918aae8a03140495156858d561a9425b568386061bd22f9c80d22b217ca9dfc41d277d59fe0d186ab0d4a14fca9c41ed83da023a592c59713952726b3f8b25139216344e84b258b4a166c59256818b4a59eab3fc5ab0b26167c4e3567d81e2) (ReplayFast.packedGroup 6 0x55fc21286a90d3658142f4873917ce2f0401c82a517b22ea4157871d15051096b02865f17f10a4e9548b7c852315bc233958084135824b1f8abe83a30114a6384670fda26b44da87970922017a0d3c58900721ab434d82d9059a0f8437a85831391018e37a8594807308240d381d10072089435f80628413069c5eb81d1007208c45f941d185b20b5c16682db041256120d3c20916fa00e40d3867d03a208dc5f941d1834e19f45f981a70cfa1aa434d82910e620a4401c82251782074414981a70b1e00e411282a7054a0d9c26a81a70cfa19dc35486ad26e90a461048039044a0a9c1528bc103a20a4c1b48b7d04722f620e8c2a9054a01040e841a7974a00e490581a7178200e4620823716f908269058038834f069c01c822504122d320d3cbdf05b20b5c16682db2552025cac2403988e205240d38291188257cc14881a72c0a11c46208c490cf60b3434d86f505ae1aa401c8751187a1a8c2df8f7b048605244bf882b05b2087c5e481f512ca25b44b4861f0eca256c145895c852311c401c867f0d460a445e68424852311c433f82cd0d361bd416b86a900721d442df81a70cfa3e146458c7b0d4658140a4897f10561ab41eb856f0bee0a44147823b0ad22f3c2d181f50856264c4eb876513a517de5088a41147e10ac3b18a2c8b7f11c40d385bf0cfa2fca2dfc5bf08e2069c0a495f3188116fe1908471034e58140a4897f105600e435682d9059a16fc2c384250bee19fc33e858f18f6087c5e781f50ade25d44b289d5052225da2fbc1a7131516fe19081a708e21aa434d82a7054a4c14145828713fe23dc2c78c410bee404c39a458f8d521a6c33e8732884b069cb028471182e19f461341a788e205240d3842512be16fc4f984710bd21a6c354867306421ccc2c781a7084a257c15382a5260a0a2c143935c8ce72f642df8471034e10944af85e902920e743398287260a27ca2dfc471034e10940a485be92bf052445585bf87a22d32212c471084a19fc5ef41a788e2109433f864310560b5c35480390ea2163c0d385bf17bd19ce354869b054e0a941b4836702ae1cc22dfc1490ce622ac4f941a788e2109416b86a900721d442c482a7054a0f8c982960d05120a2c14385bf0b72257c4fd89ed1402286450a8a0f03560c8c3b281a6915700ec9e28bda8ce72fe41d1919b17ce106c20685db02920b6416b82cd05b60a94155910d28c24d6c3108673012e2e54ac484a30a3e01d40ff4673967e2d245a18b652b362d12310c52d02de469a2c7c471255a10962f4882b08e200e435686a9084a0a1c98286210b1e320c6118b99074601cc20a86730476179c60a84090e961274a61882c8ce717a42128a3b0c42163c34d86ad0ad211c414393051846320c16d82d7011e005435480390ea220ac1d983af0f6e10ac62894532aaa31b2310c47100721ab4354869b0d5e4aa401b910b0ad2179c450840909a6118a2c7c2d70d5200e42388751084a0a1c982828f05221a8c41585db0292190c15282ab0b1e2e1c5ab8c2d0046188411d8c0f2a2e4cfc5d6935b183d18862f486ad0d3615a45e3854503ea25c44e3861f139d163e2388425050e28ec0478043059a1a6c37a828f052200e4351882b0bb617a40a486430d5a107c2b786730ad2168c2c7842b21e21fac42086210ade28dc2a29221164e22ac5b94a3797aa2f2c37593ae8ce720ac2b7841f08e2109414393050bb617a40a480390c861ab435486730bce150c204849d17f228dc9f883d70fca1fac8ac88410f1617b4310875923d528ee2f480390d0128d61ee83cf16ad27ce51c8b86884b11c487c814905b20b5c16682db084a27cca938097173127ce01c842513ee11c487c8149105627cc59f8b8727e248843f28b7b22b219cc2a194ac93e700e43518471029220ac4f98a351473025c5ab4a35879e434a4f9c9f308e205241fa49f785b6014ca3b442588e243e44f980390d461a6c1668c3d171610542128c17278a4c14b06804105120ea45e486f52b211096238814916b620ac2ed864327e248843f28bc922b2109433949f3a1f200e4351882b0bb617a423881490c861ab4354869b13e6150c2b48041179a552c0f785e70812127451b89f72b8a28d46114a378bb62cfc5ab8a3580e610541d194c32a6127de4fb8b8714574fc42b783d725e927de039841528062f6a4f9c2cd0d3611c437a80390d46052416c82a528ce087c4f989f7190656445ea49f3946e25a44f98a3f0b2259ea4fbc47102920b6416682a528ce087c16b86a900721d445158a3b13ee25b4b09967a945711c40a482d9059a0a94a33821f0d361bd401c86a3105617a43a087590ec628ac51a85a3085642f251ac2a51e7631b4297958c94570b3434d86f50d5228d451c8a2b18da14ac3984971859a1a6c37a8971149e295c52c8a550eca166c641497f96b619f45b64673808219cc147949c905700e45fa447188e253dc9824471978a00e416c82d708e247e421791570d361abc15282ab0302061441580d112d7118c1d6482b85b20b5c4bf447180720b6416b8c130d5e0b6c5e28c5d0a1611c42158679059a1a6c37a8bd705b20884a328b5512d620ac01d83a7118e2e3c04a8b5e92d70b3416c8bc518ba19e4110842b0d361bd416b86a900721d44301860112c225acb548bf890570eccaf88bd7178a317433c82cd05b2)))) (q (q (q (ReplayFast.packedGroup 6 0x28b629891950b124f4cb2d8edd1de63bd4776918f073a1bac28e874114330d3c0ca936d16411c9e1b3948d0e4e0c7a408c6b3024a14c404a8811260e10bc50c965b1ddd286633f83e71d99204604a86b3024a14c40988123232a204476b8ee31e360e749e994c7032a3c9479387e902ba206cad248118a625a8a359c12502661acc04a8ed28d6704cc04b81251df201dc05788110c8619f433b867f0d663c5c78285db1e260f7c78c86bf0a163bac78880450fbe10742b795cc9023049409980971df201dc057893900524e2c4088f051dd63c4407b83d5008a1f7c3f6879700be59840f78f132a1607d475a4a11894e12a48fb83ab08b6101c8ec85750a8200741e34a0f96422c8c3b88ab0941347648da4a079d1a04b47194a0186d227fc7b249fb93f628243ac8a0693f71d943af8a4893ef29345058771149527ce95c90e693db0bdc17f81d690af127c38b92828f8b1b3416243758e0a468a137c2dd059e08820fcc505270907760ee826f03f105861ba885702c21f143ea49e9a9aa059400d808a93ab0284a774155a32e4c1c0aa8015050e023a4e9c4110e2e462441a46bf87c21afa4e3c4472801267601a96289327241405a88749317445c450497f895a10224bec97d12861dac495497d8eca1df449742178a3a085a4bbc4552c6d25d659b89718e0a4dba4b2d4c724c6484a02bc0570afa0f1a4afc66f0c79256e20591cb08512446365843b08c522ae20b84670a3613da452c49f0822485c38b851910d74bbc419485387e25022415c4d909a647023f3c45b10a51c8633e90cf07c2434487246c787da0eba35fca8f24b51abe474805b10d510de23b80e10a6612e421b461f87121c0497f91270e6a57ec39944bb860625ca1bfc37f13550dce25d872106e518761c394ae8bef1b14a0d42b5856a44dc48845bf8d8e0bf416340f181e24d4a2c7d68d228a18322abc71d293114be223962c88e319fcaa243ff88ce100c1fd83ff079a146c238881b09ea185c30e8937259a0ee2238c3cd08ce0fec1ff87e90ffe4caa025c47100960124a6c447180d201ac10290ca85b7147423842a78416074a031cbd702920a9c03182db17ad11c61ea95ae85b700e416c82d7059a0b6c218938b08660f2c1f68c232a4e31442898039260e14bc6308c8318da17dcad7922925a231fa153c06317ae0a4c16c82d7059a0b6c5ef82a7012e549a153cbd717be581414992ad054e08dc5e044258ad653aa153cbd705262f7c95684252c0a1034153858f0aae1e8442084711472014c98283e3231a0f1c12d8bf512fa15ac20d86490c45155eb02840d054a0aac03d8097025a16fc9ad8b6288e3105c1d196050bd2103414980730d5a1aa43cc8471258e179c4be855688e31e643f19605081a2d345f5938f28d215ac2ec919112f90a9e03982a705564cec80a847102ca127442681190fb6048c03d897d0f321e241d18bda8b7f2d140928b42884b008c0158b4880c716245eb80390d5a1aa416c82d700c609849639305034f160c3a9863e80c72f5c03185e92c0a2f7c16c8589059a56a410f89f70d461a6c35782db28761bd423681a718562dbc62c8c8f18ea2f441d4c6eb08ce07d44da41a785b61abc23681a7185a19342df41a78d360b342c486f5007215bcac08be308ce2faa031cbd700c60f2c2c489f70d460ea414980390d360b342128433034e144c29786f5230e010c30f8c1f18ca31346348c6b0ade1914948461f80e60b6416b82cd05b6104c2fb861f16da309c6388c552aea56bc645461f85b61abc236869b059a162437a80390c3e30ac62c8c8f18ea1bac32c867388ce2c0a30fc64525a616fa2fbc49d0942127c2388bbc8b7f1aa416b87530d360b342c486f50072306c616926b184110961e580731882105421285bf0bee187ca9e8a390bb6196c20a80730746025c96992d50086145c9738b648c3f105cafe45f7893a1284238858e8b7f025c5b1458f812e2d12238c2a705565502212cc35084a229424f8c3880c716244fb86a3052600e421880632be631042388b5b182e31141eb856f0c8a2b52238c5890d4600e432d8a3515aa025c5ab856f16dd10965ad8c1728063112031c5890d4600e434d82d9059a087c03143a997ae0ea41498039260e2d7c04b8c3087530ea434786af05b611b48bd43a98b1211c42128b5716ca0f4c2c7918700861f7c3f387fd07522d6cb02840d0cb624da212c58908e20a4c21283a9012e305a2c7c6ad0b120b642c1869b059a1bd401c8041043e26740d383f488e30b6c029918d13d11096b1a8293084a0ea404b8c38884b1ab42c482d9076a160c1ef869b059a1bd401c846707520fd45628ac70b262b221d4c039260d0a4e01c8293084a2e2c9838293084a2e2c01c84330a2611c41f08b8707de2cfc02282db0d5e11b45c7869b059a0fb437a8b990d5a0b642c183cb17260ea45ca849f0fbe119c91487eb02ba2104048825b04c22e842b796432b022e7410f82830d7d0ea61498425171600e440841a787de0fb416c82cd00820ea410f81a688e30a4c212803908622e2a212c69b0d5e00ec5ef923f006e4aa4040842508e213642314471807210ca212c6ad0d360ecc1d683ed0ad10a4e14988ab16f90a4e149803500762cfc00a9605081a4634973847117410a4e14984252c0511c63248b9529a62e3a212d197006e) (ReplayFast.packedGroup 6 0x1b4c17c82c683c7078c2de90fe98371eaca5248498da6212260ac6cf235117ce20885f281832bdc3b28af8817b136426b836e8007030400180bc8f870d8c9b842a38132025cadf8f2e8273042409c87c30545304e5eb92368ea726acb388752981f00a4092807a97f30e8c24f91fa97eb359c0f98cf497e7105494f442580a64c1412d842507912fbe1f083c52c4e0f0a5f5cf41200207dc0fa8f4a8c77077c31d4be385aa0b841d04bdb9c6e3e140978e9886f31c1c1bc8355021d2f667c38dc497ab3f5c7f9856f1fed2f4616982e304412f3e23680ef0a192f361db902e9797590404741b3805a06ca5e3c40724952e9611c8ba4978b0e24b4a4b578cd62d5a42bc41110ad07762d581dc97831b7c6314bbd829233ea41ac41110690cfe1f7968686670cfc1994b998ed22e625dcc12928312dee0148b7a887f1b04b4141f9887e07e25d6c10329d12ea60149322836708cc0d94ba58052545a5d0c0292a052e7602891ba9733190cb1e4b93882643ba5bec4232c3516ce32785b296f708e4a8c48e5882223923e9c3a30fa50d461bc82f706a20e822e6c5cd28212dce2e881d696df037c15a4307860e437a5b6c2d122011a6e166869b0de906be20994950989003e00781ae96cb049466541cb895e5a4a0ddc1bb039600825b1c04d009211b224bd2b5092d2d6e6c98d7b025237d25abc65f0ca6402a47fc907120a1db44844339abc60c8c19d890e85eb27dc7c4833911f223fc17a4b5582624eda5a4c4ab21cd2d1e34c958e968b128409493ba9687113407b83db0a42125a59fc13f02d24c3a4afc5dd12bd2cc69929218964f1064a9a4aff883254fa574c6651eed2b1652090ff0c712a9e37186df0b29292e5538a4b14661d845184a4b8ece1de45254aa79486291c3b18a2e951f0d9452a4a598822511487e84470a8646242634a57883e3d5a30ec3050c39295626e9224890f121c2448491144105de25881768d733fcc0a48d4a86f70df41bd809085670bbc05886b9068e0aca527cf3b047e41e2362c6c50d860eaa503d4452cbe48420ffc4dd2231038e18280e300c2041a0e0c41b03fd00c601881c091df0bfc14683a08fab172c30847c38f861f523c6c6c52d051b664778125140d0586084816081f71b643c680fa949b0bdc1ac83a0948318e40f5863c83cf079c01048218bba19b431c468d808a03dc02f45478a8e1a342a4437786ee208251fc9491e7a370a4a4cf3d129127ee2ed8f9693ef27ec4fb4a3785c6086a51ad1d921cd28b62a590e687d31394aa883e88c3b077c30e48c58492184245bc7050e611ba612495aa8d6710ac581421789521c1427241d196322c6c3b88aaa824b07440928ccf042e1ba40928f0324ee085c37481251dee052476781311ef62eec5dc86b302463bec45b8efd006a1b5c1f893930dda0eb477f854308aa10541188661118a3c0434384210e8243644168047107e1fcc0348ee708d247b40c7846704e22a9a462cbbb1772460a45bc2170dd2049477b8efb0a3a052476781311ef61acc2c486670dd600d43a288b70e5e3bfc34582311632290c26b836315de02dc54048b78b121ba4092821702623dec0a480350e8a3bdc3758ecf0cce2eec5dc88b7073649cc77d8f010d12530490048b78d6616243748125042e048c0988f7b02923bec01a87451dee1bac767866717762ee405788b71dce119c5168191033214044628b0301661a243f38ae8945b041407492730d122c0a45bc0350e8a0f9402688b700d650b49eb836f06d6071489991132326439c344431386260daa374c1490dd122de9fe845508b650b402683e5006a12a4516920f25861ac23a2d0f328220eca376c03507e24e4c1d6854d0aba11548ec872d09c51ba609280991d751ace0998217024a3be40e88cdb0132052476942178266085c09281d127ee336a10bc1d1024a085c66c83ef22ad085e10b85e9024a14c40e880af02464fdca419307232a33743598cd127a6596c8c7867f19c6339466a81ed01d2337c28e84670ade2bca359c531085e4c1c134882f04d214c48ca8cdd168e2d1498591df2cb2339491b8cdf0a3a0e6c375819922120d3c4e0827915590fce45b927087d3152c304421783a204941f4821727ee33621f4c531260e0fcc33c8ce0842f1afc09281d1042e4fdc66a4217824a074410b93f719bd085e098812503a20fa409281d10262085c9fb8ce086e71bacb4542178a62465498381230e5e29c49fa8803094e12a4a0884690e9e07b41b98f1f042e3cb20f6c585226207b21b9c56f0d663394790837323391ace3758b3116661d7458943738ade119c5808afd15e62bfc3ae87450dd21bb424883731182060c55243e98a62334c7c283e9268a46f48ce9277086629c476e8edf1dc644c49f192a31f023b94a2e8f8883a3049435981d1146a28dc78593070c86465478380951da24f4cb2d867f1e1a3c3c7748f090bb628ee3a08421147315bcae593f0946f14c487280951da128d60e88097024a3bda516c6e50dc60f0a408d42928ad074609280971d82025407b86b3024a00a409880af024620441ef8a2d232a0744b5994c708ce1fa44038f770e4f1bac28e849883a314c48ca93d31d7a0ed41ef858900b20e748c781952a22041c074834f02da0bec1828727047628d478f8eb903ea074251ac8f51d6128b6516965b1d99)) (q (ReplayFast.packedGroup 6 0x33fc0138f691f420f5c8868f9d173a00ec725800f0f221a347cd48f391e6498404d929f282e44346918ebb1eda2ee47b54d23a4c23912479c5e92c0a105c94f910b02464c2c87c910d24c2153c1da91df12221774204849d25723d946918d25079e19a47c488f30a4a180ca02895aa573443401d8cf919ce105c65a8d071a060f3c0f98669001e1fec2e18d00a53f49848ef8911253e474e67f91d31ed14a7e8ef891125274a7c9419292a55b3d9404d809919394a7e04d8db3812e36ca64bcc9719514a4e94f8c9a9223177420491fd24ee011c8ce803502d646ec9e680210a724dcc26891e7122149868ef854f076a177497d92c7109a49842c18165235148bea24948c983712b41d98a630c112d5616486d30ac24dca0d9c2af16aa06cc60d879ca44f102c38d91c9204547a69fc8469094e1392811c5250cca10a2488c24f0c1d19b62708f128ae7119c564454f8ae6153c88386d70cda1774a3c934b16a2489c8f489108ae717742b9866d04d2018c81145738ae600dc2b986d70cda17745a8930b23be31449a580fd246e48bc15c839b029e03548a6819102de57ac20484590e4a12da568c413094204b456845738ae6505c2b986d70cda17745a8930b23be05945a4934b011a48dc00d922f027e0e6ca1192638a660652917c24f245d4786949809b0132324a2b9c66d24c6439c2ee91e10dae4d942b952638cda1b5c2ee934b16a2489c931929125264a7c64d8d8d1b9e2ee46e6529f812e33e2949ccb7012e35d2948c09b2507026464c527f8eca24fa931cf690dae36e48e5c09519fd469e01f91a6a0474d2c8114671805600a471f40938ce2098495f90e70bba472c304875309a20e2c1d9801501254986338826126164e5c95f525b825e364a928c2c90da61ca4272524b824a04ac7185249ab4e49dc78987d705aa086a913d25118a13c4e01a810102a2115c22e885b08d23c4a907cbb1175e1ac28fdcc3318621ac2645cc8b238544de1249137003e58628fcc165183d47ce8cc8ecea3d357ac91e8c8b8e0a3f420e5c1cb191547862ac88a108764782131c26321cd47862ac95eb14c62282488c4092bd6244491e51cb8ce2098495f85dd2696439c4f9914b135547062ee922712fa183a0a3c523028d469e7e883b2888712dcb3f84430041466e8cd92252479325e8d381f3192d46a6b428408801f1ea43e3800e985b1c1461687349c6f4acc2044d3fa502486a674cce91ec92e768d491cb1a7d23ce87385dd2696470456289f31355031623389ac8187067c01e8b9d2a02075c06180c5019238da476c8f111da167c47951cba35234440f98ceca383228430486cb12f9098e02391bd233a00bc8f28263022a49dc0b591bbacfe00848dac443015946a67a08fe903ea3d128d3cf411afd452e16e90ff2295468e0928e56a337177412490cca32b0f2ca048f72998332e409b8cc0a323481413480630aca4b3c7ab823f041619ecae7921e918b15944625147999e04b48a35189825a333a89bc2bf029e4d1a066c0cd03ad44c6a83869d226125f63828734922725f44895131aa0e439c93b86a123fa12da462c72f1189052e25580410476052caa1873b023a155400f80ab062a5a22889c2492a9944069fc923ca1e31bac5814b8f97222e3ca838ca2a1df2e5ca8350e38e363e1286ccb832a0e326a869c3cf079a3812868ccab173e541a861c40b0a2e548285ecb7f2a0d404e25094d69eaf115491e4f3d802e4de2797c5e124fd1a462ef94bc889707645e8901a8893112c22486909e3f05246a74f138ac21544b17426587160992408c81109c93c460508127017d3c3625292c728a61884204825f2ae51c2625292c702f245ec310840908da1c249724f09881a102c708438389560e0c26b801707653c1613480631c522e9c811429984060a6262cc243266119d633a826118b2408a77ec24f0c153bae38a880d097d3ba628f8d509dc7011c945804a9dbf1b4c2314edd82da14f2769d159101a1c7447281352bd1018601a83f1008e47f48ce95a7230651640b591df00d201ac34f86a1015a068c0304eb9826e555a5fac58903ee2fd25f4c52118712f9e5f48fb71f522f9c93b95071f6a564c7dd41b59f924b1c7df400f805a04d411382af001e089c15781b49d6b052465945b3a7e24bcc2d94eb18202536c8f44e9981fa38dea7392bc9c671c74a8d88e498ff1c747c44c6bad4a52aa628c5dd0cda3144873934b18d6152c63f45738bba19b49a5857299b71e443d480028aaf116408f91f6846b08d42ab4cd1802e4b0262ac24518a9323e157800299174d2c8718408990701d49644c7f8e5e1822632c23718c9308611f923d0aca115496e860f0e46308263dc705096d31d61c585078a0e1d4a638d1c500cd31b61249382907b20f4abb4c6b8cda439c2a5824f103931a604c8f6498cb103432d90c298c7127c4ad4c618cc608bc38e8a5898bb0f342e14a2da1ce15cc25384a92562570a410c25b2d5d170e20592928b7b16f42e183ae8ae71774873866d2bf628b42a585730c124d0c4104c598dc6548a62ad3a7231931462ee867b25f64d2c2b98a2c985730ac9744c4d8aca1842624c13723c128b62ee8a2d249130e638e840d0be2171ca724c2d8d3212da615c23f0aca47cc1058298984705042724c2183aa074c0cf86d30d61307e09d9260858f) (ReplayFast.packedGroup 6 0x7c139816d003e024c01e8053238206dc075923c83b34ab47bd416d82fa024ca43937d26f605f40bf8039011e2984317830b0b9a583200fc16d295205b42ee88ed012600f4a438273007257b431d801f03b2075c302910323ae0644884857d03be48f47e885330c821c2c389401f807a007c0ce943082db05b4049945f11da00f4a438273007229440eb91030072014c982862f0c3a0f2406a91770331294600f9166941f283cafa8b1f0ebe2ab2497c6e528e118ee087911b0d2a029449742738126490431d426b84e609dc13a826b14a109ce13989e704e22812139c27f04e6279252eca5d14f62a4a52eca5d06760cbc5434a5d94ba0ca4532463b812623b449a863a94c3477c91b493585b224d2483c9071ef51f5e3eb80972185241e4838f80926b0b3411095fe8da324d47bd463b8bba4d2caf686d085e72f4431d8220825f3e2409782f2945b04bc7c4463b839218ea097ca2d025e3852516c13702563c62483cf651f1219ac28f81d085e70ce4483890312120bcc48049ff93fe37d409a8d7a93ff04dc0988e80926b54ec92d8df4925f493408d48eda50e024a2d5d61d222a2c643b28aaa825f04bc6d0426384c623b2199c92b0ec224ba131c2630b5653fa131c93b0b4224d2073c0e713fe0ccc534832b15150826b0482092c722e643b68abc81cf0e3453089fe8127039c1408f8b0126443413145059316476c45042638d1e014c04995e700761412073cc5104c62eac1408b5901ce17a4b028a2d012531460498c550136024c0738263175617a4b02828117fa28b25d5c09301ce17a4b0290e7094e12a4a43803b2562442c41583b293e71cac307490b8e22043a282d4171755050e7bb8ffb0dd63fba073c28101ce024c62a826319fa026c7b340e78126439c07385e92c0a177402994871086050c2829351007627cc368890a81cf024c87385e92c0a014c982884303f20f24317803b01ce2eaea43805321ce00dcb3791df05a646ea5cecf770a4a149c7f7457b98a226220a1c053260a210c317949a81cf17749a590e7096600ec71b83b30c121b2c2318143269649342bd80e70a81110e07e80d48127024c2218b9c96ef07e45bb83c88887110c5d54c5193861d7c4e24bab812636e2368cc8b0c11110e221809304c633fa221d3b9012602547b44093888617a4b028c5104c60a045d586d1193e3aec36884430bd25814afd80928da345f422185e92c0a4ee4a43805316924c148ef884325161b4491b4bab888617a4b028c5117560a0404b84430bd25814afd80931bb52eae22185e92c0a314465284e908862d242f4960500a6521c87393b90952129c98291df10864a2c0b58bab22e5329604b8443277257ec04d8dd08887110c6918263194a4ee404c8cf8a1df1c1430450c381323462652c0970887098c2218ca51a464ee404d8dce9827119427a4443a186348c02982630bba477c8c6844304261f5a221c09b290e014c9458c130b121a3c421816508125a1404d8d8d00a64a2c98294870bd258146e681f917724e041e491e1262600fc07e84430e0a1834304824f074a053ca7950c39a46098c86182131951430e1318d2300a646343478ca70a2e210c64d93050bba19a42048caf0b12177465181f9218618bc1e450db894204bc91350c38dd65a3c722c5331631348e69182631c893aee04c8d0e9c8b025c1408cfc9bbb327c6edc09b1b91348e1408db684c720fc1318b9d85023e2a131cb9d23ce00dc13146d1a1ce12a40fc831f0da12e7641f8b9c983710645dbc5170f812eae18f846b0da3439c25385dd26a20f2492f92392626182498086d1049e0e6ca974b9d850236dc04c81491ecd2e3e6fc8df30dd637fa02bc3eb00ad2e167998b851b6d2ba63348ae8970b08cc7bc405787ca47fc89d805721b5242e2ee934b081227cc60d47d79ba6026c65442818fae0a042a795b891e714cc56742818fae441c2ee9287247a1594140930b24ee527c023913121ce541ca2d885b2226134c26584d113562ec461d8b8d18660e846258f7b02621474ab642818fae159491e8059220e0ed42ee85e92c0a23cc04c8b8f261649dc023913121ce541c9fc90ef28b6216c22d91130502134c26584670a360b144858b849707127c09a895a91e71f5c88385e92c0a105c2b2928700b247f493b919d2262541c86c815d10b62edc5d58c051806119c28d92428fc3182438a90c28faf49848ef930b0a9e1f8404288f3029e1f5c10e8b51122248dc07e839b05720c2ca0880d4922324445ce47d78fc223cc0a7926123be153c1da92770fae0404924821b05fe14cc0cc48f38fc202145c18db91706177420487e111e649848e58f68973b2e34600809516b92e0e93087e1010a177420488f3252202146d98cf89223244404d80991681244667c8097170523ce8ef930b23fa49dc023919d2b4e00d40b591bb02ae4f3401081a30a721a7c9b9923721961f9cb1947e1a4c223cc01b87e11ef624448e947e191e600dc2ee8409093a49848ef854f076a105c5ce8f65255a026493b919d2492377c7c08ddb21a605746ee866911561f842e14b9d91e6498401b9293122349844798037049e00fc2ee840923be4c2c2a783b523fa49dc023919d0fae492488d844304360be417f870511ee27fc0c0894b0666298455748f391e63cd4930854f23be244494f88f31ef6))) (q (q (ReplayFast.packedGroup 6 0x13f61ce801f1422090c2c784fd0ab251ec30890df14f513f61ce8243053e007c508858f151613f2439cadb17311f563ea8a691b0d1f560928e130252367a199c9290666247c2fb8872865f195455c87550eae5a341974399952a0cac53e42978486163c397948b28ea0a5c26f8b230d9e1db419c8b2107321bda14bca5f163a0e348a293e303a21f5414b49ef8b1e28ca423c6eb1c1113e602987410832147c3fc8c1309f21fc412d856b108e4cf41e442c18b1e0b044f7470d8136329a197d145059e0cbc3868608987b011c616d45b1691308e4068858982f0dc4121947a982b0ffc6dd4c1380a6194c28f84210e8220043fc84f910821fc42b591ef0792100c609434188ce2c1a193d3a3260a210c49f818715720cf41a08327148e2cec1508a9a97571d549f185769733163c5234b778eaa4f8c76e4b6f8a3a418a5a8c09b19592d26b5583a0964b316412f825d08a648da545d12f14f5297e58e94c115550b0616093d505ee587251cc2af15092846397946f02ae090c1ce948d2d1a495c1044337948e0a7c19b8ab893ff00ac1199558866f0cdc8958a8492a73cec1198df8929f263c4a789dc921b27fc5088a8b1fd113f6121839d0c22163c30685610412178437a913d059e13f225ec7591489121e58d8a7712522bac25e80b71649021e24380868e0748f486687032449241658e895309e62bd2473cc2d0811156e43a893b1242122c2ad477f89ae48f2198c33111fa27c419689fc86631dfc1a1833114bd1dfe486832b1209156e43a88e712422dbc48240938ab6024c10890df24ae1dfa049d12f0125156e019855b0c0e172c8a8913d14712b6e5218a9d8eca2812549d61d0b562a4c3be876b16712a4e2d5961d15721d8c55a4a89867a0cc45444a8b8caa41ea3e2c72f047e159491e845510b649949de92cf05aa24bc3e2930c92872a7456d876515bd1d9e49d8763127d0cce19987790ece250a543d06d0a3241d253dc94b0a6616aa534ce9b025a38e2532c93b24fe2452530c4df031a1392528c6e7127528e680c945a946b08fc6264a118c9a199c7f649ff8cd62ba4329900893e7242c204499d8eaa1d3c16786950de92406a08923c8e4b076c02781b68a9f1c9448081251ce5007e2a7801e9293102c811494580ee451a38fc71f198125062088c488eeb107c51c45a78ee6169a19cc775067124d62098eb892631044809406190a60182496c6e51829241e2558c228d1b0f5434642d985b2241a348d49f2a0d18c62078f088aa7154c348462b8c5618c463a809085eb0dbc17a42ef8bd2252207dc2ef01f5070632481c08bf7101c2fd491d87c62842346c0250d1924261d2899c920f0b8c72f46e78dce38b2285c68f0a15240e0c5806e841f495c86f820f03a52406392812d024a38ba0e4c1c90c7d23b604b8eba91d31a5c352873485030b541728220812700cc89e915126fa0c24033401f8bd20a0400f80932c0a305a3bfd37d28b51dee79e80c91dbd1a6e0b7944e8127024c88380930d3623b400f82812a0e2e245fe809918311c966f38d7902523642197c38f065d1c4e6ee8de28d6307dc6e4469b803e0fd43bd4563856e0da226ad6830e25007e8be80932482007a13dc51d0a4e3f9a00fc09304f61ac4125801f246217748898b490bd2158c16682d9007258145c589350d3608843048f7b187a492c87384d504c5158e049801f290e48140498563003d1ac6049801f0bba521caf6860b0c1e00e491c4563abda28d200fc0932482007a043c8992466287201ecb19007a2c6a00fc093003e0924af685dd010e09ec305860f00721cac392897f290e1ac2043c8ed0efe024c00f82492bda177404390e7290e12cc25a8b51249a158c4f9477f8126007c12485dd04f6183c392890321cd1c4e2e5829e8c7724c431d411b82ca046a31dcda1024a38ea30ecb1d16361d7c55544fd873a48ba00fc093220e007a18bc8f71ec9077e0ef890685e723dc7bd427b8aca024a00fc0930aca007a072c8e911fa09ec47c403d8eb22c7200fc0932482024c01e801f0c0a1c14873913f261a02343478900803f00f447680e504de440c5e88093003e2d442ee82f305f20764029808d104605940ad861d11ed04be4ff8f7a807b23b407290fb04de440c00f85e9062e2444029808d260a477c27e964d02ca18c40ad8939223600f4097431791da03941379103003e2d442ee82f305f20764029808d02ca056c49c871304e50396049877f123a24b4484891d248a247404988ed16a203940e991cd05f624bcb3740e5923a23b400f933b1272210c04980e5062e0764029863b04e5247648e8843012623b43bf837d07420bdc9be8b7721cd24b6302961703a51dfe3bf9160923b007c48e933b02b524760cc868f0a6524260c18842920712dc21d923c865f2a24533832f156d24060b28c2c8c3b18740db477f8e0a466c049477b81b6024a389d28d27b6446a01ec03d2ad918ee0dd861da36a439a27ec0530bba023c31783c90a6613f420441d183a2187458f877b155d18763ba87730eda2ab22d3c77f0ece2afa19cc75b0ee62ac2194c75b0ee629f2139c339120224241948902803f09cc00f8093057600e4a43966e8afb21142d389c087170e2c3a9401f8126490400f41df929629720b6c92d007b24744a28940803f23b400f809304de4df4945401f9086) (ReplayFast.packedGroup 6 0x3a1416481d1055e530453e4093a47e0c0c009801f012645145b7872f1ef61ca400f907b04ea08fc3038f5f10b63a2416482af14ea29dc2cf85a114f244bc4bc4275803e48fc6fe826900c60c9c1c682748127004c00f907b188e48fc181826900c603ec049845b08ba4b747bd941120c63a24304851d0dd6159427e81d1163e3d7c16494c1055e0ca2181c94b06061d04009801f097a19347d043038026007c6fe906d150e0acc2c78139064e10fc525801f188e0c0c7af839d2ac50c9e5088a92860709a40318b250e050ace209801f048608fc7bd89ff1ebd09d600f8c470e5e3dec39481d91ebe08cc525843f140507662b28f5724d904e630885610b1e04e46099683007904e630885610b1e04e419c96830675060e59d87770ede2ae419b8b388273163c3088339164615843b69683164103ee9c4946c812709a4031824328de522c96f4013803e004c2278139228a024c36b80fb05661e343a085330e5e4bac39484db09ae478449f923d15e202dc1648a8481f7024c2ac86d7003e04e48a2844f0026147c58e87410f1a43e488588a1151e13740a6911681c32474b1595b08127024c00f8139228a113c00980fb0e82060c01a80e10a66136c26b893f26e6181c5cc804703b22ae40c7915b1691076613a833d1ec9060e009844f0272024c07d87410566007c8a287d703061cbc0ec832707ea2bb456f41838a66024a07dc2b3003e45142f496050f1a00d424380e10a66136c26b8745247a4dcc30380fb030e063c5f193ef0cda060c181884700f2026444d89f10162399a181c8fd0ab621d449089932a1e122c6be418392762a04521834300f2378207dc87314ca01e452f8e2081c31cbc29940938272024c01d90f92216093430383b309ba489401b898a8127007c28f844f097a1d0409c9145002617a4b02878d0606024c9f28b1915262f8c9f78a77090e0384336872301f6060c22a92dd25623bf20c1c03526e6493c1d640fb831213744648aeb091602d474840e196da4f9458c91451c6a23a42c08b11066a24a4234890515ea0df40c183a111920bfc05880e1090626fc2cd80fa890f50b41a8c90927f90cd60bf8189120a47fc2344093803e45140498047185a2a4a181c72b0de62c64549836106be24a45178079108d0ace159860721f10ace01d83b309ae14ca09cc44f002617a4b02801f02721b5c2ac8a292bd60c0c299910d12224b7491e82b28607156436b851f0c3a00f458e83030e821e344b988a0856755440ab8a4c8273113c009851f090e1d0400f84bd123e27f425c8a8b11da53040c3818d031e2ce459d88df127e256406f82b3150a0d4454d83350dfa31a409c49fd803e312248fc0850bd2581454588ed07360e540c387b312221992476c01f123d1c4e4768712890f147c009844f090e007c569910d13f92b4e00f878d006a13542998c511466063c5a4804722b5293612786109467007c5bb8208890f007c04284870a6631443c687b3123f2eac10447b3806a007c1ca8187031e14f40238c708f1b1e3404c8b508f1b53c46eb4665ad4a48da243c085003e12f460984fd0e7a0e6c1ca803d123e1bd4526878d06ba15848e1848689fb2c6c25e8c130eb20cdc58c444f8026007c33586531ee90cce0988332872f28bc9de8f5717b10e0e522875914850cee3ad8761163d0cde3c696830ac251b2196c5610c11004e27e82690a3e17a4b02801f072e1d0432983370dae15645148b1d067614cc975872909b6135c49f8383247a56c41d591230592004c54d832d15090cee00f8a290ab209a494a95eb0c22101c2998a332bd6101c59d85590dae1b7c9ea92dd150a56c453083ab15720cec0094337872e194c3a0923f09fa147c2f49605003e12f456d914527ca2ce462a84b90f8a136c26b893f15e20cdc0c3818f27de256446f8a8515a602cc24587b32286113a19bc4db127e4f9459c8665148e0cdc03c8f7d0dd6377a62ac3970e82194c00f851f189314cc25e4adb803e2b6c585d4c10b1e267411f8c5495b72cec2998a8b167208241cf8187031a063c4ac8a5111be037c1598a85068e1844304885b047e101c92843478aca512a159c347056602c424586eb15e211747364a8b803e5044879968f0df61bcc3a2937307560b4c1688699002a0fd423595d9079112f658e94c1228a2b6a1cbd23f097a0e5a332c5ff282912f600f8a8a872f199427e851f003e12f41cb91450bfe2c2ca0a8532961717fc303823f16165a3c58c8a93051a4fbc4df968114ed0e5e28f84fd0cca12f411f85e92c0a007c26a8c4918a231541cf8397030e0a14146814906e2022c065858507ea013c2ca8c8105d1315600f82090eaa4f8c16e82cf053a052410f4c51a8225a3c3a29551189b00540c0808c9893007c28f866513fb14cc26acc13298243d401e44bda47e17a4b02801f097a135462485330e52133426d86f317b223f4439818727de0de44a6811d13fa0cc40848ee4989317a4b02801f247e12f426a8bd9145d211e4238e2089ab1f1438144bd8c2215942b084d517b2290c25e8b989827187456dc99d03a1297e6f08e09067a1bac55a4665a47e007c3328a5f15171b5c6e280971a1529a616c923694bf388404b81491acd28ce104828d14662982514d68d228a57aa19cc33914522aba519d2ed25b92846897829e923f5a0c8a885610c21)) (q (ReplayFast.packedGroup 6 0x111c1e5895a8a5f146c28b8fa8871b001c1c6923a878f53742978e32871b014c00395dd1f4e198c1079417006e443488590f910864e8c0bf816b01360e5c5558279137e06dc90e83c6800f0e347d3820f000e026441f800b8cc6094c51f8dbb00160fc450983cd1b6d002e20686630c3a24dc3fd87f90f8e1f8c6db8da31b821f7c0f98545001600040d84007841e3e9c1c695a7013220fc4298dbb0c3a103400384a31b6e1bf471495931b811bf634891fd16f11b061e692aa8d7b127c003461da1a60f646f54007881a198c49b87f90fc642f46db87df000e37122fdc3cb22ea32fc1ec8cc4872f146c28b8d46871b4a447d343239e82325a15ac97b13020c8c4c741bf9a7e2752078d3f908d2163c9b940dd88de0374074913527f211940d280f1037e06f419b838d13e2226c1cb82b4867b289419e902f08ce417a024c03508de03a416982e3009257e219ec967144a07cc19e45a7a05e417c2ccc46711862c0c2458ae68b1f1a64b32455ba61207140f18337142628f45218a250b322f322a4c0352659151e6fa8d7b089a37ca29ac047266e023a27ec415082237d21f5d3fd285a43e489d83eb1211124e2a29356889f02c4535443f88fe236a1f5c1c500ad0f1e10e910526cd0e5e23486990d560e5c2b44399a5ee49c21cbc0e908de0b4c07886f5037a290c245889a871b287c57381bd294d0bce1b382f28607443401b830286f3127c20885150e3a12fa1a8c9d50f624c9a1a1c165284a2eb4332433d9ea6119c7ac41b3826206ca19dcac71186124c581433984a6289219bc2311b710cae1298a2e865308ac1188da8841f3dbc7cf809b0132083c19590ad1abe386433491e7221600dcafb96b9107e42740918ea11e3a0174846833509420ca2195cf9f013634147cf820f0cc60ccc8f380372bee5ae48858123065643e41128f81107e0cd4b3483371f86176c7da8be91f550cde63c8690866b0f641e790368657426c74f8f1b107e1284823805d0656422a199c0991b7d0bb629a9210841f3e7c10782ed282e3b5401b910d1cc23fe41608d1717723fc2176d0031ba2025c68b83f100c2214c41f90051e963fc47ed8649046e0f34159c2531425083e1598f9f0132026c8868b95172e083c65342b39f3e0acc17682c10136357a176c2b31f3e198cb5c8037282e442c09182c106060174176809b1aa63524661947f06570f34194c521064f11344ad430380760f8c9e290fd288a4e042a6911712590bb681e8d2f1cea3bb45dc9036858343e4b5c966b04a10ace7cf82b301321c32159cf9f006a0fc404c95a7172e3b8a14bc3e300a60f1c2ba95dd00764b5a13ad39307d60d42125c931255e131a122c0bf047b1ec4263420f806a0fc477141dd80821c140ecc7392232480a0d6c2551489060e1348063047e48140ec41398a66024a07dc41313fd024e009801f01261b5c51480fb02724bac0d6874103061cbc0ee8275163a233c32a8d111fc603dc72e41dd861e2a4c18083a105be041a0c1c7410ab257aca3685e10bbe116c22a91fb0a3a2c7432a80631802060a0d6c09302724bac00f8a290ab21b5c0098c45188e350c8318e890a3a03dc0c1872f0e523dec0d681dd049648f46fe844709ba0cca0eecf7b059208f20d6c01f188e311430585fb0359060e2ac95eb25ba51b209cc94b030604e20d5cb931cb9060e049801301f6007c5148741163a19547b440fb802609d407d80130126060c39494731ef64bac00f8a290ab21b5c2c485e9041e08fc164823d0e822c745878a7d048a2c84549828d050a271452981ab03ba1f2c2a34245a7d6437c55882cf0646208c54a423d9a86418c7448f5f01ee0abc4518a7d14ee0c3c3b08a78841f03ec009809303061ca4a398f7b047a4bac1348063003e28a42ac85890bd206b43a08b0f13de0914549837922820e620d6cf7b003e311c7448dfd03b20e5c7c391af0581060e13480630ab257ac308946d0bc2177c22d845525ba47ec36f92ed0a3a0a340e840fb9296004c04980fb0e82007c514855903062c3c0d68243047e3dec107828d27de271453e81ab1e69083e5498ab10d824f5439a8a7d0e0e0c8c54a41ad8026024c2ac801f1452060c07d8741243e27bc2f0820f21f215645878297227e525c53e81ad1b510a5e2ac8b0f0b1217a4122839d152509169f59257156229f417686bd035a1f444128548841f1564b008703041e0d6c5494183a52a18441218f7b03061d0458e8b0f16460ce43b6871b051a2c847ad89c527aa06ac53e4183848a007c83682b31bf9024e009801f012624340c18741097a09d628e8f9a8307060c00f809300262dbc00f907b1fda243427e872f1ef60e3c555843f16321bac8314183803e024c48681390e82252c25e4139802603ee00f8fa48127004c00f923f0606024c3a080fb228a1cbc39481390a3a060c11f860710b60b2482f864d150a2cac7ac81ab13ba44bc1468a92830748fc09c872f1ef61ca400f9145064e10fc525818327de254c3268a8506860cac3b391291535060e13480630f8904e63978f7b0e52007c8a2826900c617a425e864d1bf230fc09c823f0c0e293c42d8e850592567a09cc1d92a9e27ba07dc0930e8248fc1818013003e03ec58581830ee6169c3bc8337167903ee1348063003e0a5c09c84fd1ef608fc3268f3b187e03ec22d845d2822) (q (ReplayFast.packedGroup 6 0x11c93b932d230640a4a21806b20ba418c5bb86dd0e822cbc1db8b0684d70154193866120b6152407f883f24ee40ac833894b041f14cc237958a8327015419386610326083c8ba8bb1175e00d41d6883f24ee460c73893f91d063a245bb887283bf3dec12c8719148a290c26b81de841f51647404193a0b645d473f405586520c9c3308411032601541e5844e80ab064c05783270e2e12e41948661041e37cc2a3852300aa2b7456093d9159d015619387170822064c1be80f30652083c25c80af0a8e37cc2918da9005a13dc5c68b8b01fe0414330883d006a09ac026913b00aa0b7413a90dc84d737cc5c68b8b006a378c13583d3009637e227bc0af09722d6c6c984c901424a6a135c395027e094ca99826a86fb064c1938661065212e441e84110e2e228c1be844f87e220a4411919f089a1e847ac905f22da151490b437d915e284c2278adc841f10443308823233e111c3d093a122da150c90b4193864e198446481930202083c71f852306fa0fc40328e8509271bac1b1437d89720c9c3308acf060f49dc299419391920c9c3308329097220f40c98e7f1c7e15241f88e8503e61bac24941938e2e12e41948661006a053c08f830707e220a4467852324ee053c2998b1b032628bc27b837d10e9233e7ac8ef720be04b42a2927713a64172414c3290cc236a46fc8b8f03e6124e2a285b71052485a1b1c1f3092643cc4ec4307806a284c56e939b06c6034406a8cd108c21cc438083071285232625c83270cc2228c080820f0a4620fc93b80e91ce214ccac58e8291470f2c2a4444f86ca0d8c227891a907b3dec38c882584b22092018cf4d23ce3ff47c2873700621c6c732883d055e29b2423c545108d21d6aaf939b25fe2a4a439c4672b05211e32f871729962522412c7371489208e0998717233e2e843cf84032a59047e0a79199014a047c4a5853324f21cc458d435b86c60d6ca9b4821953a291a193d277064d123e03f848f09423b5a3edc4a125a51f46290844d094204a44ad46f587360e541744623826604b48f98e5c84971c741d184a119061e243f2880b049514d609f819489ef040437a432789ee0fac311877309ee479c00f83271eda1b5c7ba8f670a5f102c7b58f6f2b263dc2193c773003e1f6c31184f723ce00bcb0786d70f960c9c7dd8f8f0cae011c7da8fa90fa23eda193c6d72c1e00bc8f387cb220e47940a98b55024657dc19388210a5e3e0428b849f0cae048c29a83cb12b611347be452f8cae208c7c98f8d1f220f64290852e9047195c41183cd089a2094290895b09423b1a412c5171705208e79b8fad055e15bc53f48219c92102c7268e512b26394a193c6d723ca054c091882110463e0480b901f204e127c28b83cd064d208e7cb8fb11f863f241e68521089a19a45c14821ac1e3aba3f7c4a1093e3bb2311c4f71ed20fac3b9801f09ee47940a98f7b005e479cb0791070dae2d543e58fa51f16392c7d086510ade29fc1578f3489ef1dcc00f84870ee6208c3f7801f1eee3874abd8e291be2195c36b8e0b0a36119c1ff8e230ade564c93883f90fd61fa4420881b0c46208427b47e1888e0e943f048239b721fbe7d380991eed1f5e7f990091ff63f741dcc51b07711f46233856f15f603a4237910100ce0b4c51b47cba75a15fcb2f83b28f8f15bc2338afa8c3300ac114807a8773119c1e683ff0746127cae093390fca20641dc861909e9109e01b813d1cca3b645dc8ff4837b3fd47f585171baa103c0398c0b1fbe0e8c23394f923fa3b6409681bd20160ffcac992a1200e202c1f88b4528b239920dec691147e094c8ce92a31446060447d414d837a228203fc3cb084e2962018c14d020200c403f47c588224efa3bcc7ab13a91dce0038f768edb2cc49934767807e2eb235ccfd70d723fdc1d1848f03811c363cc93ce8e07275494092188deb053c0cc452f889a2e0a247c3d9079e3f5a246c80b126112161778253129911e6177825302ba4cbca509133148e13cc89a8a24878f10743f794c6872f28bc509848f08f2121444d8a252242287a160c3cb25f1083e0808e7e800f3e9c003820f221a0264713420f841e3e9c00382c1072e0c7491d43278cd20c9a18ed66b063a12341e38fb8891b19a4a448c7d0d210f1e24f910b024643e401a84190dfa07140c4c04700ce06240c594d0872f001c7d380991b850e368df80991c22387c33483cf093e106470385c30ff21fc48ea88aa86c31fec97c42c19f4e001c160431d8a36145c84342c1813635b20efc48d145d0766029941d29ea533c8db407186c20462003c007071a479c003838d0582001c1cb820f1f4e0e3491d803b081a198c20c910b006e57dc12390f90a5e1db42a18567039a07141e387fb08520f2ca228071120601bc88b86f50312076418e81de878f43e4112910b0246091c01b840d0cc620348ac870d0ece1c0c22683c71c8d1db688581230a5e198c20c840d21fa0f2c21487fb101a2284223876d24261c0a3b6c247081a198c3b3d159101a3df41e38fa88e571a4cb56470d881a198ca07870397ce3e3a1cbc38d07d6001a1c6c007221a083c7d38007071a48ec33184192342157c1e588a1088e026c88583970246318c681438d871a001c7d3820f2476198c20c82470136442c0918d030a2e127c1fa944518c2111c68f8d21079a256a37ed0fd1142) (ReplayFast.packedGroup 6 0x82459d8353031e061c54c88dd12ae1bfc06f84f302c106de370869116ed03fe289877d0ec6138c55b837f167502c6193866101d2002c9028f7b01621ccc38380ff009a4a9c89d942d27fa516c16281c509ba0cc207fc00b01d2214c01a83270e8a198405892050e661c043838b471ef60e3c11780ff036e011ca42945b16922a4c50284db09ae3ac49258914836f37cc5c78b19156a14b426b818f04d502c619380b11ef503fe7bd822f01d200d4193800b10a61d14902851301fe1ccc3808255149503fe193866101fd066e27181d106fe00f20b3c7150a261dbc3bb875d09c62ad41bf8b3881d3002c01a832701d201b40cd865f173a047c0b38717028606ce1838b1882cf0c9c005819b0cbe03a40d98737036e01341f2913b2372059a0dbc327006a002c036811f01d2066c5ce865f036e3f5c7ee81b9a4ee1bac72241b7864e03a4005806d0336197c01a811f173a105c93b85331632218c0a181b70dd6301c80086910fad06de93b805918063fc4348849f0d7106ce5ce81b1860e2c6a0cdcf6901d320fc005806d01d249dc04c8333033606b630e90d31bc9066ead38dbd0d7a36ea0b3c3e5009a059c9d0856703720f14398913508821c1c59f41678d96445c398406d87e201b207fc6f1035903a619380e90e2e3e72074c0ff064e19840b380e907e24f9419b804724ee252c2998a2f27360d9453d887504ca2dda074c3270016059c330803500da0cdc41f804724ee4cb4a2c806b129614cc0748a2f0ab606dc1d8843d14c5059e3309277129614cc58d411f869e495c87d90f326ed03fe193866100161cdc7bd871901630e3c61e8ab680db08442af916b0bae495c2fb806c801748ec0054065881a30e42e38403239210a202bd27716f9002e193800b023e197c0b380b100ca50b402b93fc80cb373429380351b920f3407f852d1ba24d0402a83f100ca374a07fcdcd006a2b3c1f88dd30e8a207a058c83f064e047c32f800b006a03fc7a38f4324ee02c47a540ff82ce0c9c08f865f001600d411b802b02e2011c93b81b307e237649c98061075a4cb4035854316ee115407f85f703de08140cd87150412063c01e419b808e17b441887c90362066c01080ad290a0594a55853c836749dc32f823701e23dac19c8f670327119c7b741718a4e147c93b8ff082cf20fc193811f0cbe10340058b9d02e237346d28dcf1b9201a43fd880d22b20bbc38b865f081a00d40b385ed0be2374c2a1840307e258841d84171823e002c1938b9d0cbe10340b88f491e8e3d0c03487fb101a5a448fe8eb282e30c9c08f865f00162e7411b92770a660caa0b3c417079e211a08fc19300160c9c0b8800b023e3f8c7ea8dcb1e8a08dc01a832702ce0fc47f487450dd6077c52183a504b2055ca178fe7035703c43394167823e002c7ea8dcb082a3d140158237006a45d48b883ad1cba150c22381b31ef6083c60781670355083e08f800b1e8a372c01591710a8645d472e8415006a0eb422381b31ef6055c7f18fd5046e0c9c3d0879922da1fc41fb85ed0bde1c54201915f06fa47a47f3827b08ce13d43ac8b02823f002c193811f02e3191c32c8fed00c23fa208fc00b1e8a372c7ea8fe51fc60c9c38b802b046e00d441e817103560fc47f485450bda20cc41b90eb0f465a448cf8ecf1cba040408f41ab98022f5c193804b04d905c61938fe51fc6148c38b82df072a083c3118171230a592420181aa841f3f8c7ea820f1fcd09b67f18fe92796591a0c9c275232502c6233805507e23cec032c74501e243c202ac3ad27f21b02005c83f00aa019493b800b066501a620b96b680cb026402ac3270cc200d4194805500d20f941f88f9d0e8a02c46f98da91bf22e3c0ef836314860e94032825902ae0aca058c06907e200d419387450cc20ca47cd82dd064e198403483e507e201547ce80b100ca04140c98f9b02ae040401a826d0766163c3da937f285e124c8178e8520e2119c5398ae7016e249a136c3270cc201a41f880551f3a02c4032810503263e6c0ab8101006a1d141d285f503be24cc742812524ee059483884790909064e19486611ef609641c7896704da2814a6489e6816301a41f88035064e01541f28f9d0e8a1984194819302ae3e6c15980b105bb3cec375825314850ace3a283b30b1e50bc135c46904d61bac46d8aef08ee2c0a135c5a720e102c61f880350e8a0f9433083a508ba077c8178e85008e49dc03393f920e20b1c23388c314e602c449341df8dd615145944193865219847bd8259071e1c6444d8a43140a29145b6927b12ce064c248848b145e135c50f41939eb207cc82f406986520c9c3308069056501be4a588f280d301541938661006a01bc5c58b8d1bea37cc1d681df00d217d40c991931bf20f4c6f1419382ae00d41d68455062645c2034c035075a11548b880691be501be01a826b075a01bc193832903260b740ef95a70675015e02b8908867717dc08281570cc249dc19d8b77087e135c1cb844f86be2a4a21fca51041204940c7943886772f8493943138a9a1bb48fb804b0e5a063c189406f84d60c9c01a83ad0cc20b7422a917100d301a40378b630b960cea1bec157006a1b7c3a2925712e60b341cd86ed04a602f219dc33b090210fa0efc3290cc23dec12c81df071e1c6452293eb14090b7601a83ad22e219846188c33107e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fa033c517093e1bf2030c0310015015e38d814680ab1c742908064809b1e6c1b0404b8e822b32024c71d10d6239201ec3d90fa100c6345801f0d11002e005801f090e00f4005801f064e1b5c4868031008e49dc0b88013028a400419a8ff11fb640143758049129210a47fc840f23ce3742024c56f006a20043fe878b0fea47ac2da854303de0ecc033844701e6126a01ec03100161b5c7f4801f1fda0c9c486803524ee2ddc7f18fe70dd61d043a28b388063002c00f85e9064e1b5c486803d2c0a49dc0098031247a15948838901013201247018b970f9a149c96e955d163100c6005801f007a49dc19380130dae243401a80990092479c3a28dad1bd2386c70b87cd0061012601e809900160c9c93b8013003e2ddc36b890d006a015c29984d527ca29ec58c96ab0f9a442cb5c90f911de062201ec00b003e0c9c36b890d007a48f4480804724ee2ddca2d8049118a2d2451984d71525012648081390a66252c838881f20b900f6005801f064e1b5c4868035007a479c3a280492b4e49dc5bb8db9009a012c3978157041229443d9809328720494741404bab4e49dc026801f16ee1b5c01a87450096015429e94fd00c240a4935902c80c315bc596939f0dd6417202acf7b045a0e3c00f816524960154375905d01261d040c3832f1731015655a817f1275013636b80350e8a0404789845d02a2115c1358c3280973dec36b8c3f20e23cec336874116aa28e474240318ade07cc018404980161b5c193801f121a00d43a2903320f6418c93b86eb20ea119c0248b02807b49dc09c8f9e80632cb411189d8801720fc005803d18163fac1938fdf0062479c6ea8ff5081e49dc801804d200e012cac986912015013693b803507e201845ab805480973fd47ef900308ce00d4803874501e22ba48784031801600f47f58fdf082e0c9c7fe852500623fd4025806d079a57dcb5c90071db2436c7c24031864e002c01e8feb1ffa14947ef84171fea0f3402595f72d723b647c2803121b60fc4803404ba4ee06f4801403d907e012c01a8327009a214c3a291e7007a19ac0058c4100b2026493b81b700de434470c8b390e823892026c04b23ce00f400591bf0096479c193803d0cd6002c01a809924ee381c70c846700aa0fc43a2806f01e22c0a025c327007a19ac005804d00965ae47c2873700ae06c438d9277063a4272037d3e91c0d013691d804b864e00f4335800b24ee02647038ded1c320f341c683f100dd00f60058327007a199c83c806122a500f60058c43006a0c9c830803d10a641e43a286eb24ee06dc348907316721d0483f403d801600f48f38c43188200d4193804d02ae01e41f88dd90dda012c9c983ad0a5a135c167839506fa08243da952480f3002c8309031006a0c9c83c87450dd649dc0d59072809b002c01e91e71bf63d741148c43188200d41938f8504b20e3c5028b6d008e49dc5a496ab20e60b4c17f91cf08de0cf201ec00b064e41ac01e910b2d723e1439b871b071e2adc0c68b1b0a46418201ec00b20d600d4193803d20c201b429190790dd6047c0d9403d801637ec8358c43188200d41938f5d045200f402683f100960b3c1ca807912e61bdc36193a080f3002c6208035064e49dc8c18b7714f50136193800b20d64184291907903e61bac0d9834f24ae43eca0892bb12f622444d480b51d0d00f67c2871b1049002e01a8327001600f48f3910b2bee0fac123966b21f2047c0918737044a01347b287191ed2197c5ce8b370286123c032404d801600f48f38327048e1cdc01a966b023e442c330804d00ae06c438b8719068a06e4810404d8cc23dec38c838f1f362cdc55b86eb031a41a42918b1a807b002c07480b117ae00f49fe942d07ca01348ff913b121207f41e286e522421d34865403d816203a401a83270016214c3a2920501be197c0239277036e05c4a2d814501fe01e438a8209016e00f203cc853006a1d1432f81670336055c0b89277036e01e40b0419ba4ee06dc5fe8fdd1fb61a4437592011fc101e60ab81710cbe103401a88530e8a016403487fb22b201e43758f7080f32f5c49d8b1909ae0ecc2a185ed0bd601e486c8dd682cf49dc0a281710cbe103402c8dcd18063f5c7f98ff100e61a441e78b2717aa1ae47fb880108061d04ab84161966e47a41048b3b007a2c140c7818711ba255c24184f31fe103fe32f840d006a3d945a48719041216ac39984db09ae1c1c53283ad07662a241e585432999037e0588035064e002c429874518023f8c7f486590dd649dc0db86911fce2ce43a08fec81bb119c87840b1816210340058853107e569c93b8099066636ec6db90bd1b82564c6e240b1864e198407480350016214c3a280b10e2a1c647bd815722be059c0cd8047036e082405bc187011902c641f80b1064e198407480350016214c3a280ff24ee06dc05b8b8d171e37dc3488b390e8237f205bd277036e011c42980350e8a037c0ab866104620d6c0b084d70766150c06e85ed106620240e881df06be063c47e8a1f13e2289444d86b5016e0bc421b41dfa4ee06dc0ab8a651042055c1ab8eb1290a049473f86eb1d090746521878506be071413c894e82c3113c51740ff864e002c0748853006a1d1405880df0a2649dc0db8a9306be0cdc52540df82ae0c843308b37127a457c19b91e9148a2c1407f8b1b036e) (ReplayFast.packedGroup 6 0x33eca59848c81df12e402980ef231a0622077d3b901dd00f620d8c951946324c654864f007903be05b806309721a3c99d9305108605740da820508ca03bc6648d611836338a077c68f2676210c25c837103464c14169820501de04e623581f90d4e1aac9ba40ef883612e40da933b0d1e4c141b882d3040a1194421815d073e102c211816703be090cb0683cb22fe11ac0fc86a7081202d42ec8533041e048c09c87f9101651ac077413988161fc489c813919b906d6982805329024cec1b8868f03fd068e685805329024cec88d884302ba0e7c347947f081612e420d81a31272056c0da8d090bb645fc0fe8c9d19a632e4aa4874883fb1c74262880b2272333a0dac4b9260a0b4c1028465108605748bf81b519a632e43e08f80836b11ac0fc826483470b44169933b0d1e51fc02984b9020607f4684917f034610940da883b19f620344a041fd807e57bc16882d3034607f212ecd011a0e196c1ec805519a600f465c40ef81de331211ad23d19e908463fd9159297634220a3c02b046e4a9463240ef9a962d1466f40d9807e470c8d2834701b102de25c80b70c26051c0c480b7028e018c10880ee81631c3c05841dfa60a4cec0b381de8423018c0a3861309721a3c1b8933b260a210c169820508d607e435386ab26ea025c347837105a612e4309933b260a081423586a7016a210c0fc846502ba0e7420d840b0846059c1218409001a17644a58533041e048c10887f90fe244e409c8d988423102c916946b1c45083e1b382fb03310816029820483ff0b441698053290e083a077c09701de19242f4884302ba4c1412e80532516521c20d84b90d1e0dc499d816b073e446c0da846508d61a64353873903fe24e40ad82350e3a09cc49e8917121e593417d8287064a1aba0ffc0fd034506d6324841b084a4e0442083cb1002170c97c8e0281df4c1412e80532516210c20d861309721a3c1b8933b02d60e7c88d8211036a03bc0ff84b902b624e40ae846508d607e411a82658d3210e413241b5836a381a132c409247a0b2411142359f0235dc5db8d8e844723dc2ff82728423014c945884302d64c14a4386130972083e07e81a3040b4e041e483e303bd068e01f913508d60084355845903460aec22841ff8792077e9889631235105c62b0817081df0f8c9c080ef2c1a15e4a4395b10cf6077c21c8215252e11aa0fec3c90b0257648d441df87c656c42ac89f90bad0746087870f13e506c616982d12b3106ae88b85e68337295c2b78dc0828f018c0cd864903560e8c1e8814721f200ec04096b9006e505c112812303621c7402a94992a523b0a0d8cf7d1d7a2ee4723414783560f441d18063033619242ed80970836102c0d881471b7e514c12f8dbb0372170c6c58c830ff5051e324840b028d06de38b8c7e836306ac031819b0c92176c04b841b073a06dc0d8816f28a65a9412f8b7f1b1636eca238bb91ae506c620581b100ea3664a698d94836f0e7425c842302ca04fc608926283630e8c1e895c1073a102c25c842323024b542508d9902ca04fc93141ab80c6025c0cd8db721f2090411292a90c92106c79981ab22da20047c683db0b8506ae32485db0816108c2f782352ba5066e25c8423036e066c954923f006e0fd40d5419b83620f440db8097081636ec0cd8dc0836f025c0d881b7247e00dca0b8faf1d922ee472a41bd80ea4efa0dbc1b70c2612e46e1867b0ab206f40b7808d28a605e4797801504be0ecc3db81d1080e4894af541d182de1d4428841bd837a36fc1d1840b093e30546dd8d8b00ea0f1a0decdbf008a0f446dd87df08ce1f943f4880d100e06cc5a18d72837305bc046801b02f212c480a956f251a1a9c34d41b78846184c25c839d2d72370c33d85590486184440e81cf28f6449c86f8a69292229ec5d341b59b3a2ee46c241b1812e06c46db41b3807e470c88783af080e1f820d8d23f1f2906ae50390fc833714840784171a4de38da05bc0b7012e05c20c4d30504ba4cec421868f00a600ec9548037221659fc010844101d64e041e48a5b114105c66e28037282e3b2c72b8bb91f61059e33d8c1682c330ac96741459bde48fc82a41398832145ca1b40b780c64b1c04b8145016e4aa409c83dd1b7e04e432d884d02ca102c28b92f90ff61fe440681610476362c4988db482c321340b291df27724b1407f8b8916f21764a3441398cea370205bc42300c6025c0a28675258e4ee400f813902ce43e4b5c910b044a048c0b08f810e3a02dc2928fc482c3108c28b849f02c21c7405b41679b7e196c2058db7028f534c6dd41398846018c04b81450cea21340b2815d258e4c2c9dc801f0972051c87c96b922160894091818102fe04e40da8517093e3e4c1e884230ea6058438e8aaf00ca2c8c3b48fca82c33e241fa85af0e2e29620a3cdeb1b36385c2508517245238120a2c675109a05940ae92c72772108c00f8fc7028a37b46ce8e190942145c9148e06828b4b1c211801f2d72442c7c28fc102460f74211801f0832145c24f92271f9904e638281ff223e228208fd51d2c31040628b884302ba486c3e087bd08ca1ffc160938081ff4b2c130934e81e34fc4966946a81d315bc56c40df862203f205bc3dd0cb6019205ad33b27ba4c12058c711081101e611b94b30e1901861e795c0801700d4005804700c20fc43e7406d8912)) (q (ReplayFast.packedGroup 6 0x393c7d48ec51efe0e8c1e88045055e03dc03a80a1016e02e43d787a722da1e1c0d494ac835b00340c4d10d0311068e01380251c81025e01380251c85003604b800c828b0e0c3ad8761149101e607b8eac801b003401e8063028a4ee4211801f109a19d48c692c7002a06b41fa92a303460eb45cf80791bda381c70c87e71585068e206918d002a477c963867508460fd41d683af08b6115487f819b08022e6c5c4865b040d066e985884d04c210242838640828b018c211801f1c2218c49dc8675258e379c7078e0d0cb607a2088c3712c1a4e0416982d124b9003601e800d012e06e41088111084646446d785e9028a38247868e1b298e1fb43cb819b07ea38848ba81f50d1a361a0cdc4230cf6004c7824111822201141e8842323223c3413683f522ea099413d89e9182a096c0d1819a84f73c34136917504ca30546e0864f0eea1d046d8864f0eea1d041e8856f13be096c9f887e9103645d447a81f50b66150c1d780150116057413d8d9501ee35c213dc4a31156382a132ce171b0236b41328e0284db19ec2118dbf0026371a088c4232322369c1368deb03ea0f741fa8de522ea35e407b8df10dd6044413ac6c50de504464cf88b102224cca136c4230cf63c346f880131bd109aea34882c84cb03dc47a4211837208446e24213a98e119c24b416389560504a6a816502c6550c79e939d10920642108cdc30e1236dc3248dbb081a534c6df4207972e534c5c841b3881a216c0d9854d0aba45b48ec8801296e44420d9c85b02a215342ae91d9036507a6a698e00801b00f40dc80970019077e112899b02ae4d84266820e801b018c34781df0019060e90292851eae060c11f856503d2519c37482c4801b37140068dbb0a3636fa006c00d1b82193c0298dc71b7e13e43a0946b07f20fec313420584861cbc0ab881083fb014c22a80ad08d600841d3938083d301041038c2083bf521c07081c081870104a43805306e25204982884305a60b4410381390792261cb189311217e008420480c3279907061f1960d0aea521c48e840927021a3c1b882d32bad06e604b8dbc836b055c11d918f073a54449ce82a68367117442d931509c9068e32181a30c9e55e20d1c4231c2e004c71140f18c1e24bc93740b78142049c15793aa80f3381c28d8e1880ab0e040e8403d807a33e401e8079016e36cc07883d10346442c0a98f65024643e41128f6b00aa197c7bb41a3a216108c00f842682c3508c0dc414d8f6e4da205bc079007a02dc87c910b044a048c0a98037282e3d9407883a307a205340b081a31da23fd438e94b313e9068e0d18ed9177239920d1c64900a9053620b910b282e00dc09190f900c605847b58521029a514c973816f00a2099c17083892cf243f445083c10a223ddc24e86530df905362058f6b0a5e1564450844712ca3dba078d417006e396c7668bb91fad02de2118713012e1e3405b8d8d1b9a128403a83d1082e0e8c04b84231222102c031852117720ee407881c123c237446e98dd5007e4b9c2ac8f2f003a0ecc1d78fd1088e177c2a0856b0b824ecc3048eeb0fc902de211871307a2105c3c680970816373429080f11ba602dc6ea864929a6170c6e887fb182246644068123027e47847b2844d17b902de0b280970ab202dca298c6b202902de6e683d1082e102c9a08dd1262e534c3f287e90c86203440381b3016d01e601e807882031064080407980f2084c211801f00a6521c25c80631b6600ec01b94170d1e48ecb379305108643e404082d302fe05341e486330c5e18dc20487730a0a43cc53d414d807644d423580210872053205bcd7516863732030d3c900a6521c030407980c602dc01d868f00f102de99d805325ce02da0b0cff71cce2ee476d40ff84de471205bc0b7012e47846e68bb91b1903be1048f76816f018c01f807980a6521c9828843251605ac030d41d29ea0b441e4913503d10136b5c8f64807b018c05b80ef007a33f420b803b0102048c87c8241177a089491f9417009a4b1c33a947f1a0a342428b8d0d0e3a341c03f9226809b105c87c8241177a089491f840b1a1207f4685403d80c633f401e92c700f232646828073073a19d4130809102ca108c00f83a3009a08ec07f92cb053617645b5864300c10136667812d1a120a8c683802b046e196c1e7804d279d01e69638c9922fe12e4130809102ca251433a8423003e33ec6848d070e3a552432d83cf00c900f667e806302c2068c01e8d0b00c6077c102945302de5a9412f8079047606d203ccccf19ce0e8c03c8d08840b08146824079805604b403c4205882e01cc1dc83a31a9a3364a59812d101620d46a841df80c6090c0ef945302de5a9412f81b5873a105c5a78ccf1a021994a2383cd196a1f44321864f28f6341a01ec3a3081632b464a803d19561924a5987f919461484034403d992a2d041ce8243036a329ca29816f02f25a9412f9447007a156414c41b580ea105c0da41a39932342c09f8c1103bd058667e81a319f6326420b840b02c2342c684954903fb19241088c5d1a01058664c842303fa4b9c02181611a1612e44a28073082e0e8c2058ce7276e1e643cd87e30ff6333c68084a1079a170c3c486150561068e67e81a3193107fe0b2910f240e47e20d1c1a303fb342c0efcd05082e01cc1dc8d00836b0ee465141a3a8a6097c0dc4167999e) (ReplayFast.packedGroup 6 0x514c0bc85e92d7243e413494e104a2099c16b8389021d0196886809b1a065ae4885813d00fe026ca3f8cfb2216048c87c8225001e0034331871d00c901fe886809b1a0601fc02ec139001a108c00786630bd25ae402e910b027a048c87c8225006e443404d8269010a097203fc07f2d72442c09e910d013602a4681410f8a1a143c256810e8153003c04d85e9074602a203fc139001a442c09e812321f20894b5c910d0136003c3318d2d1a3e335438e84a100cb01fc032413981361a3c64c910d21f2442c0918139048e0a5c04d8037282e051c0a08d02828f026c92a4141844a026c007825d001e003433184190b8e3e0209cc00d04d2003c2f4923a821f12bc0a640ed8e822192070d1172c2a118a042d30b02f205bc04892e7006e48ec5ff855f11421edc395929903b64df417e86d329da019e231843b0a2101861af8254801f026c684809b0846007c08780ed220e0214033806101c2340c685803b006e00346738d0719f632d41e781f3001e1f943fd93f325f2010c9738d0480cf443407640618846007c04d85591a06018400686571a1501860768061001a442c091803b0766026c211801f28fa09a40338d0528a605e40b796a504ce1edc1c4850f0a22144c24e86fc8223026c64c410f8136018467e4101ac621022030c0ed221a018404d868f1abe0034076810f2bba35943348d57006e505c663810119c1043e03080ed001a01f6134923a80c303b4b028423003e0034134803b00a6521c8859305251643e4030967900fa2282076c09b25060032074ca0f1aa1038600686570cd2359a06fc45d02a23a6206cc269147e094c7a0821d12cd026e04d800c80fb014ca43807d260a210ca0e928b02f203ac16881e48187037c60f40bd80ea333a05ac14f02060ae4990917701a902a668581671a1100f612f8576802f19eca09400d801a33e400b803b232e003401e8f6c80d300ec34781d880971294a2986350c41005e0068db2802757248ba400d801a00f4681910d007a003405a8d0300c6004c211918d0cea005402883f5075e0eb487f845b08aa066c5a7840080270034685803d001a02d400b8d0328fa108c67e8c99081e004c0348f0d1a0a02a4a4294d513d20fd47b9875701da53f405e959308ce012c6b440a981520ffc68040a99a0e193c0544069881e1c240348d5e8027108c6848f0d0cf634140098d0c817b108c1fa8f731a9603a46a840a9881e01cc1d18f7303464b542518cdf2b263362034cd652b26353200bcd0b0846340c2f487090c92005c8fa8cfd015201a405e948529aa05944f483f51ee61d5c07694fd0d022b7c4a88ad5158e13cc2b78d5c817b108c8fa85db0c92103415191952b6e150c9d680bd02ae3414206842307ea030c09289190ade341a061ccc52b2632fa05ed549290617bc41c882d196251a466140698c9217a42118069290a53540b283f51ee61d5c0768681158e2b7c4a884f31a0901a62ed8ccf01b2051c03440a9881a329c65495931945005e32480631a0617a4384947d19fa326407080c302220504a4294d502ca27a43ab8017015602a41ce8315229a0654892830905f60b5410a91f702960ecc75a8cf709ae02f4143843e8153059406594d5015227a4a4285e92a92491c08789070abe082c0b141118bb6192420681110546157c105919523164d9c12d81b50a2610a440088410c4a34143a08d0c8223018c06183a30bb6192420695490222465409c8cb119ba3364a848c0e8273176c20681391a0904466788ccd17523ad2061c5db0c92108cae38b4b018503862f481a5046e03844138141290a53540b289e90eae005c05580a90196043c1ce8315229a0654892830905aa0bec8fb83b3017a135c14382091a19043e1c0814104ae043c9238695225a0b241cf819101e6506c17a40e181c204440348ccf028f08dc1d185db081a04e65d48cb480d3055c11b802b00e6176c324840d1986049460791850f321e6c38a966d0ff612746a484e30a2601a2088c5db0c922d3c06140d9999e03642069469105a1e6463295a31a4903662068cdd1f0203646ae40e1999e08dc2ed83a3081a0384a348ba9105a1e64a5695a30a86216c65c40e1846e00ac2ed86491f0204ac8c287191ac503660958146818745d41e581b2816b02d401e800d221a340a05ad3b900c600f40068d03016a326420780d900a6521c99d868f06e203840c181b105a6210c08881fd02ba0f2c1029561196a303c3cd87fb018604e46b0884f19c504e6a358d068187068c68240b59a12326420780d9038202d4664805326761a3c0468ce3018635840ae8f3f109d02d6207805326761a3c1b8808f011a030c169839f02ba04e46678425079220ec988963122b21a9420480b5093a077c3a494ad198a151465941a38a363ba206cc1a3015e21442fd885b22ea054427080d9081e06a4a43924e835335ac6a68d5f271a24dc27c8d6c834717a442d885109c2014c1b8808f011a0b4c85f813907910366270815110b611745a08cab040a15842a880d923b244d422f400d807a00340d181a90846007c0d6910d1f7106b60318037221a19d47c783d1282e393c8858123109a05749638ec5014210347db8fb51f7a04349aa8afe83534ee40d1c00d007a06b40d1910d247e3ee20d1d10d25523ce495480370346505c885812321f209041128fbb1f1e))) (q (q (ReplayFast.packedGroup 6 0x154c7e840b7812a084203fc1df048a19ac0a0867307fe002c05b833d068e060c0d89417006e07c41ea8045053601fc18e40b78ce6002c338821507fe1a04a0b82070656084415983d5008a03dc0f880b68d0302e418981b303e203dc226868d238e124a339c20b0ce20f3402994170d1e53d415981fd10860f2419584210a2a057490a4671806e0f32337c0530d1e4c14421968503f25a82336c347012a060a335c00b0cd3084404a82148ccb3d1c68981f51fe5198e2f4834518fe422232fce230a8a36c22c0c1f71c2d07ce7a08d4b03e633ba1cac5810ee50dde1bb839486470c8c6bf465b8462196a2c0c6370b01196e330882287874ad41b942ed8076258c94482ed0aba248c1e142ed88720bb232bc44706e5194e28785dd0ab22b148a587528a3f0a84899851e819b4424066464f849255a2324d25716e51906a0890f3114113f6250871d0822113405084c709fa203c42c87ab07ce3434683838f0a46577a11ec44d047a2752016c02d001f11340074379889a0de231bc6430cc21dca31ac7190e3a0cda319c3df07aa3f720b4c133089a05a48cf46318d3254aa317c00b02991896005832e8c474834a2a45b7a1da2502037c06f0cce16da30ec14f2631185639a82088be717cc3f2460f941a224c2418a1486e70f4c1b945fb8cb22e922fbc43b065917b61398f888bd731ec204446387be0f54828432d94c60cb423141b7836e438a2ebc65d0cce35b22e3c2310799170e29584a5235a4f0a2e0cb95172e45ba2d9cb87171245ba2d7c4671be116ae43f887b08ea21f22d3c4670775156e45b8b368933156c6b283d31a6506aeb2f81aa87770eec3f488070931160632c82648af312e4209800d07d515de1ea83df208d156e1ea83df209d15268638bf28a8f1c648c2453da4ce0b2436988a08a5f45bc840452d901a0da438a84ac85470ca44ea82a282a7054c99a411f8e0e1cc436586c9023d02663098098800f190c8a980068a5311344ea87b10959149e09a83e68497092c10344e3889a138a125c41104950126208804882c352d40b0420f8736083a1ccc3d307310f1e1d183c687cf009496c43c387ce0f0a032c41100c9001e1348006812713a40494525880e598a290d329003d0b6616882d88a3f257c00f451b8e42007a28bca71003d144686a801e8a1f19bc00f450d88b62822283c41d17f114162ed8dc489fb1044769443d887a1dea27cd41121e64d9a05dc523141d0046208871d026a131c405880f0f121eac00880ba89ef15bcad944e58e822712271c4a113aa1ec425f44e18ac211848e142ed87c24a241d782ed2ca5135626a83df07aa40fa26acd5507a634b2264c5db277d130e6538de92442386225eccdb00bd12c623387e9100e49a224bd565052d0d36209964484670cd435b8515078a10fcb2e8533276105a687684ac817f1134099841307fe125c11982af0f421e74a8687d90f56124c78880bf01ee0a5c04f8383065e12c438e81692b6a0d32256c4c907f2130a24bc12f276e0ffa249c12f191e0ffa247d5551995123611c93ce890f0fb49cc443987c242040208bef2512155421c846b05c616049a44485a3c6120610480e71f1111e623c8c9f07be37aa23cc3d507a632a21e1d5450b720f0a22fc45f298d119625182da88bf1fb43cb868c801b003427e42f3801a0bca22bc00d0da104be006812e88a30034925444f801a19c2220c00d28c510fe0068b8e885300349074427801a2d6a212c00d2c21108e0069496883700349f34419801a41fa20bc00d16b9103e0068bba881b0034621440b801a30da1ffc00d1ef50fde0068dfc87d700346fd43dd801a3bda1edc00d175d0f660068bde87a3003465043cf801a364a1e6c00d1b710f160068dfe8783003474243b9801a312a1d8c00d188d0e5e0068c3a813b003404e4395801a14a21c6c00d20f10e0e0068d4086ff00347ae437d801a40c21b2c00d1f450d8e006907286c30034743435b801a3faa1abc00d1fd90d1e0068fe4867b00346fa433b801a41aa19cc00d18690cde006906e866b00346fb4333801a41da197c00d1a790cae0068e4a865300347414327801a3a2218ec00d1d010c560068cbc862700346bd4309801a3a2a183c00d17610bf60068e5c85e3003483a42ef801a350a16ec00d20d90b5e0068fe6858b003483242c1801a2f8215cc00d1c610ace0068ec08563003477f42a7801a3c02151c00d1df50a6e0068ef8853300347814297801a335a13dc00d1dcd09b60068ece84cb00347f4425d801a41f2128c00d187d09160068f9a842b003467f4211801a3da2105c00d1f39081e0068f8a83fb00347cf41e9801a3e820f2c00d1f4d077e0068fa483b7003481941d9801a40b20e0c00d1ce106e60068d28836b003481741b3801a378a0d8c00d205506b60069028835300347ea41a3801a30620cdc00d2069060e0068d3a82cf00346a24163801a34e20a6c00d1a21052e0068f44828f00346764141801a3cd209cc00d1b5104460068f5e821f00345e440b9801a372a054c00d1bf1026e0068b8c813314743a084bc810b2eac590407f81ee02da036d4871711019622690d6801f0abc25080a104890036211800d001e002a02ec0a1024e01b405c400f8292003600680990222026c8868d0300ca443404d925500ba003c006813900ca144c0b792e700a2) (ReplayFast.packedGroup 6 0x22844e789d7282216344f0443587120242213c42500b60a6c46f442593ba27643ac89da87a3014c1e84417a82e142c25b43fd849635621e8d4f507910f3e2c1852486b743e4112803b07da1b1c1e794450a86190c223843506b50f3e1f68a58873322dc58f842b15c10e5e9b39081070e10ac1bf8b1e870f25d458c437f8d9622da1bcc41d0b4d0d6e20891d1097d06760ce8bca86af0844118836486971b3c4bb41a3a90e068a0b0c16107990d1e2f486368017052400540b98172171c1f5431d808e05241c391c500d50c461888897144e122c50d4311862222542418a20862311dc23a889c861b288c50e847708ea22641a78a30845b19441cc4227844e08b409c42fd84aa13ba178caa1154611d423b8aad218a229a132c90d003e0b741c6866104c90b76333865906b50ae612582dc854f0e0404842a3803e004214dc8dd0eb2236a13dcbab160d060e6ad81830a3a09ea14cc3e1219d034e40c883b2b4a4e54069427b8a16354a138c51d04db119cad687de8497340c30993f7002108ce2158acc837b06f420441df8bb6077a117c6f126c5080610088f683b3176c3228774837b2f1c0de850883831a9c25781bd179e14220dec4af2ce106c635585e712fd06a6405882d256e271c42b4177843a0c8c4e2899d228a53044e089c30ee226220a3c6552945034e2ed81468147034c06a80a32a3d0586116821082971a143b941478c8e47ba097d40906fd044680093f11fb5032e7fb850f1fe9030e2ed8645147502de1f08fd6816b07dc0fa8f46813f19f462c409780160bba03fc96f053a3d92032c2370a8a152403d40118022082a02bc165019607fc09d839d0186064200bc4a3078d004600b9417048a004400b8037247e0524b5c83ff084a0d94208871d05661284195844d0142131c40787ab0a4e085200bc011048a052402b80170af2025c032933b027e30441e6821500e6027c099807e80cb15e40a480650d1e0f3410a832b03be01cc1598365040e12844ea966d0f4d01962bc814900ca0c4c1e883cf084e0d4419a40658292085408880730882019404f80b506c6076415187a72cda0bc205ac44d264e2594407877904f5027e1938361065213240e040658882210c0ae80b4802f025c1ce801702ca04fc05b9262802f025c02b83cd0292019410a8243073a514c12f817909d209a403181df06560b04159801713aa56f404f406580ca0446099812d057102d619587030565025e02b8149025e02d499d80b7012e0c4c1e881b3066a02fe07b83d50962531a05bd45325ce097c00d8160812f104c99d8096816b015c09783ff02b60f340a4806502de05e4b2882150a260cac15981e50e3614a2032c0650826025e0a4807f842a0cac0fe964f040d0196347884302ba11040fe82b308261db4195405784d2018c0a480570af2025c1ce8065267605948cc8c1f0622032ca2383b1081a105c04d83970346176c03993be80cb015c04b839d0af200fc13480630292019405a83eb07ee026c1e885db016e01fa05ac14f04d2018c0a4811103be085405f81fc80cb014c1b88843260a02d49c083c907c658c4032409783fe052422b80970d1e4b9c02183cd07fe051c0118214828f077c0a382b1267e191c14c414780e60d9410385db083e092a04bc579079a0ffc0a482150046025c0fe81df017f01cc1b284c9040d025e220884302ba07f40ef84210a2a025c15885b70919025e1b285db2a26123202bc03f00ae0e740a78147017e025a0a3c057029e00fc13480630136051ca29816f05b22eb412f9236828f09a4031809b2ab60fdc1218232812f090c0a78149028e1adc04b91790a66059c1779189263e0cba0a3c14f04d2018c088d45302de05e416c8bad04be0b041744097829e0e741348063088245e42998195264205741b881fd2452081a02bc1ff079a052410a83ff04d2018c088868f09d2104c0ef82b303ca015c40588150fc61e8c0d880968223104c22b83ff03be07f42108111040e2594a6384470fca48f43cd809682230acc1609673108619bc0ae84090bb217842ef91391fa21e6491e8096817f05948cc9262816f514c0b782d904be511a04fc1fd03d21a3c9f88206812f0f3415995a302810046008866b2d720f3203fc037079e06cc0de833480d3104c97840658cde1022008c24500fe025c10581df07fe19ac005867100ca02e431782fd06b6505c07b844d004a176c136806900ea12840d4841f002101961ff836508221c74b11883321d601941e88315282e113409a849680cb0ffcb11883321d646c441887ab105a1fcc325822f0e3a104405b941702ca04bc189844d00ca0de429384c70a260cd404f83fd093a05dc090873d061a47b4138834a816f0acc4ea832a812f0ffc00580b7017e052c0a382ef02220fdc20c8327012e505c208871d026a003c153414ba4760cf20a3c3ff028e02e40a5862f05fa0d6ca0b8027026a104438e800f04d9051e005923b07fe0fac09c83d10626588c07b844d10621eac24940bf801601dc227866d028e044405f8326828f01dc097844f1e620ffc005841300f61e848b681472c46052c05f82fc828f113c03b8361017e0dfa05bc67107fe002c14d800b0cda002c05b8383028e0534325802b267d01fe03f91070cd60f3214dc2ef012a0d5a0d8c0db079648f410382c107b207f49d98f2f0ad6)) (q (ReplayFast.packedGroup 6 0x1e0c25e8d0e80bb34846928d1f1f1212c4693401989d207cc981848702b24c1c8ab85310a1e19f45d5805d0032348468f8f892aaa349a02ecb6b16ea2d4c5b88b610a3a1bac3a08496803313a4983850f1756124c24381f303da19f401c86430a624c0c0ac81a1247a03a420384a9094e4ac41d9801500320234047931b04b6476491c805d2a0a32fc65d848f199103a6b3b84de80bb057434a87290636139c26f945702fe05f424e822501d201741578cf70a3a33ba074ca5d227a22e4074405d80ba339428e8cd880bb00a490c87490f7e1eec1fd88410f5601746a891ef1a9d068622d84550696497c0d0931a82b3056424684e9090e07cc98184bf0c26092c11a8bab260e14c433e8d132aaa3dda25fc4bf1a2a34742879306891b056427484b9091a121c0f984bf1a3a119623290e6897f13a4981851b04860e7433e8f1f053e433c6b78bab1ace34d487b84670dd62aa45818769161112360ac81f3046a121c24644bd9a263ddc68c84b18a2a09ea246c61309d22eac67c82d90cfa1614686939f1a0d09ee3a08402846b33f40f9d43d0d7d05662748269091a07cc13d83fd092610245d58413231217644e69303046a10842588ce72816010491e80db0492574427c8447097a0cfc698815901b912f68c4841300e60e8ca0384051016354466c851900d112c630c8799199e51a467e4235a312104c0398ce31a6a353c1d1841d28d210143cc84470c3208d213dc53122a907ce203848d09d22eac0f98431260e4e2c1f6968526065a3c2bf827b01ba35446a7939f1a5503762588d6f1a6a199c06e44b18ca21f1c9358d3684f713a46b38d691a62352c32a874108ce09ea0f9c48d092613a45d5849d0cf21afc98181591ace35a46988d4b08421d04233851d09ea554c40c842b0a621e6c06d824b1e76104c8c4861882b3123433c86bf03da00e40f98513085e12c428e851516ea35bc69b824b0ade119c0ab815916ca2492258c5131aa2353c69587410a3215bc125872f089e2cd43b78b3283e719e413484b11aa2353c69587410ade2c5c21580db043a07cc4eb44b18cf209a42588d6f1a6a1bac23383d3097a036c10e8bf5132d12f633c842b15ee457487b890127ca2fd42bd44b199fa12be2b7846715e610ac93e449788562c848ae90f727ca2ac413c857a892709346568caf19461d0428e84930cf232a435f8403193d124e1268caf194614743a0843127160fb464f840319511236873850f09d24c1c232d685079f143c8ef90e127160f3a171c2e3009e2f2a201c42108ce15bc93887eb0fd2210440d84f509f6100c0ae92e10c5110d638b86590dd61bcc2ad417b8ea205ec21a4457893e1044b3681a8888b09548e643a18c4a052419742939eee07dc7e541c9804a03dc25e411587da13e402083e10a164c0c985875323be0454a58966f0dc62e9c5c48b9b172e14744e486eb08ce10ac57b411584420a4c1308677039104361d2804f003a010402c80af021a4e74083830503ad043605783a50082142c1f6930b23be0164222842b0cee043421d83590332065c2698115222e12da1acc01d13da0e8411091cd06b24df2222c0af074a00741f684f900824c2c285875307c2477c02c8433260e597c88b872b0b0659d431f85dd04c24dbc222820913da537c11081d6888b0fb47bb84451c4504361d284470086007420480410a160fb41f083cb086600e433b831902ba059422b810d024606644f6966f174e2e245cb851d2c75043605080f7004a0f9c3d387ad21921e54086805f0b02374222bc5e307da2de46cd8d8d0a1a11160278043003a006c2c484f90082142c1f093030bc6477c2c185e5080e4c2c07b8025015e0f7c13481f700be1e443c787a90fc611149b384470e56115c219803906320ba40b289ed0332048c1f380a11b22531c6cc4457888e007400d930b0a161d4c2f285dd080e477c2c48059085618fc044956f26de115c4e489ed0441115e0c8812307ce08240508da0888b0e9422285c1298e16ca107d30b02ae59bc1cd820f089e592c4fb4195ad4a02449c38194889f055c8ae834f0331110670b8e0508ca37aa20bcba7172e2e245cd80c316810fbe1688bca849b093400f831da21a004215ad4872c55093612688a121f200ec0408037056a17e420484d30876445c20b42b58076020487c824d114200dc15a910727fe1afc91f831d043a10cc30484d90bba1f2c285818d28222eac4e482091f950ad62ff860509ba17dc20441a1803a06845e5424d806e0932136c41d04d9093687c85fd081200ec301843327fe1afc1268ac5229613fc4d5424da20e01fc190853d21f217f42048603086210cc1d2803b0102133c303856127fe1afc91f831d043a1f2ca0b94bf0a1606343798bab260608247bb8d0d1e820ad413f8985131a40ec84a856f213101fe01d824d07fe0c7403f8f88863b00ec8ce91bd0a420fbc18e407f87fe43e401d808127fe441c91f821d19d211042278f8100fe143c2fc86050c062eac20488a121fa134ca08842b203e409428a857c80ff113c1ff910700764ffc91f8ce9043a27340408f650866063403f93030c820e244a782090cce09fc3828a55130a40721c4c3890ea5113e28583fe88830ffc220850b1f01110691f8f650caa184c1ff910700764ffc674821d139a43e42748f830e822eac4ee860303da) (ReplayFast.packedGroup 6 0xf4c96941838bb6111c21084051a0105360b683fd082608540528447009600646b58d61046205346a792132a1a202c40a8cc90fc61e8c4f5807b0c3234d40008cf50fbe502c1e98d66829b00b465683fd01d204cc8c48cc9026f47e498e81652c4902960b68447009603a400c8d171a3634742ed842103060ff412380e917ae00b464d8b53029a048cb5a8137014a00fc1a18f64829b012c0748d17093e00b464d80191a36105403982410299091e02580e91a2e127c21080191a36176c0168c9b082a01cc0a691890483344c28a921300ba202c68781cb8fe20f849e0418381d205340b68019260e20bc8ab416d809603a40c18bd716a659bc16992352616053468980191a36345c87094111a321afc3a98f7702da19643758d0f08ce0f4c5c08b02830708548708d011a1a00640c186610bae35920c1c04b0d7e4fe49858753282201f4223801903064c1c21981cb1abe354c6ae8415086a196c2308cc28397144c00c8d070dd60e1c59c8b030e2a5824279818712a9060e025930b0ea6504401c816d0396341a0b6c07d0096144c291851d03062d9c8f8845d08b611544158cc30802049420484d102d9072e375804b0d7e4fe4a08807d047a111c00c8241048e10bc14e8d5f1aa634bc20a87170cb60f4c0e58cc2853b1bac00c82a7053a12642b98d32854f13542b98d2c853b543445285430a8a50341d7803f1965091e375801908560e9457b8b0d048e119c6998d2d0a8a1c5c1cb8cea848f012c00c8d5f1aa6151438b839719e1090601c804b0d7e4fe49858753282201f411e91f122ae14c422e849715ee09045b38cc3105604944954241803213cc2338d3319763d4466a423d81d20064684823119f107ae1128563147d073634a956a839700fc215839908c20eb20d2cb1527ca2c4a0b8c65921e105be058831e81d3006410a81711a06069407494210a5619dc0b741a5842a062623886be81d3341410a8cfd260659846808467042a343428e80191a12341c32c86eb04f6342c33b80e882e308545a681a50312098404893b90cee012c33a838b02e218f20d2cb4f169a00b464c91890266015c65a4189805a32640c48ce7005600646848d0b082a085403296611a0d06266858d01003234242ed802d1932105403982150096341424f842128161afc6838cfd0746567205ec77f1469006600c821481031c14874407d805a3262026c1d102ea0a9a016c1cb221a07341fe807d042a43e40268241034a1c74b30803725521044112803b0102048c02594170312341ca3f8d01017a33d4671802d199102f605e85db0c8a17c4416966d19f9013688681cd07fa104401d82150102048c2f4807d1a3a176c0258d17093e013401b871d196e344c176835b089a343c93a8d18839b085403e81cd0cee33e20e6c2150076020421981cd030221320e6c07d19f106965de8f6480fb093410a8d0900fa4a74681807d048e3404b4e813d024600dca058d070bae32d467d84fd199d01f60d2807d048e339a0e5c24d1a110696134966880fb09340d2807c837b07d40fb8f428363128411e416f894a06f40e081b108da170c16f87508097142c347804b002205bc8bd804b02f248240bd416f80961884008406783d61752025c1cd053a012c126803724ee4b9c00a8053258e48ec285832d0e5659bcb2f804f0f6e514c0b7806711960d248b481cb0d9e1b4c9be41cd8a160f62033c29d2216062c0c692e7009e09340299277002a4b1c91d850b065a1edc02580370e564c2ca298083003a006c0b7966f039a4684392855f0c920c2ca7682bd00cd073632083f5075e07340e2830a865b4b8cadd431b85fe406c073429d8a160f3493b850b258e19a205cc3570171075622581d4849709940188966801b01dc209800d067506fe2098350834f0ccc0d396611eed069e0df81a706660a746b190e107da121c85a9157216642842ed824a837f0ccc14e8d632cce06fc850429da7ee0cca0dfc05321220ccc98e88431e4205740df89eb1d49092e4708333212241341ea80450746092ca0b803702ce3a94250802501ee27543d387ad0f121e5420f805f216a07dc87090ae8497104420990b3049a38720d3c07300ea3874a0b8f2082e30b64985867704c217942f181a682cf3c3c77a93bf1e410566203931d02ca006c0488121070255ba08dc00b02cd03a6581826121ea43ec14e40dd8e82144c201405d874610742024055a22e476a00cc0190a16341200cc019263a059400d809100ba046c090813f00a9017624381f309d200640b2967d23e24c7400a815900a21614249805d01d202441c4840709665a3c11a83b302e22d7c03180dd16d103a65b58b7516b22dc45b0864d0f8d01768f883fd02ca024498e8051003619f4074805d284a099a11ac40702ca02448f884310bee0e948fc860b054218220acc50f0bba439c329881d09660ecc304832d0a3e47e200cc4e90032119400c81f3090e056424983fd2312104c02e80e90866144c68082351ad234dc6b7927524e2111c3f2923d0f360d3467b4235893e1c6c49a80fb1026202c40788170fe21fd411a8cf51ace34d432b923c846b10843a084f508ce496469840e98c8619f411a8d511a9e24d428c8c2301d108d60f6864309d24c0c28a82351ad234dc2578d6e846b145438d89351026205c0748d1d1ace0e3caef40e98e82)))) (q (q (q (ReplayFast.packedGroup 6 0xbec0c58119121652348a783ae8177059409481970e6e0d3c05d413f8dd615bc0d24133810219fc35f40e3810219fc35f804b1f8a47c4040867f0072013412380e30266505c6f841339f8a505c0b28e271c46024412d83f281c7020401c91f100963f1412381490002038c33f804d02ca024412d8bfb00ae08bc1f990a9017e3ab2071c1490002008c040867f05b216148f880390c8603840268175185e411482b905305d24cfc98e8057073e3e2400d8015003a39f4094813f229a038c099842b069e23aa123c149000242ac6489059017e015c757424180a6576c1e442338e820f5423382332aa908ee6f484c30ade08ec6d6423d808a0de211dc4f915ae10ac589421584ea2b8a0b9c0c31bc90206b30808081c3013c0b9808c810309a40318165011a006c00a8433010203849f0873a81c302040b28091011a10cc00e801500360b64421858502ea012c3aa804d076650440908407096a15049b78215023247e409f818d0316038439586d3246e0c2c1418480842b05940468433010200540ba804b05b2210c2c283b3009a006c0488121096a4dbca08804f0292045c485839d229a00b49ce8bfb06de015c14189c9045d048609080b12add02060268165011a006c10a90f3086605d4025875508621024a1f84b5074a505c040811923f204fc0c68737005a2fec947926704ae1212040c04b02ca0234219804d00360854a1f94171086052421883cb081243cc289804305b21614b3e81750002045c485839d229a03cc040869f0d2e155402b88b7266600b4a208fc5023e08bc1128023047502060268165011a006c10a840902ea242ca1f808100ae00a434985688103012c0b2808d0866013400d8215287e10240ba890b073a45340798117282e12cc21883cb21e6144c0278043003a005416c88430b0a59f40a48001020e038c16a845328820204112802d1f8a047c011822f047716b411e823b208a543473e423d9d2604cc844423b883a531c2d384670fda56043cb859b00bd08be0258fc5029200041008217a14a3aa405f9052842b101c29b9435024105160a2896d00b6227a026c1650099083e2fe85ff0da901c62c5859f11b101360258175090e439433e8269011a006c00a8071009a04640908063096a12ac203968f031a08d41d992b3109600b45fd40718486023402781750cfa0b640388453225a0852038c67d048601c430685e102b101c633e8487011a0524121801b05b201c4107829e80e30d54038421582b24332107d333229905d612f8175012106be01181ae840359847d641cb8aca156410e41b988660a2414793a8832b0244141830a83070a7c0b6914906cd05b61008f7c82c711cc44440efa1f2511445083ed0856441432080ef02c622a413c889082c709fc13e8882829b05bc1b4413b8b5208bc6e14137909a004208fcdf11c4636c447a8e2881d35054304407d883a119c07b80450dd614741dd402b8a3a1bac3a0802a80c3119c4d9404991a2164c46a402d8ea60822015d18f02ae0e7450c4029829e0e7411d82bf2ad2047ca474019812a00060008029169e03a4002c1372c16059409d87672cdd0006002807d2312006468480e919f2012c6828005005201f411e80011a1a1984a4989d2800b00146814029800a340c65a807d047a012c0248d04800b001465a8001042a00ac025802926161d4c98380390a6254148ef965922ae47c403e823d169e343407e87c3041d00ae10a8001003200a48ef8531260e4c2c0a895050072085c39986930d9a110a014c0290056001410a9655196900ae015802d1a0e001465a804b1a0a01f420a8215047a00048e19657104e150c67e8ccf04d62fca016c0e91a3a359c32e80051992012c6b0802b00fa105410a823d0002470cb2b85431a6a17bc416882728d2338a015c5db1a1500a600c8d08800b018410a807d047a012c0748019005a00148f8814d02ba342403e8125005208f49e78799219200ac90c8cce829b4c1c29880912d4a0654b3e8bc502ae0bf2030c04b1a0a012c10a80192cb64c0c985875300fa47c40929659260e455c298823d000203a40168d0d1a0214741868255089e055c4018061122504a60b2853481a70fb401f83ac814b19744d94049aa1a3402015c4a3199d000602580e9003205b4052800100fa00ac1da83a300920e0c19782ef068e058c20a82310bb64fe4233845d062a2ea414b94850eae1a1cac1811a80f71614a7e805d80a2023a015c02b037201260009157260e00640b680e9105d00ae10a83e122ae0006016816d000232b40258ca708420ff424f80a5003232ac32585db0822085422380e9194614540248c9d00f6324c02e8c95027e00aa02ec04b005a329c28a849f003232ac20880750252130402e880b0396327a03dc02d194632b40258ca7003232ac0a689eb192a327c03a87d301a632ba000c16d07fa00048c4807b029b03a409b407b87fa462409180e90e3e00ae98e8165003601449e34001829a05b41fe8413042a0294223804b003200046af8d4d2426202c40a87e30f461864679940b087235949388d3280030294118814d0bb605b41fe841300e60854223800100f61e643cf90eb000a127ca03921309820cfca0f400580963412000c14d02da0ff42098073042a012c0748001000a00ac0148183198633c46a4813713d6502ca3f8d2f1aba) (ReplayFast.packedGroup 6 0xb6403a8c27185259848278499007a48dc3a99057073e1bac28e8741042a042498396992082597409681bf1cf104260a480010856091a03ac03d02920004a6387e50f7209a4007806301f2128c16d846707aa0114274930305b21d4c6469661246e161485c927d0ade2c04084842b15e61454278921900e9042603993070f8e42a430b84130a0d03e6014814900023c2c1588ef12cc20b64791804b26063c7401e81330eaa3ca42c28f2b04664e7a041c4e90a3a1d042339303175614c457c4075a1523ab42988151264101362509402807700a4159400f801e04cc01d800f005201d401b824d01f200f40a9816f1f0a1cdc026839f0212045c17d8273031605f40418432822f01341cf800f00ea054c9548037022e10cc0dc867f0c8214f41854117809a01d4007839f02a64aa401b9661221643e4320853d03020652084cf8517b604d40938f14809b00f4134806301f2045c03a804b049a00dc01d82d9029200041b88bb5009903e6007815500eb00ec6e1804b00e90276373859d2d6224ea03ac00f21ca14c40079661001e433c1e590e50a2619f408b82d9005205240008269013a01d40318e1b1bde2e8c6cf8e1310ba02fc02284a1007a48dc0ae8d8704da38a41cf84e12cba511c4be9608813b0a640074075822e0b642c28db70052052400080751c1a365c25182db1c2901d60a49303000201d41fc809d1c2e0b6c711409d9b7e0524000856f001e4c0c13490cf02e601d41fc83cb21ca144c33e802908ce217416d815d02be027404887a504be1f740b78a91021224940c5818d02322a9407c839282e701d41fc8029029200046cc82db1b4101d600790cf07964394289867d005205240008d8b008a01d42508dbf1b82005c13686170f8d045e6dd824d1f5e00ee00781490002012c09996610d7e00ec0db822f02e608bc0078149009604ccb3082d90d7e161401d803d0eaa06dc1348063040248dc1cf81170a6200a40008479035e36646f48e1b1c1a01d402284110fb506be117800f036e1bac11d8149009604ccb3082d90d7e161401d803d0eaa09a40318201246e0e7c08b8531005200040d78def1b3e384c130c0750f8908ee007803b026614120d7c00f036e08bc32c8149009604ccb3082d90d7e161401d803d0eaa09a40318201246e0e7c08b85310a2600042ed84210e82030c0d78de708221c5c3c08859190621a49f28866845f003c0db803b0266598435f804b005205240008e210882366a08bc6bf2606045c7108deb1c2e555470241178d7e000408b81739c0605cc7044117885e0f2c21986bf0bd20004375822f1bd2386c08b823b0ade07646d6876b09f22aca117d3030a3a091c3a08def08ce08f455180c101e61d7c2e793e5045d091eaca808500b6173c9f2857a836f003c01d813305b2598435f858500964c0c01e826900c6052400082011c5237c470e8e231c1648dc0ec856f08ce0bac1cf8747154a06dc1c9403b8bd2598435f803d04d2018c16c8037255205540a9803b221643e4320853d048e09841438283050a10cc0c5830b246e1a4c34f872b2bc9098601e826900c60b64048817f030205f40dc830b17f648da123c15302aa1cdc01b803d026609a4031804b05b205240008247011e0244027817f030205f40dc830b246e1a84395936b00ad091e1438285005908be466805b0af5080620b8ba283ff1a7434f86a1096e4dd20dbd5a1013904ce985826900c619d433b804b026610ca0d7c029029200046c88d9f03b2366a070c64501c10696572853b235104deb308e6c801f0f349548029056604dc1e6803b232e4e941ff83650292000488580370246082c208871d02820cac013800f048904de12683cc805347c40148165026d020e0468091002a0a1c04141758bb63f22099c2d90cee4ee413080912182160c35285e32865048685893f120910466233823d1186164c46041179c36130c70b40e3822e038c44785a111a1045e46b88910b22234a071c58b0b2e223205dc87110de11d443b40818a2a127c0d7404d97660ba46338c73017e30a2014c02904c205940484029809a052400080810c8600a40b2933b0402024412d80bb212e426481d85db01c30f5ca2840bb809a080499d804b029200047d580ab9f5e3e340618fb080af314c62b8c1d189e030c62d4029a3e2020433f817500961d5402682d901c604cc2c280570d261a74398804b17da0594048828b0dbe0a24350869f0d2619fc026851d141e10ac05581ff005215a42d18bf081574c7400a896a80af05d402b86a7015612ccac3405781c20b64040803902ea0ba402581332606038c8f8867f0eaa01340a480bb0a3a505c98e816500ae0e7c00d801501220a2414381170856048425a8119229a1cdc0d285c5075d069600089f7045e06dc0d283d50a5e2e12117c00109aa08bc45688b509e621e2117c0f700b65a7c74b41a591662b842418aca823305d4026804b0eaa020433f91f101c602ec0b2931d003614741cf8117024212d42158091050e005417d818b0232242ca46936f0759045e0b28129032e1cdc1a78a0e8177012c8f88fb5010205940488287263a006c1cf867f02660524000804b0aee038c8f881750eaa013405d842b024206940c8914d022e1cdc7c081b7153e285c1928a8c834b05d40b2931d0036020409084b508560244143801523e2)) (q (ReplayFast.packedGroup 6 0x18c0a49191247a3d5c2b29205047e014c15a84d101e1005e0158017009607f2026c0f70175005e02b802b040e00ac03e8245009a003c03a841500e6052400081df002d01f6426815d00ae0134251802b029200041038245245214740f2405790860574134802b00c60dc416993b900224c14029804d09d2003c03a841500ae019403e8089081207e41e489870042010420d884f0655022616c95d9048101f6a4383e3123a4e04b06840908d615d4aea406580a64f3489a840907924e041f1963080af00ac9dc8011048a0b64029948104d2018c1b8948700ea003c03b803f10a2040c06f815108ba216c8d2841b014643cc89a82570621013601482b3005700f4134806305b25984026965d00ae48dc07e82d3073e00ac0fd94e2805700a401e826900c6012c026805705b203f40b79237073e5984b2e802b02662eac032801b014e023c03e91c308c2032406388b706160dac1418289090101f688e95972a710196025802b05b200a41348063009a015c01e80fd2cfe05bc91b839f05a65984b2e803f02662eac03a800f00ee0524000861d00421cdc1de825713ee28b47c4831b01ce1abc14a829f019e02241d6842b032d015e0158133009600a40ff404d805604cc025802903fe013402b802b0266012c5d581892cc2003c03a841500e600a40a4800100fa176c0328fc501564efc09040ab829200040558029001e01dc31d8fc5208a03e473e40ab87be0f54829407d809a0624b30813302920004231807c80cb09a403182d9007a48dc169851303125984025800f082a0524000802300e600a42ed864700ca042c99f87171f02049c055940324420384250825b2ace3ada055c00f00ee00a40a481350001019632385db0a2606249819661001e105403b80730052052400087410106153c03287ef106a189c409880b002a45b495092b710ca150c8b140658052003c03b854f082a0524000802309aa40fc73986eb00ca2dec10a8f55202210ac22940838e8208cc1a0404d80560624b30804b00ea003c03b80290292000436c804d0105015e015804b03124c0cb308133007a09a403182d90292000405592370df60b9c39581071172015c62f40ab885e0f2c01581892cc204cc0258075001e01dc014814900020b4c16a839f00fa042436c804d809a02ac09f908501864222055c075009659840c4802b009a04cc0a48001207202ac81d413f893e176c007841500e6052400094072806202c41a9094809b003c20a80730052052400090371e0e422c02690828213176c21982d90b0a00f4025800f082a01dc0148149000204247e2810b0a461c5c093813f026b39d42a781b11dd9049e014814900023c6c2718e9e8217176c13480630096003c0a4800121363a5481e922101c22dec7b0825b2ace3e02084c42f07962eac981800f00e600a40a4800102160424aaa8121802e3c62084cbab207e4114375851d0e820422085cbab001e01dc03980290292000428a93bf0a9e03e473e8e770e821bac12340f9829200040078073277e00a40df844d264e03dc777862302cd01f601581892cc204cc0258075001e01dc014814900021f54041807d1de6410c82581bf1cf501f6007841500fa3f0c00780730052052400093bf002e3c5a041c1892cc204cc02581490002424c84780ab213100ae099802b1f6200ac2988133007a09a403182d9010605449908bf7246d020e01591570a624c1c0c49661026601d407c89fb010503e603a8133005603e424e915707965984025800f082a01cc0a4800100fa0f1c7e1407d829200040ba8fcf1f8601f472b40f9a60e190c8ab853103125984025800f082a0524000802300e610242ec8083021603e411c8121002e04ac2a38fc48243003c0148f251e5a17ec71c40f9801e01cc0148149000203e4772410b881217648ab93070c8614c40a48001001e008c014839d231e055ca88810727ea403c38a83a5289a3cfc8d191848107190c025800f0052414482c904b1cf61bac28e8125174a405c0ab844f125500ae03a85db260e190c0c48083021600ac7c6410b801e08e40a48001004600a47cc95151d7d00ae08580830a620624b30813300963e647c8802b1ef1042e04181892cc23e4a041d661026601d40858fad029200042ed9661001e10540398083078e0482041c1892cc200a409084a301063c9a090c04b1f7d042e014803d02de455c1e593070c8614c4025818926060b6409996610b0a003c03a841500e6052400093f1280607642b787e50fd612748ac878b081207343798121024e3f14375874b026a47ac2da8a971f02150c0f7810b02ae169209ac0291d8d049e23384eb15e504860a48001001e01cc20a940300523eac25180c31e1d04662158ae281f3005c7c0407580ea06241b2407580ea03e4025836281f304cc16c80f900ea052400082690096018c01e904918e642c491b83d52cc20e7c2c28119215a3f145d587eb0fd215bc32686eb0f16201c2d885b50a8607d47b184f926ce2acc599844700b61dac24d4119824242b207cc0750096423203acfaf00ea04cc1b2407581f2128c0078149000201d46438c8908324154b3083d5298e119c85b82d90fca1fa44068807007a48dc85d839f0a3a1c9c91480f301ee05740c88eab029e05447c28935214d01d603a8364822f0104196407589d203e400781490002) (ReplayFast.packedGroup 6 0x2f044e48fad13a231f45df82611849013e0018005269a443a026c0030096439c2ee843b09964d3430485f7000a17aa01ec2cd044252c2014c00326de094c1b584808047000c42a8f76802f000c3088a4d013a0d741044013941e004c3b787630efa2afa009c0130ed61ddc59e401395761d7455e400f882a08c4427815d233a0062004cf6b000700a400780170a36004c33e8065024a012c5d580030012008c7d98fab0e8224fcb30864d1f59008e00180170a363ec2004c003002e146c7d880090026005c8728181011a013c014804d0972012c867851b00ca02bc007807702b6027c0d2867d048651049d18003175600f413480631f1a2f947d98203273e3eb2004c00300963eaa001c0130052005c01e816f009a12e40078065024a02bc86783cb21ca144c33e81490002008c03b80f7089a000c0ad8181031a090c0469441008607bc02f81c90f220ab42964003809a01942268149000203dc009803d04d2018c25c800f005204940578017219e0f2c16c867d21ca008c03a83e70012000c3c9805f03de014c40a87a3233e089414f839f031e48dc395886e80a7005c00990cf07960134032844d0292000407b90e50a26000c3fa849b0096146c5d5800f082600a4092867d2426014c256400380ca052400080f7009a11340078029024a01d400182ad0026005c025841321ca144c3ce880f233e484c25682251f8a1c5438d948d1f0101d60268065089a052400080f70096005c009851b1756003c2098029024a433c1e590e50a2619f43d587a9101e201490984ad0936014e6378fc4809b005c00990e50a623ea403280810142004c00b90e5009a0e74014803d02de090c33e9441029201f416c90cf00ea014c10f82f906ce0604046804321f60c140f7804b0a362eac9818585001e04941e58001004603dc02f87910f1e1e543d487e3100e0f9c22388bd0b56021c7e2903d213e55f484d408780ca052400080f700ea01f400b8013219e0f2ca6384f3207e1c9c822408180523b12026c04b002e004c28d8bab005200f40b78075260601f416c85850292003c0328125015e19f403b800102b601347de809d069e43d492b90fb2d1e43cc1118f7d204203dc071404d80520194057800f00ee056c0298013002e00f40b7804b04d2018c09282d921ca05240008705244a38d49f2884b227e1cd42f583b30d26083c00a9237011a0e7c0c2804d02d9014e009801704d2018c03280af0cfa48f451a805327f501f6b30801280cb012c009966104d2018c03280750026005c33e9307007a0b64872851b0292161403e839f073a063c0c6818721ea087c91b808d0d26006c00a82c301a2022203ec26900c6019400b80130a362eac33e9307007a0b640a4807d043e1bec91b829f0d261a745fd82430c2901f6032807500260b6400b851b0b0a0524014803d02de19f416a807d266643ec17c808104860d9c1b48123029e1c5404380a31f8a3a8c73a8e9f2afa3a3a051c00f0826004c00b90e50a260524000849f098a202c3f18e4d298e3922043c0750026005c33e930721ca146c74a8e9d1ce63a6c74680dd1d2d02061348063002e021c2ef85e101023f440514081802600a400b803d02de19f49838065001e01dc0a4800102b638f449c80a704461c54b4b81831f02020473540878026005c33e930700521024b4280870146239c053c013002e19f49838029001e01dc49c815b007a05bc01685ec8147004c00b90e5007e035406b81812019021e0098017081219f486780a30bed01f616a826900c601d400b8013219e0b6428d85850cfa4c1c014935f00fa1024b4796850112021c051c3a521de3f42044c017002619f400780770052056c49c85ad1ca5021e00b80130cfa0a7c16c851b0b0a4c0c01e91c30c0e00b47e28089010e3f2a044c0170a363f3a043c017002619f47cc82911f6501f600980170cfa0a7c13480630bbe17842fe91a700ea005c0098029007a05bc33e930721ca146c007807702b624e403e925704463df47c08f89026e39a406e8e6e80fb004c00b867d053e17fc2fe803d04c600b475440758312004a032c017002609a4031867d21ca48f451a80bd0e0a4894029c013002e439433e80bd247a00a411f81cf02de0b642299237073a193c39540138096004a01dc75b0535004e00b8053002619ec01d826900c6102416c85ff039e51ec160923680a700ec00b80130cf6146c008826900c61564308805325da0b8436f83b9051a00b2029c5592bd64b741f484df189a0eca01dc017002619ec20395eb002e004c33d851b002207f4266802b81260792009c013002e146c0088075290e014c01d802b03fa09141348063001e00a41b8948100ae4c1442182d905a60e7c0b7806500fa0f244c38a5b2c624c4401084090d2e0e9c379820507fe0b24095808704e60bcc30284cd0506024c131825c810f133c0be88b880fb005c28d801104d2018c03a8371073e014ca40802902de0b4c42193050026521c01d802b048a003c0fc923508d61024102869907fe108c16486f30256088c0be93a306160a0c043401380ea521c00b851b002209a4031801280eb00ac0a0814907ea005c28d801122ea07a40fe80170a3609140a4800103ea01d40ed845f064d01d61958149048a000407b88f5040d015e9c0960d260a210c0fc81008057005c28d801104d2))) (q (q (ReplayFast.packedGroup 6 0x302a011c003004a10bc1f6942b00260a04370801d08660f840f6864307960004126802317fa301c6068fd300a50096001842f07da50ac00982810dc21b7c17282e10866007402080250d062f2c0218359015500960018f7700064d9c21783ed2856004c140801d08660f840f686430796000401281f7012a01b40298063174501b60368063a21a00dc39540538dc21b9404f856f137a26c44eb847b09da012c6274025885e0fb46428013803a10cc031942b085e0f2c1f683e1049a0094029802300260004027c0951b8d008e00181ed0c86000410e8f41009e028401180951c5237c408f809f0ade12444de40a1812a388a027c04b000600047a0821d03da190c98180a3014202540278e09014e3792050c0011e820254001821d000202846f48def0a3a1d040bb40a18dd6027c0508e1a81474c0c7d680951c4237ac1198e1680a7000c00e842f07c210cc01283ed285600047bb8013014640247d68fdd00964c0c1199000804b2eac0e0817a8027000c031842f07da007421983e103da00e49b381a112020104a15802500be10f402181bb0c0a0144009837b06b1010e0018052804b000c00e843300c6010c21783ed12020104a15826f03c2009480d8359261a02ae30280128147018c025800328560074219842f07da0f84044821d1eee17a40f68643079600045d593030146032c05b8ff1014f15bc3a089d68147000c0518fe11fb6147427240a380061bac04f900501431474062409f89ee4fc2044c0031eee000433281f5037a3d3c0258bab260608cc5f54087935e273c27689ba81031edc0bc93f880e301c4445407d891211f44d2407182c6221a032c1130299018e001801d085e0fb4341843280bf000c0eb937d0339014e4cc91cd1795010e00182e2804b000c0f08bcb003b000ca158001009600742168025085e4c2c21991df0a2e1d4c01c8043043a43ec5e882812212406c110804126ce232c17f8165033203ac415816f00be187488b91db081218b4047930d151e004c0298f7680bf000c17f837504aa004c18d8f888087000c00e84330072145c012804300824d9c02f966f00c646ac1c88255088a0aec17b9253263a54040cc850d02b5017e001804326ce111c00e842d085e0f2c35f804b2856000417382d500be02547bb8bfd180e300c602804507861f7a031c0430082007421684f926ce10cc01c85172616012cb3782b70736075c9be812929f6067c046808f02de05f4286862d06d618c42f5405f803a10cc01c966f085e0094a1581151721010e001801d0a2e009451f80030096007421686bf26064c2c3a98517004a50ac000805f2cba44f41a790f527ca065c0b2816f04a6039c50083690086025496d405f800650ac025801d085a009435f9303086600e498587530a2e000402f806300e201941298a3080e3000c7bb8fc500e202542d7406580064c2c3a985170dd6019402d8f4117d63f7460384672cde22fc060807586022a8a032c8c70afa27144b083750eca0192031c0030002018c23d80710a3a1d8c5f589b880e3000c7bb8f41012a01c44d74063800600040318f771e8202544e580718cbe389a031c00323be000428e8ee117d659bc4b489e105a609643b586f51321017e001942b0096007421680250d7e4c0c28b80011f5a02d4027802300c626d402f89c080c7000c98587530a2e10b4031857d138a25843b2825900cb0d7c4c440638d7e4c0c985875300be1d8c4dc405f80064c2c3a984ed04a625b2027c0031c0602547f8404980061ac46f540438006074c51f88991102225c44f84ed17d500f61c5838901210096001910b0246228422390fd003a10cc2e6862b07960934216804b2856000491d813d221a5ae401b81dd297e262c8ed8409063218b40bf808f0026010c7e28f89052639640128fb301ee072402f82ad0f2229743d4851527da3c6200ec003009650ac000801d049a43f44b188a1221643848ef842b09b248ec09e96b9031a00dc985818b09f2077401e87530412160c7e2804f0092396407b8fb2809f085c7d6404d817e400200ec003009e00fc1d7842b0d8e00748e180cf08c2216c025814f031a4c2c0e887532cba013445b82550901013e001801d009650ac000818d261606048708753011a00541d783b308565044026897104123ddc0278053804602540868d88809f000c0008253147e08747a080d904fe2572024c04911ae236c2c688d2809301c4024401d8096007421583af0756005401f808f0c5a10242659117263a476a00ec003009650ac000801d26ce0eac9c891c307660fb400a821d0a62000c9458753011a4c0c98e8187030a05bc01e96750bba094c51f86af0db224e418885bf06cd00f62f191a880531a942f29674803b012c00e869d0d521a942f2850d0812445c292870b007e290436389eb0b0500760018029009a25c4025942b0a6210c498590e123be4e2cb2f872b074e50443a9967502b2013c01e8003261605bc8ef966f05a6007412a82b70dea0daa00ec00305a605bc0ea801d011a061c016836d1eee18ec7c4813b06360392027c003000208741298a3f009e1abc0a2863a809f03cc0c785f505e900a6001804d009650ac42d803f08b211841d786c70de64c2c1f091df0ea6013c25b816f081217642f1858300a6100415582a505520344066818f0051014e00180010502) (ReplayFast.packedGroup 6 0x12c2a18e071bda3864a6387eb0f1601bc713403980060004191856529723752004c00307da4fdc0008005001200e47d681f71b9900e6001801327ee0fb4000800500120c8c2b381ef0bd2012c879803d005a011401c8531085622dc104818f084d00e600193f7000200141f68009005a004c87983e1009217a40259303074a0f2c21988b90dde00e4341804303ee09e45cd8e172cde119c28e80748087000c6e98dd10dd6147411e402d80063ddc0fb8e228013000c2f4804b07c24c0c00983a507da4fdc0008005008601340f0821d04de459488480090442159c45c82ff0a6210ac45b802d1eee3f146f882770b310136001804300960f849818013074a0fb49fb8001000a005421590f3007a01347bb8fc51be2388c23380a4809b011400e86c90849011600186610cb2374a021d3f7000200146dd4027a5ee4fc200ec9a9136611dc23a889111c6276200ac8c70d86238c038807d002a269a002c0950009002600181e1220a172c8848310800b000c004800521c21afc319800300963ddc00e851d1edd007600190e10d7e3d9c00190e10d7e004c8ef90ff00964c0c01e90f30ca63ddc00e8027085e0e9437780430dd608f47b74043800622e40258bd7180e4004b3784670602030417840278006012c7b880030dd619640c986b31591007600181c300962f5c8018fdf18163024803851d298e119c20e80452cde1bac3f48b0915ee0eec1758afd100e1d0c39f853101ea15b42b88373059611247fe40058012000c009804b000a007401183ed0ab210c48ab90031eee16e47fe960d093e0b6c7ef40238006012c35f930300f6007402c801321e63ddc01190011fb6400c2bb86eb0c9a55f42b28089013d008e001804b007a3ddc3a0851d00463f741ef86eb2d32046404240238006147416d955504f6127c2988ffa803b000c02580590026402c8028565039615640f98f4f20123f8498190f307523dda002c00300962f5c0098543000a3034802801d07da502c217843122ae3d3c7bb85130c863ffc11b80fb0e2e05a44e98f651cce04b406985571db50076001804b000a40142f4801320121afc7f0930308ce43cc7bb868302e1001600185e9000a00743419306803b012c00286bf082a01cc0098543000617a47bb8683007a007495b882d0fc6044432380ed298900760018ffb1fb2030c7fc4005800617a402580130a860fb4a05855d085e10c48ab8f77007a144c2dc88b72c1a4c0c0028fd904663fe2002c003082a012c0398717256e20b441990eb2d22006c6028f4b1daa08dc00281691cc1006e38b94c50e8221a2004c0950011005623b89ac8027004c1f683ab0d8e0054047801d0036000c94591c500ce2f2a00dc00307de25ca009c00300260074a1586bf00f6008c020908126ce10ac013804313922f44137828103c2406c11082ff003601340258531222e3ddc016936f244a09249868bca809b000c00d942b0026008c840842b004e007435f807b00824d9c02189c903c2442411082ff04de216c0258f77005a1c149b791372449006e025801a808744f437c805e80370134013802326ce004c840842b2856010400e86bf00f614c402184f9139207840018bd1050209bc80d91091756000407f8bcb0122006c986816503024d1c02a8409035617fc104804e809b012c01193670026442c26c824d003a0132013c023003a4d9c009804b004e093488584d9009b00dca0b81ab00aa1022013c04b004e3eb40119081003a1afc00983cb2856000429880951bd638847078e231c2e011420e849f0e8209c2021c003030e0dec04696a506b1009e00180430006301c35f8fdd1f5a008c9b3844721020f2c00985132856000423394c704261f943f480f7101a201c731849510b600dc00281431ba601a476b402380060144011942b043a007435f807b0026009c4e48641227a504487a86f327ca0ecc34a8015011a023c98e818127be48ac1278316804f000c02884310796008c35f8013004e401c0128003003a40242ed942b00023f740228fad1ba60134039841510b63fec02585072001009e001942b00023cec0138c0717ae144c1268dd3009a216c8e1845908c23fec223926d24de08942048ad1046a3b5a026c0031fba3eb40008e630a62012c0268ffa80a3000c011942b043a007435f807b00260004321842b075e0eac00a808d0a023ddca0885030b4640247d68fdd0106010e02590008047000ca15821d003a1afc03d80130046010c21583ab2822168a021c003004650ac0008f41043a007435f807b1392010c945808f04ce0b4437d40438006007435f807b1392005402883b32c3e12ec167826712dd008e001942b00023d0410e8023003a1afc8288013285600040258bab208e414c3a0865513ba025421590fd1bd5008ea158001003a008c0128095007f388432a8e22804b000c126923a8047000c009942b000208747a08fad07aa008c21586bf012a0094450910b010226cc233801d009606345d58fc50c82253a012cfad00964c0c0308e16804743f41d78015007e02540468d83030a4ed2009c003003a50ac000842f08660f2c1f683e10c8607b400986e50dbe0a04012802300863d040298fad118e02540318b9a80a71b84372809500da014c5e98c890a8a012c0438c7680db1b7c3728c1d00da231a021c00317fa301c6068bc32442)) (q (ReplayFast.packedGroup 6 0xee5378a6715022a0c02a818f091600ea037c039021e3cec02ed1d90dd6298455a405594ce53045424051849a000c36f90f3009f0064304803f009e4d9a001c019000657ac2ac86df0ba200fca329222805710cc015404f81064b72026c07d02350066026804f049a012c02c80930031013e219804d809a4c1c01bc037049a028a026d307009a1c8c26690e700961d3c26d84d70e52018412683ff00a248f41648023009e4facb53800300720cc2027c01507fe0e3c0528a0b13ca23e4502861b026201ba026c04b260e1ca430f84cd21ce136c26b8061002a0ffc1c7923d0592013400185592b620c3caa390df10da0b4c175807100de11bc02a404d849a48f404390e70072013401a807b00820ecc3a08607148d013601c93e5010e00540048f41009e253c4ec88f10542061c21f811d0109000e001939900960934001804d00fa0f1419a809301b615641d584d7007d01362ac8035075d000e00180050096026412680150ab20f8c12285d303de0254036833508be06ca001c005009a007c02e83bf0005017600f88bb00ba161a052c3ff002a0e3c1fb804b028e0cd202cc0a30029013637186ad0bbe013400a824d00b2028e1e280a1812a046a02cc5df25fa16ec37186ab0d5a18249de804d049a005404c8059012a0cd202cc24d0126135c9b3802280ab00543a0865515e224fc46f8b2b160e1aec0598436809b0134204402f805e465a019c03300b100960128005063a012c88680a1000a5ae4a0b969d07fe0774029801500c2252c31a853316360794018838f25c62abc02a817f06310286002836480b3028c05080a48093482c0028048801301640044001a65a0002035c06b00010296b4d80008147041400040a1841a000204fc219000102661f88000812f0f940004035806a0002017c02f000100ce0198000808f011c000409189d2026201dc7150075002e0058116811301842144087844e0052003c0070029021603084508107527cad4407d812a0052035c04700d5014e029801480f7012c1d0407980c20f0203ac06106c101ce030832a80e30184194406f80c20c9a036c061062501a6030830880cf01841ed406580c20c1a00ac0050029013620386790a9603a421940438c86010c1c68643009a00f2031c031129600e451740618ce2017e0058001012a005202dc01f0091009e0258019804e0cd400580188007000c1e8405380060d1a028c00302c1013e001824a809b000c16e4049800602e2022c0030295010e00183948083000c04b403f8006293201ec0030ee500e60018264806f000c7bb4031800600c2016c0030d09009e00182d68047000c127401d8006096200dc00304a5005600182108027000c10d400980060872002c0050012502c01240098006001487c910d2d7200dc885824d00964fdc00080130d7e44149818009074a006c00e80150856062c0c68641007a1cdc4c2820901de3ddc7e280f704fe166473e401d8006007400d86bf000a442c09190f9044a4434a0b96b9006e012c9fb80010026150c0118f651eda000c208871d004e06c47308e5b298e14542f9402780063b3476a80bf1c55008e00d86bf000a443401b804b27ee00040fb8f931ca63edc05f8fbe803b000c00d801300120e9402586bf26064fdc00290f9220a443401b824d0002007400a802303ee428c856904f017e3a9a011c0031ffa400c7ef80bf1cc90076001801b002600241d28005221a5ae401b910b049a012c9fb80010856062c0c68641007a1cdc104807901dd006e0018fad0012012c35f930300264fdc00290f9220a442c0918225221a505cb5c824d0002150c320803d0e6e006c21986430d064c2c88d8023003a07dc1498fef1fe2274c7fa40238cc60d1484b401d936e270c4c189e3108a13b41bb401b80061cdc215818d0412425c7bb865d0cc607dc4ed4009800600148869417006e442c126804b085e10c4a22818100aa0c643414005a7ee00040028dbb0006012c004842f007a006c9ac90e10026477c981930b003a10c42e2851322ae4fdc000800508f2009c0118049064600b402083ad088e016c02182130b01009e001821d038e441488482210ace183c17f88b7027601940f5914d012202c49ee40238096267c4d1899708ea120c4ca888506fe06144d089470eb213cc7e2401b800600740258009007a004c21885c522ae4fdc00080050d06502c2ae85c90b7222dcb069303004600e4013801b1bd900e60018643007200fc0f88dd11eee020c6eb403f9b5e36b41198db08073000c8d98dc88037009c6f78de91bce37c420887170352217c00d402787aa267c4d189a1132e1d6423381a68047000c6f28e031c0e37346d58e0b1c1238040f8874110c2115a00ec0030096002401e80130862171432193f7000200142a185e90aca072c2ac81f30a22180401c9303003a3eb46f28a2b1c1100760008479133e268c4d089970eb2120c08f40098006012c9fb8001000a004c1f68009003a37346ea80230aa20f3c873401d8006004c9fb8001000a0fb4004803900960f8498183a5004e387c7d681cb0ac20074329803e804f000c00993f7000200141f680090072012c1f09303074a0f2c2a1804503961584329804d0cce00746f280271c11007600a842b003901367058df11f8a08b4714404580264fdc000800507da002401c83e10796) (q (ReplayFast.packedGroup 5 0x6c0b280350066461c0019236800f14cc000d10d000a000400a80950799000601a8007000a00c4000400381361034032800f081d0006000809700120ecc040845b08aa012c0038003000a010c03d8061008e461c017803d0e8a002c8f8808d011e0e240ae816b005202b40f380210c7214fc2ec84010112026c20681a3081e049420a83a3083a1fda005c07b0096011c12280410122002c28193e30115002e3a09699160e119c0da40098002025c0258007000600140218061074a002c88e858f08d2004c01680450e8a0022009c003000e163c02391df23e2023429c816b015a0082004c07b00960914020874f0e822ce4583847515e10006025800700060014021802f075a0ebc02b806b0002510c2e581e30026005c0248008802f071400d4009942628940048a42802700140184007808e461c017804b0006001400a809900c201ec1d683af281201ac00084550a9a16f42e482c70db65834009840d025e09141be83eb0a1a08a42338007002d004e04c960d28120054002802f002608c4115813880270014025805308aa1b6c04c940900f600bc0018012802f000c025803d00f601043a082450a3a00bc57a8a25160e062c26b818f003a0e141b540138036081c8ee8244801328f423f83b70359000e001824d00fa0022001c005002600c40014013806a156404c83ae801300141e64003800a000c190807f079a00540508013000600241cd801f009653040ab872f0df6027400b8a612aa2509c25484a70c1204942b085510111005e00f804b0012530400181570e5e004c1cd86fb013a115422d801727a20d4ca42812500e5005e2f085df011247c40924013800600241cd801f00965304190807f0e5e31b400c83cd009a156422a845b2bd625cc30885e10bbe005c1a98089290a0492004c003064201fc02c80090032004c001872f0412115422d95eb0dbe25cc166926e8033000c0ab872f2aa257aa004c0130006055c39780092aa21824879820903c9004e025801f17550026001832100fe1cbca08820900b1000e0028003049a009a001c00507fe0184126802b09d2006400180db007e499c2ac85610aa2002412880a900f23cec09882af04ba43cc47f84d900710026030824d0032000c06d803f0aa215842ac926707fe007c01584e900260024879859500721a8c1a5400981b6093400c803f0ab2004c0048047006a461c1d692dd00461832009c2d505ca004c5534003849a000c01b82c1009d00de015805100c2093400183ff003e13a400c8565074a15842a89267007200dc12286e304a20ec4abe81a28073007c00a8245006e00e41c7806f00760abc033805d00f1) (ReplayFast.packedGroup 3 0x1402580010546000c00a80950011000e001800d00160114023808d02ba01ec0b28073000e0022005c05f00150036000820a801300241e6400b8002000c025811b066e0b1403483c51f8a02fc181819a800f0004003801f001a543442783dc800f01dc02d4003800a0004151800100060054012800f0672102c19d833d0462012c0058007006a0ae4031966f0132027c035400b8002003c012800a801f003c03a802507d6012c1b180492a1a0912007c025001e017c036400f8e2e009402480270a32127c5c983cc801701f419e400380120f3403e80030013093401240038002011c00a807b0022007c8ef930b011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31773 : (runProg 6 (evenMask 217) (s31773,get4 s31773 0) p31773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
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
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h71 h80 h85 h98 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31773 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,Z7678,(R u1 Z3 1)⟩,⟨Z1021,Z5454,Z1021,Z1021⟩,⟨(R u37 Z1881 37),Z6464,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2790,(R Z7016 u108 108),Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4937,(R Z7816 u128 128),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1223,Z5647,Z1223,Z1223⟩,⟨Z2232,Z6696,Z2232,Z2232⟩,⟨(R Z2906 u128 128),Z7266,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u80 Z602 80),Z5115,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1426 91),Z5831,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,(R (R (R Z6811 u21 21) u85 85) u108 108),Z2415,Z2415⟩,⟨(R u121 Z3132 121),Z7375,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z807 80),Z5359,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1590 91),Z6054,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,Z6912,Z2642,Z2642⟩,⟨Z3285,(R (R Z7583 u21 21) u85 85),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3758,Z7719,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1040,Z5478,Z1040,Z1040⟩,⟨(R u37 Z1972 37),Z6582,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2827,Z7032,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z411 1),Z4980,(R Z7836 u128 128),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5718,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),Z6723,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2937 121),Z7284,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z670 u69 69),Z5161,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1500,Z5851,Z1500,Z1500⟩,⟨Z2446,(R Z6832 u108 108),Z2446,Z2446⟩,⟨Z3181,(R Z7391 u128 128),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z872 65),Z5380,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1654 u128 128),Z6094,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2660,(R Z6931 u128 128),Z2660,Z2660⟩,⟨Z3378,(R (R Z7608 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3824,Z7784,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1135,Z5502,Z1135,Z1135⟩,⟨(R u121 Z2106 121),Z6618,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2858 u103 103),Z7209,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z485,Z5031,Z485,Z485⟩,⟨Z1354,Z5757,Z1354,Z1354⟩,⟨Z2351,Z6758,Z2351,Z2351⟩,⟨(R u121 Z2973 121),(R (R Z7324 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z701 80),Z5190,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1516,Z5956,Z1516,Z1516⟩,⟨(R Z2537 u97 97),Z6860,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3219,Z7501,Z3219,Z3219⟩⟩,⟨⟨Z920,Z5400,Z920,Z920⟩,⟨Z1800,(R (R Z6350 u21 21) u85 85),Z1800,Z1800⟩,⟨Z2679,(R (R Z6967 u21 21) u85 85),Z2679,Z2679⟩,⟨Z3449,(R (R Z7624 u21 21) u85 85),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z175,Z4309,(R Z7800 u108 108),Z175⟩,⟨(R u71 Z1184 71),Z5596,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u98 Z2163 98),Z6658,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2874,Z7233,Z2874,Z2874⟩⟩,⟨⟨(R u27 Z522 27),Z5054,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),Z5786,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2377 u102 102),Z6776,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7347,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z747 u16 16),Z5320,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1542,(R Z6004 u108 108),Z1542,Z1542⟩,⟨(R u98 Z2584 98),Z6876,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3269,Z7552,Z3269,Z3269⟩⟩,⟨⟨(R u91 Z970 91),Z5416,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1845 98),(R (R Z6420 u21 21) u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u101 Z2734 101),Z6990,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3620,Z7658,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,Z7683,(R u1 Z9 1)⟩,⟨Z1027,Z5462,Z1027,Z1027⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6481,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R Z2800 u102 102),(R Z7020 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u71 Z343 71),Z4944,(R (R Z7822 u108 108) u128 128),(R u71 Z343 71)⟩,⟨Z1234,Z5659,Z1234,Z1234⟩,⟨Z2236,Z6704,Z2236,Z2236⟩,⟨(R Z2910 u128 128),Z7270,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z621,Z5125,Z621,Z621⟩,⟨(R u91 Z1430 91),Z5836,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u103 103),(R (R Z6815 u21 21) u85 85),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3142 121),(R Z7379 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z815 80),Z5366,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1597 91),Z6068,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R Z6916 u128 128),Z2647,Z2647⟩,⟨Z3321,(R (R (R Z7587 u21 21) u85 85) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R Z7769 u108 108),(R u1 Z40 1)⟩,⟨Z1107,Z5487,Z1107,Z1107⟩,⟨Z2032,Z6592,Z2032,Z2032⟩,⟨Z2832,(R Z7036 u128 128),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z443 65),Z5008,(R Z7841 u128 128),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5729,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),Z6727,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2941 121),(R Z7289 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z678,Z5174,Z678,Z678⟩,⟨Z1504,Z5857,Z1504,Z1504⟩,⟨(R Z2460 u16 16),Z6848,(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3201,Z7395,Z3201,Z3201⟩⟩,⟨⟨Z887,Z5386,Z887,Z887⟩,⟨(R u98 Z1754 98),(R (R Z6182 u21 21) u85 85),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2664,Z6951,Z2664,Z2664⟩,⟨Z3413,(R (R (R Z7612 u21 21) u85 85) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,Z7788,(R u65 Z116 65)⟩,⟨Z1139,Z5506,Z1139,Z1139⟩,⟨Z2118,(R Z6626 u128 128),Z2118,Z2118⟩,⟨Z2862,(R (R Z7218 u21 21) u85 85),Z2862,Z2862⟩⟩,⟨⟨Z495,Z5038,Z495,Z495⟩,⟨Z1358,Z5765,Z1358,Z1358⟩,⟨Z2355,Z6762,Z2355,Z2355⟩,⟨(R u121 Z2977 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z706,Z5214,Z706,Z706⟩,⟨Z1520,Z5974,Z1520,Z1520⟩,⟨(R Z2567 u34 34),(R Z6864 u108 108),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3234,Z7506,Z3234,Z3234⟩⟩,⟨⟨Z925,Z5404,Z925,Z925⟩,⟨(R (R Z1817 u97 97) u103 103),Z6370,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2686,Z6973,Z2686,Z2686⟩,⟨Z3491,(R (R Z7628 u21 21) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4731,Z7804,(R Z189 u72 72)⟩,⟨Z1201,Z5606,Z1201,Z1201⟩,⟨(R Z2217 u108 108),Z6666,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2878,Z7239,Z2878,Z2878⟩⟩,⟨⟨(R u91 Z548 91),Z5073,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),Z5793,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z6795,Z2382,Z2382⟩,⟨Z3066,(R Z7363 u108 108),Z3066,Z3066⟩⟩,⟨⟨(R u80 Z754 80),Z5324,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1548,Z6014,Z1548,Z1548⟩,⟨Z2589,(R Z6880 u128 128),Z2589,Z2589⟩,⟨Z3273,(R (R Z7570 u21 21) u85 85),Z3273,Z3273⟩⟩,⟨⟨(R u91 Z979 91),Z5431,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1851,(R (R Z6428 u21 21) u85 85),Z1851,Z1851⟩,⟨Z2753,Z7004,Z2753,Z2753⟩,⟨Z3647,Z7663,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3746,Z7699,(R u1 Z16 1)⟩,⟨Z1031,Z5468,Z1031,Z1031⟩,⟨(R u37 Z1913 37),Z6500,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2805 u102 102),Z7024,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4948,(R (R Z7826 u108 108) u128 128),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1242,Z5682,Z1242,Z1242⟩,⟨Z2242,(R Z6712 u128 128),Z2242,Z2242⟩,⟨(R u57 Z2929 57),(R Z7276 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z645,Z5139,Z645,Z645⟩,⟨Z1476,Z5843,Z1476,Z1476⟩,⟨(R Z2434 u103 103),Z6821,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3150 121),Z7383,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5370,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R Z1629 u16 16),(R Z6076 u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2651,Z6923,Z2651,Z2651⟩,⟨Z3352,(R (R Z7600 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,Z7773,(R u65 Z63 65)⟩,⟨Z1111,Z5491,Z1111,Z1111⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z6602 u108 108),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2841,Z7180,Z2841,Z2841⟩⟩,⟨⟨Z471,Z5018,Z7846,Z471⟩,⟨Z1329,Z5737,Z1329,Z1329⟩,⟨(R u101 Z2317 101),Z6748,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2945 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z688,Z5178,Z688,Z688⟩,⟨Z1508,Z5866,Z1508,Z1508⟩,⟨(R u80 Z2476 80),Z6852,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3205 u128 128),(R (R Z7490 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z906,Z5392,Z906,Z906⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6204,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2668,(R Z6958 u128 128),Z2668,Z2668⟩,⟨Z3420,(R (R (R Z7616 u21 21) u85 85) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z7792,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1143 u85 85),Z5538,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2140,(R Z6638 u108 108),Z2140,Z2140⟩,⟨Z2866,(R (R Z7222 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z506,Z5042,Z506,Z506⟩,⟨(R u91 Z1380 91),Z5774,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2361,Z6767,Z2361,Z2361⟩,⟨(R u121 Z2981 121),(R Z7336 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z710 80),Z5273,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1527,Z5982,Z1527,Z1527⟩,⟨(R u98 Z2573 98),(R (R Z6868 u108 108) u128 128),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨(R Z3259 u128 128),Z7519,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z930,Z5408,Z930,Z930⟩,⟨Z1825,Z6394,Z1825,Z1825⟩,⟨Z2693,Z6977,Z2693,Z2693⟩,⟨Z3568,Z7637,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4913,Z7808,(R Z193 u72 72)⟩,⟨(R u8 Z1209 8),Z5625,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2222,Z6678,Z2222,Z2222⟩,⟨Z2889,Z7257,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z558 91),Z5084,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),Z5813,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,Z6801,Z2392,Z2392⟩,⟨Z3076,Z7367,Z3076,Z3076⟩⟩,⟨⟨(R u80 Z760 80),Z5334,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1554 27),Z6024,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2604,Z6901,Z2604,Z2604⟩,⟨Z3277,(R (R Z7574 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z1001,Z5439,Z1001,Z1001⟩,⟨(R u98 Z1860 98),(R (R Z6436 u21 21) u85 85),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2777,(R Z7008 u128 128),Z2777,Z2777⟩,⟨Z3663,(R Z7668 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R Z7704 u128 128),(R u65 Z22 65)⟩,⟨Z1035,Z5472,Z1035,Z1035⟩,⟨(R u37 Z1960 37),Z6572,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2811,Z7028,Z2811,Z2811⟩⟩,⟨⟨(R u8 Z369 8),Z4959,(R (R Z7832 u108 108) u128 128),(R u8 Z369 8)⟩,⟨(R Z1250 u72 72),Z5703,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2248,(R (R Z6718 u21 21) u85 85),Z2248,Z2248⟩,⟨(R u121 Z2933 121),Z7280,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z665 u69 69),Z5152,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1495 u85 85),Z5847,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2438,Z6825,Z2438,Z2438⟩,⟨Z3173,(R Z7387 u128 128),Z3173,Z3173⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5376,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1643,Z6086,Z1643,Z1643⟩,⟨Z2655,Z6927,Z2655,Z2655⟩,⟨Z3372,(R (R (R Z7604 u21 21) u85 85) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R Z7778 u108 108),(R u65 Z67 65)⟩,⟨Z1115,Z5497,Z1115,Z1115⟩,⟨(R u121 Z2093 121),Z6610,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2853 u103 103),Z7186,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z480,Z5022,(R Z7850 u128 128),Z480⟩,⟨Z1345,Z5749,Z1345,Z1345⟩,⟨Z2329,Z6753,Z2329,Z2329⟩,⟨(R u57 Z2953 57),Z7318,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z695 u16 16),Z5184,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1512,Z5870,Z1512,Z1512⟩,⟨(R u121 Z2523 121),(R Z6856 u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3209,(R (R Z7495 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨Z913,Z5396,Z913,Z913⟩,⟨Z1786,Z6262,Z1786,Z1786⟩,⟨Z2674,(R (R Z6963 u21 21) u85 85),Z2674,Z2674⟩,⟨Z3443,(R (R Z7620 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3888,(R Z7796 u128 128),Z141⟩,⟨Z1147,Z5576,Z1147,Z1147⟩,⟨(R u98 Z2152 98),(R Z6646 u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2870,(R (R (R Z7226 u21 21) u85 85) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z510,Z5048,Z510,Z510⟩,⟨(R u91 Z1384 91),Z5782,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,(R Z6772 u108 108),Z2368,Z2368⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7340,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z716,Z5309,Z716,Z716⟩,⟨Z1537,Z5996,Z1537,Z1537⟩,⟨(R u98 Z2579 98),Z6872,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3265,(R Z7539 u108 108),Z3265,Z3265⟩⟩,⟨⟨Z934,Z5412,Z934,Z934⟩,⟨Z1835,(R (R Z6406 u21 21) u85 85),Z1835,Z1835⟩,⟨Z2700,Z6983,Z2700,Z2700⟩,⟨Z3603,Z7654,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4927,Z7812,(R u8 Z261 8)⟩,⟨(R u8 Z1218 8),Z5635,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2228,(R Z6688 u128 128),Z2228,Z2228⟩,⟨Z2897,Z7262,Z2897,Z2897⟩⟩,⟨⟨Z585,Z5091,Z585,Z585⟩,⟨(R u91 Z1422 91),Z5822,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R (R Z6806 u21 21) u85 85),Z2406,Z2406⟩,⟨(R Z3102 u108 108),Z7371,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u71 Z768 71),Z5345,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1580 91),Z6040,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,Z6908,Z2630,Z2630⟩,⟨Z3281,(R (R Z7579 u21 21) u85 85),Z3281,Z3281⟩⟩,⟨⟨Z1011,Z5443,Z1011,Z1011⟩,⟨(R u37 Z1875 37),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2783,Z7012,Z2783,Z2783⟩,⟨Z3689,Z7673,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7679,(R u1 Z5 1)⟩,⟨Z1022,Z5457,Z1022,Z1022⟩,⟨(R u37 Z1885 37),(R Z6468 u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2792,(R Z7017 u108 108),Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4941,(R Z7818 u108 108),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1228,Z5648,Z1228,Z1228⟩,⟨Z2233,(R Z6698 u128 128),Z2233,Z2233⟩,⟨(R Z2907 u128 128),Z7267,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u80 Z603 80),Z5116,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1427 91),Z5832,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R (R Z6812 u21 21) u85 85),Z2418,Z2418⟩,⟨(R u121 Z3136 121),(R Z7376 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z809 80),Z5361,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1591 91),Z6056,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,Z6913,Z2644,Z2644⟩,⟨Z3288,(R (R Z7584 u21 21) u85 85),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7720,(R u1 Z36 1)⟩,⟨Z1041,Z5481,Z1041,Z1041⟩,⟨Z2011,Z6586,Z2011,Z2011⟩,⟨Z2829,(R Z7033 u128 128),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z434 65),Z4984,Z7837,(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5725,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6724 u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2938 121),Z7285,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,Z5165,Z671,Z671⟩,⟨Z1501,Z5852,Z1501,Z1501⟩,⟨Z2447,Z6833,Z2447,Z2447⟩,⟨Z3192,Z7392,Z3192,Z3192⟩⟩,⟨⟨(R Z878 u85 85),Z5381,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6096,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2661,(R (R Z6946 u21 21) u85 85),Z2661,Z2661⟩,⟨Z3380,(R (R Z7609 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7785,Z88⟩,⟨Z1136,Z5503,Z1136,Z1136⟩,⟨(R u121 Z2109 121),Z6620,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2859,Z7213,Z2859,Z2859⟩⟩,⟨⟨Z488,Z5032,Z488,Z488⟩,⟨Z1355,Z5761,Z1355,Z1355⟩,⟨Z2352,Z6759,Z2352,Z2352⟩,⟨(R u121 Z2974 121),(R (R (R Z7325 u21 21) u85 85) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z702,Z5191,Z702,Z702⟩,⟨Z1517,Z5962,Z1517,Z1517⟩,⟨Z2541,Z6861,Z2541,Z2541⟩,⟨Z3221,Z7503,Z3221,Z3221⟩⟩,⟨⟨Z921,Z5401,Z921,Z921⟩,⟨(R (R Z1812 u97 97) u103 103),Z6356,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2683,(R (R Z6968 u21 21) u85 85),Z2683,Z2683⟩,⟨Z3456,(R (R Z7625 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z181,Z4657,(R Z7801 u108 108),Z181⟩,⟨(R u71 Z1193 71),Z5599,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2166 u108 108),Z6660,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2875,Z7234,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z541 91),Z5055,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),Z5787,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2379 u102 102),Z6777,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7349,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z751 80),Z5321,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1544,Z6006,Z1544,Z1544⟩,⟨Z2585,(R Z6877 u128 128),Z2585,Z2585⟩,⟨Z3270,Z7558,Z3270,Z3270⟩⟩,⟨⟨(R u91 Z971 91),Z5417,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1847 98),(R (R (R Z6422 u21 21) u85 85) u108 108),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u101 Z2738 101),Z7001,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3642,(R Z7660 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3742,Z7685,(R u1 Z10 1)⟩,⟨Z1028,Z5463,Z1028,Z1028⟩,⟨(R u37 Z1907 37),Z6484,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2802 u102 102),(R (R Z7021 u108 108) u128 128),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z4945,(R Z7823 u108 108),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1236,Z5661,Z1236,Z1236⟩,⟨Z2239,(R Z6706 u128 128),Z2239,Z2239⟩,⟨(R Z2911 u128 128),(R Z7271 u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z628,Z5127,Z628,Z628⟩,⟨Z1446,Z5839,Z1446,Z1446⟩,⟨(R Z2430 u103 103),(R (R Z6816 u21 21) u85 85),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3143 121),(R Z7380 u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z816 80),Z5367,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1598 91),Z6070,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2648,(R (R Z6919 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3326,(R (R Z7597 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7770,(R u1 Z41 1)⟩,⟨Z1108,Z5488,Z1108,Z1108⟩,⟨Z2054,Z6594,Z2054,Z2054⟩,⟨Z2834,Z7176,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z450 65),Z5010,(R Z7842 u128 128),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5734,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),Z6728,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2942 121),Z7290,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z679,Z5175,Z679,Z679⟩,⟨Z1505,Z5859,Z1505,Z1505⟩,⟨Z2463,(R Z6849 u108 108),Z2463,Z2463⟩,⟨Z3202,(R Z7396 u128 128),Z3202,Z3202⟩⟩,⟨⟨Z898,Z5387,Z898,Z898⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6188,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2665,(R Z6952 u108 108),Z2665,Z2665⟩,⟨Z3415,(R (R (R Z7613 u21 21) u85 85) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,Z7789,(R u65 Z117 65)⟩,⟨Z1140,Z5507,Z1140,Z1140⟩,⟨Z2129,(R Z6628 u128 128),Z2129,Z2129⟩,⟨Z2863,(R (R Z7219 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨Z499,Z5039,Z499,Z499⟩,⟨(R u27 Z1377 27),Z5766,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2356,(R Z6763 u128 128),Z2356,Z2356⟩,⟨(R u121 Z2978 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z707,Z5215,Z707,Z707⟩,⟨Z1524,Z5976,Z1524,Z1524⟩,⟨Z2568,(R Z6865 u108 108),Z2568,Z2568⟩,⟨Z3251,Z7507,Z3251,Z3251⟩⟩,⟨⟨Z926,Z5405,Z926,Z926⟩,⟨Z1818,(R Z6374 u108 108),Z1818,Z1818⟩,⟨Z2688,Z6974,Z2688,Z2688⟩,⟨Z3509,(R (R (R Z7629 u21 21) u85 85) u128 128),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4906,Z7805,(R Z190 u72 72)⟩,⟨(R u8 Z1204 8),Z5613,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2219 u108 108),(R Z6670 u128 128),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2879,Z7242,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z550 91),Z5078,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,Z5798,Z1394,Z1394⟩,⟨Z2385,Z6797,Z2385,Z2385⟩,⟨Z3069,Z7364,Z3069,Z3069⟩⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z5325,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨Z1549,Z6016,Z1549,Z1549⟩,⟨Z2594,Z6881,Z2594,Z2594⟩,⟨Z3274,(R (R (R Z7571 u21 21) u85 85) u108 108),Z3274,Z3274⟩⟩,⟨⟨(R u91 Z980 91),Z5432,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1854,(R (R Z6430 u21 21) u85 85),Z1854,Z1854⟩,⟨Z2774,Z7005,Z2774,Z2774⟩,⟨Z3649,Z7664,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3747,Z7700,(R u1 Z18 1)⟩,⟨Z1032,Z5469,Z1032,Z1032⟩,⟨(R u37 Z1914 37),(R Z6506 u108 108),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2806,Z7025,Z2806,Z2806⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4956,(R Z7828 u108 108),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1245,Z5691,Z1245,Z1245⟩,⟨Z2243,Z6714,Z2243,Z2243⟩,⟨(R u121 Z2930 121),(R (R Z7277 u108 108) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z647,Z5141,Z647,Z647⟩,⟨Z1477,Z5844,Z1477,Z1477⟩,⟨Z2435,(R Z6822 u108 108),Z2435,Z2435⟩,⟨Z3155,Z7384,Z3155,Z3155⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5372,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R Z1631 u16 16),Z6078,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2652,Z6924,Z2652,Z2652⟩,⟨Z3353,(R (R Z7601 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3814,Z7774,(R u65 Z64 65)⟩,⟨Z1112,Z5493,Z1112,Z1112⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z6604 u108 108),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2845,(R Z7181 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z472,Z5019,(R Z7847 u128 128),Z472⟩,⟨Z1330,Z5744,Z1330,Z1330⟩,⟨(R u101 Z2320 101),Z6750,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2947 57),Z7308,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,Z5179,Z689,Z689⟩,⟨Z1509,Z5867,Z1509,Z1509⟩,⟨(R (R Z2482 u108 108) u128 128),Z6853,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3206 u128 128),(R (R Z7492 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z908,Z5393,Z908,Z908⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6222,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2670,(R (R Z6959 u21 21) u85 85),Z2670,Z2670⟩,⟨Z3433,(R (R (R (R Z7617 u21 21) u85 85) u108 108) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R Z7793 u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1144 u85 85),Z5571,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2143 u34 34),(R Z6640 u108 108),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2867,(R (R Z7223 u21 21) u85 85),Z2867,Z2867⟩⟩,⟨⟨Z507,Z5043,Z507,Z507⟩,⟨(R u91 Z1381 91),Z5776,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2362,Z6768,Z2362,Z2362⟩,⟨(R u121 Z2982 121),Z7337,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z711 80),Z5294,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1528,Z5984,Z1528,Z1528⟩,⟨Z2574,Z6869,Z2574,Z2574⟩,⟨(R Z3260 u128 128),Z7531,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z931,Z5409,Z931,Z931⟩,⟨Z1826,Z6396,Z1826,Z1826⟩,⟨Z2695,Z6978,Z2695,Z2695⟩,⟨Z3574,Z7640,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4914,Z7809,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u8 Z1211 8),Z5628,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2224,Z6680,Z2224,Z2224⟩,⟨Z2891,Z7259,Z2891,Z2891⟩⟩,⟨⟨Z565,Z5085,Z565,Z565⟩,⟨(R u27 Z1401 27),Z5818,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,Z6803,Z2401,Z2401⟩,⟨(R (R Z3099 u108 108) u128 128),Z7368,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z761 71),Z5336,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1560 27),(R Z6026 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2621,(R (R Z6904 u21 21) u85 85),Z2621,Z2621⟩,⟨Z3278,(R (R Z7575 u21 21) u85 85),Z3278,Z3278⟩⟩,⟨⟨Z1002,Z5440,Z1002,Z1002⟩,⟨Z1863,(R (R Z6438 u21 21) u85 85),Z1863,Z1863⟩,⟨Z2778,(R Z7009 u108 108),Z2778,Z2778⟩,⟨Z3665,(R Z7669 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R Z7712 u108 108),(R u65 Z25 65)⟩,⟨Z1037,Z5473,Z1037,Z1037⟩,⟨(R u37 Z1961 37),(R Z6574 u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2815,Z7029,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z372 8),Z4962,Z7833,(R u8 Z372 8)⟩,⟨(R Z1251 u72 72),Z5704,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2249,Z6719,Z2249,Z2249⟩,⟨(R u121 Z2934 121),Z7281,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z666 u69 69),Z5153,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1496,Z5848,Z1496,Z1496⟩,⟨Z2440,Z6826,Z2440,Z2440⟩,⟨Z3174,Z7388,Z3174,Z3174⟩⟩,⟨⟨Z830,Z5377,Z830,Z830⟩,⟨(R u80 Z1644 80),Z6088,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2656,Z6928,Z2656,Z2656⟩,⟨Z3373,(R (R (R Z7605 u21 21) u85 85) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3820,(R (R Z7781 u108 108) u128 128),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1132,Z5498,Z1132,Z1132⟩,⟨(R u121 Z2096 121),Z6612,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2855 u103 103),(R Z7187 u128 128),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z481,Z5026,(R Z7852 u128 128),Z481⟩,⟨Z1347,Z5750,Z1347,Z1347⟩,⟨Z2345,Z6755,Z2345,Z2345⟩,⟨(R u57 Z2954 57),(R (R Z7320 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z698 80),Z5187,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1513,Z5871,Z1513,Z1513⟩,⟨(R u121 Z2525 121),Z6857,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3210 u128 128),(R (R Z7497 u21 21) u85 85),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z914,Z5397,Z914,Z914⟩,⟨Z1787,Z6264,Z1787,Z1787⟩,⟨Z2676,(R (R (R Z6964 u21 21) u85 85) u108 108),Z2676,Z2676⟩,⟨Z3445,(R (R Z7621 u21 21) u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3890,(R Z7797 u108 108),(R u8 Z158 8)⟩,⟨Z1148,Z5587,Z1148,Z1148⟩,⟨(R u98 Z2160 98),(R Z6648 u108 108),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2871,Z7229,Z2871,Z2871⟩⟩,⟨⟨Z511,Z5051,Z511,Z511⟩,⟨(R u91 Z1385 91),Z5783,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,Z6773,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7341,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z722,Z5313,Z722,Z722⟩,⟨Z1539,Z5998,Z1539,Z1539⟩,⟨Z2580,(R Z6873 u128 128),Z2580,Z2580⟩,⟨Z3266,Z7540,Z3266,Z3266⟩⟩,⟨⟨Z935,Z5413,Z935,Z935⟩,⟨Z1836,(R (R Z6414 u21 21) u85 85),Z1836,Z1836⟩,⟨(R u37 Z2703 37),(R Z6985 u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3613,Z7655,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z272,Z4928,Z7813,Z272⟩,⟨Z1219,Z5636,Z1219,Z1219⟩,⟨Z2229,Z6690,Z2229,Z2229⟩,⟨Z2898,Z7263,Z2898,Z2898⟩⟩,⟨⟨(R Z588 u16 16),Z5094,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1423 91),Z5828,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2407,(R (R Z6807 u21 21) u85 85),Z2407,Z2407⟩,⟨(R (R Z3103 u108 108) u128 128),Z7372,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z770 71),Z5348,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1584 91),Z6046,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,Z6909,Z2632,Z2632⟩,⟨Z3282,(R (R Z7580 u21 21) u85 85),Z3282,Z3282⟩⟩,⟨⟨Z1016,Z5444,Z1016,Z1016⟩,⟨(R u37 Z1876 37),(R (R (R Z6448 u21 21) u85 85) u128 128),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2784,Z7013,Z2784,Z2784⟩,⟨Z3690,Z7674,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,Z7680,(R u1 Z7 1)⟩,⟨Z1025,Z5460,Z1025,Z1025⟩,⟨(R u37 Z1888 37),Z6476,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2794,(R Z7018 u108 108),Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4942,(R Z7819 u108 108),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1229,Z5649,Z1229,Z1229⟩,⟨Z2234,(R Z6700 u128 128),Z2234,Z2234⟩,⟨Z2908,Z7268,Z2908,Z2908⟩⟩,⟨⟨(R u80 Z608 80),Z5123,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1428 91),Z5833,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,(R (R Z6813 u21 21) u85 85),Z2421,Z2421⟩,⟨(R u121 Z3137 121),(R Z7377 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z810 80),Z5364,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1592 91),Z6060,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,Z6914,Z2645,Z2645⟩,⟨Z3290,(R (R Z7585 u21 21) u85 85),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,Z7721,(R u1 Z37 1)⟩,⟨Z1095,Z5484,Z1095,Z1095⟩,⟨(R u8 Z2020 8),Z6588,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2830,Z7034,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z437 65),Z5003,(R Z7839 u128 128),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5727,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),Z6725,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2939 121),(R Z7286 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z676,Z5167,Z676,Z676⟩,⟨Z1502,Z5853,Z1502,Z1502⟩,⟨Z2449,Z6835,Z2449,Z2449⟩,⟨Z3193,Z7393,Z3193,Z3193⟩⟩,⟨⟨Z883,Z5382,Z883,Z883⟩,⟨(R u98 Z1752 98),(R Z6098 u128 128),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2662,Z6947,Z2662,Z2662⟩,⟨Z3397,(R (R Z7610 u21 21) u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3835,(R Z7786 u128 128),(R u1 Z92 1)⟩,⟨Z1137,Z5504,Z1137,Z1137⟩,⟨(R Z2112 u97 97),Z6622,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2860,(R (R Z7215 u21 21) u85 85),Z2860,Z2860⟩⟩,⟨⟨Z491,Z5033,Z491,Z491⟩,⟨Z1356,Z5763,Z1356,Z1356⟩,⟨Z2353,Z6760,Z2353,Z2353⟩,⟨(R u121 Z2975 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z703,Z5192,Z703,Z703⟩,⟨Z1518,Z5966,Z1518,Z1518⟩,⟨Z2554,(R Z6862 u128 128),Z2554,Z2554⟩,⟨Z3225,Z7504,Z3225,Z3225⟩⟩,⟨⟨Z922,Z5402,Z922,Z922⟩,⟨(R (R Z1813 u97 97) u103 103),Z6358,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2684,(R (R Z6969 u21 21) u85 85),Z2684,Z2684⟩,⟨Z3465,(R (R (R Z7626 u21 21) u85 85) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z187,Z4719,(R (R Z7802 u108 108) u128 128),Z187⟩,⟨(R u71 Z1194 71),Z5601,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2170,Z6662,Z2170,Z2170⟩,⟨Z2876,Z7235,Z2876,Z2876⟩⟩,⟨⟨(R u91 Z544 91),Z5056,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1391 91),Z5789,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2380 u102 102),(R Z6778 u128 128),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7351,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5322,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨Z1546,Z6010,Z1546,Z1546⟩,⟨(R u98 Z2586 98),Z6878,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3271,(R (R Z7567 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z973 91),Z5420,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1848 98),(R (R (R Z6424 u21 21) u85 85) u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 Z2740 101),(R Z7002 u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3644,Z7661,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3743,Z7697,(R u1 Z11 1)⟩,⟨Z1029,Z5465,Z1029,Z1029⟩,⟨(R u37 Z1908 37),Z6488,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2803 u102 102),Z7022,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4946,(R Z7824 u108 108),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1238,Z5670,Z1238,Z1238⟩,⟨Z2240,(R Z6708 u128 128),Z2240,Z2240⟩,⟨(R u57 Z2916 57),(R Z7272 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z640,Z5134,Z640,Z640⟩,⟨Z1447,Z5840,Z1447,Z1447⟩,⟨(R Z2432 u103 103),(R (R (R Z6817 u21 21) u85 85) u128 128),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3144 121),(R Z7381 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z819 80),Z5368,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1606,Z6072,Z1606,Z1606⟩,⟨Z2649,Z6920,Z2649,Z2649⟩,⟨Z3337,(R (R (R Z7598 u21 21) u85 85) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,Z7771,(R u1 Z43 1)⟩,⟨Z1109,Z5489,Z1109,Z1109⟩,⟨(R (R Z2058 u102 102) u103 103),(R Z6598 u128 128),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2836,Z7177,Z2836,Z2836⟩⟩,⟨⟨Z455,Z5013,Z7843,Z455⟩,⟨Z1307,Z5735,Z1307,Z1307⟩,⟨(R u101 Z2313 101),Z6729,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2943 121),(R Z7291 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z680,Z5176,Z680,Z680⟩,⟨Z1506,Z5863,Z1506,Z1506⟩,⟨(R u80 Z2465 80),Z6850,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3203,(R Z7397 u128 128),Z3203,Z3203⟩⟩,⟨⟨Z901,Z5390,Z901,Z901⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6198,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2666,Z6954,Z2666,Z2666⟩,⟨Z3417,(R (R (R Z7614 u21 21) u85 85) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R Z7790 u128 128),(R u65 Z118 65)⟩,⟨Z1141,Z5508,Z1141,Z1141⟩,⟨Z2130,(R Z6630 u108 108),Z2130,Z2130⟩,⟨Z2864,(R (R (R Z7220 u21 21) u85 85) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z501,Z5040,Z501,Z501⟩,⟨(R u91 Z1378 91),Z5767,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2358,Z6765,Z2358,Z2358⟩,⟨(R u121 Z2979 121),Z7334,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z708 80),Z5218,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1525,(R (R Z5978 u21 21) u85 85),Z1525,Z1525⟩,⟨(R u98 Z2570 98),(R Z6866 u108 108),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3257,Z7509,Z3257,Z3257⟩⟩,⟨⟨Z927,Z5406,Z927,Z927⟩,⟨Z1823,Z6382,Z1823,Z1823⟩,⟨Z2690,(R Z6975 u108 108),Z2690,Z2690⟩,⟨Z3546,(R (R (R Z7631 u21 21) u85 85) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z191,Z4910,Z7806,Z191⟩,⟨(R u8 Z1207 8),Z5615,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2220 u108 108),Z6674,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2886,Z7244,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z554 91),Z5082,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z5799,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,Z6798,Z2388,Z2388⟩,⟨Z3072,Z7365,Z3072,Z3072⟩⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z5326,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨Z1550,Z6018,Z1550,Z1550⟩,⟨Z2597,(R Z6882 u128 128),Z2597,Z2597⟩,⟨Z3275,(R (R Z7572 u21 21) u85 85),Z3275,Z3275⟩⟩,⟨⟨(R u91 Z982 91),Z5433,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1856 98),(R (R Z6432 u21 21) u85 85),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2775,Z7006,Z2775,Z2775⟩,⟨Z3651,Z7665,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,Z7702,(R u65 Z19 65)⟩,⟨Z1033,Z5470,Z1033,Z1033⟩,⟨(R u37 Z1915 37),Z6518,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2807,(R Z7026 u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u8 Z365 8),Z4957,(R (R Z7829 u108 108) u128 128),(R u8 Z365 8)⟩,⟨(R Z1248 u72 72),Z5692,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2244,Z6715,Z2244,Z2244⟩,⟨(R u121 Z2931 121),Z7278,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z648,Z5144,Z648,Z648⟩,⟨Z1483,Z5845,Z1483,Z1483⟩,⟨Z2436,Z6823,Z2436,Z2436⟩,⟨Z3158,Z7385,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5373,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1635 80),Z6082,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2653,(R Z6925 u108 108),Z2653,Z2653⟩,⟨Z3355,(R (R Z7602 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3816,(R Z7775 u128 128),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1113,Z5494,Z1113,Z1113⟩,⟨(R (R Z2062 u72 72) u103 103),Z6606,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨Z2847,Z7182,Z2847,Z2847⟩⟩,⟨⟨Z475,Z5020,(R Z7848 u128 128),Z475⟩,⟨Z1331,Z5747,Z1331,Z1331⟩,⟨(R u101 Z2322 101),(R (R Z6751 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2949 57),Z7314,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z690,Z5180,Z690,Z690⟩,⟨Z1510,Z5868,Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z6854,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3207 u128 128),(R (R Z7493 u21 21) u85 85),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z909,Z5394,Z909,Z909⟩,⟨Z1765,Z6224,Z1765,Z1765⟩,⟨Z2672,(R (R Z6960 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3437,(R (R Z7618 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,Z7794,(R u65 Z129 65)⟩,⟨(R Z1145 u85 85),Z5572,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u98 Z2148 98),(R Z6642 u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2868,(R (R Z7224 u21 21) u85 85),Z2868,Z2868⟩⟩,⟨⟨Z508,Z5044,Z508,Z508⟩,⟨(R u91 Z1382 91),Z5779,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,Z6770,Z2365,Z2365⟩,⟨Z2998,Z7338,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z712 80),Z5307,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1530,Z5986,Z1530,Z1530⟩,⟨(R u98 Z2577 98),Z6870,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨(R Z3262 u128 128),Z7533,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z932,Z5410,Z932,Z932⟩,⟨Z1827,(R Z6398 u128 128),Z1827,Z1827⟩,⟨Z2697,Z6979,Z2697,Z2697⟩,⟨Z3595,Z7652,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4917,Z7810,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u8 Z1215 8),Z5632,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2226,Z6682,Z2226,Z2226⟩,⟨Z2892,Z7260,Z2892,Z2892⟩⟩,⟨⟨Z574,Z5089,Z574,Z574⟩,⟨(R u27 Z1403 27),Z5819,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,Z6804,Z2403,Z2403⟩,⟨(R Z3100 u128 128),(R Z7369 u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u71 Z764 71),Z5340,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1565 27),(R Z6028 u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2623,Z6905,Z2623,Z2623⟩,⟨Z3279,(R (R Z7576 u21 21) u85 85),Z3279,Z3279⟩⟩,⟨⟨Z1005,Z5441,Z1005,Z1005⟩,⟨(R Z1869 u108 108),(R (R Z6442 u21 21) u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2779,Z7010,Z2779,Z2779⟩,⟨Z3666,(R Z7670 u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7714 u108 108),(R u65 Z26 65)⟩,⟨Z1038,Z5474,Z1038,Z1038⟩,⟨(R u37 Z1969 37),(R Z6576 u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2817,(R Z7030 u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z4963,Z7834,(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨(R Z1252 u72 72),Z5713,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2276,Z6720,Z2276,Z2276⟩,⟨(R u121 Z2935 121),(R Z7282 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z668 u69 69),Z5154,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1498 u85 85),Z5849,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2441,Z6827,Z2441,Z2441⟩,⟨Z3178,Z7389,Z3178,Z3178⟩⟩,⟨⟨(R u65 Z859 65),Z5378,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1646 80),Z6090,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2657,Z6929,Z2657,Z2657⟩,⟨Z3375,(R (R Z7606 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,Z7782,(R u65 Z69 65)⟩,⟨Z1133,Z5499,Z1133,Z1133⟩,⟨(R u121 Z2100 121),Z6614,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2856 u103 103),(R (R Z7202 u21 21) u85 85),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z482,Z5028,Z482,Z482⟩,⟨Z1348,Z5751,Z1348,Z1348⟩,⟨Z2348,Z6756,Z2348,Z2348⟩,⟨(R u57 Z2955 57),(R (R Z7321 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z699 80),Z5188,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1514,Z5872,Z1514,Z1514⟩,⟨(R u121 Z2529 121),Z6858,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3211,(R (R Z7498 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z916,Z5398,Z916,Z916⟩,⟨Z1788,Z6274,Z1788,Z1788⟩,⟨Z2677,(R (R Z6965 u21 21) u85 85),Z2677,Z2677⟩,⟨Z3446,(R (R (R Z7622 u21 21) u85 85) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3891,(R Z7798 u108 108),(R u8 Z160 8)⟩,⟨(R u71 Z1180 71),Z5591,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u98 Z2161 98),(R (R Z6650 u108 108) u128 128),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2872,Z7230,Z2872,Z2872⟩⟩,⟨⟨Z512,Z5052,Z512,Z512⟩,⟨(R u91 Z1387 91),Z5784,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,Z6774,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7344,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z724,Z5316,Z724,Z724⟩,⟨Z1540,Z6000,Z1540,Z1540⟩,⟨(R u98 Z2581 98),Z6874,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3267,Z7543,Z3267,Z3267⟩⟩,⟨⟨(R u27 Z941 27),Z5414,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1837,(R (R Z6416 u21 21) u85 85),Z1837,Z1837⟩,⟨(R u101 Z2729 101),Z6986,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3618,Z7656,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z290,Z4929,(R Z7814 u128 128),Z290⟩,⟨(R u8 Z1220 8),Z5637,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2230,Z6692,Z2230,Z2230⟩,⟨Z2901,(R Z7264 u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u80 Z592 80),Z5098,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1424 91),Z5829,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2409,(R (R Z6809 u21 21) u85 85),Z2409,Z2409⟩,⟨(R u57 Z3112 57),Z7373,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z804 80),Z5350,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1585 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,(R Z6910 u108 108),Z2639,Z2639⟩,⟨Z3283,(R (R (R Z7581 u21 21) u85 85) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z1018,Z5450,Z1018,Z1018⟩,⟨(R u37 Z1879 37),Z6460,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2786,Z7014,Z2786,Z2786⟩,⟨Z3691,Z7675,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3727,Z7682,(R u1 Z8 1)⟩,⟨Z1026,Z5461,Z1026,Z1026⟩,⟨(R u101 Z1901 101),Z6480,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R Z7019 u108 108),Z2797,Z2797⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4943,(R Z7820 u108 108),(R (R Z298 u69 69) u102 102)⟩,⟨Z1231,Z5656,Z1231,Z1231⟩,⟨Z2235,Z6702,Z2235,Z2235⟩,⟨(R Z2909 u128 128),Z7269,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z615 u108 108),Z5124,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1429 91),Z5834,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,(R (R Z6814 u21 21) u85 85),Z2424,Z2424⟩,⟨(R u121 Z3138 121),(R Z7378 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z813 80),Z5365,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1596 91),Z6066,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z6915,Z2646,Z2646⟩,⟨Z3317,(R (R Z7586 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,Z7728,(R u1 Z38 1)⟩,⟨Z1106,Z5485,Z1106,Z1106⟩,⟨(R u8 Z2030 8),Z6590,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2831,(R Z7035 u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z441 65),Z5005,Z7840,(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5728,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),Z6726,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2940 121),Z7287,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z677,Z5168,Z677,Z677⟩,⟨Z1503,Z5854,Z1503,Z1503⟩,⟨Z2452,Z6837,Z2452,Z2452⟩,⟨Z3194,(R Z7394 u128 128),Z3194,Z3194⟩⟩,⟨⟨Z885,Z5383,Z885,Z885⟩,⟨(R u98 Z1753 98),(R Z6100 u128 128),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2663,Z6950,Z2663,Z2663⟩,⟨Z3412,(R (R (R Z7611 u21 21) u85 85) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z7787,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1138,Z5505,Z1138,Z1138⟩,⟨Z2117,Z6624,Z2117,Z2117⟩,⟨Z2861,(R (R Z7216 u21 21) u85 85),Z2861,Z2861⟩⟩,⟨⟨Z492,Z5035,Z492,Z492⟩,⟨Z1357,Z5764,Z1357,Z1357⟩,⟨Z2354,Z6761,Z2354,Z2354⟩,⟨(R u121 Z2976 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z705,Z5198,Z705,Z705⟩,⟨Z1519,Z5968,Z1519,Z1519⟩,⟨(R Z2564 u34 34),(R Z6863 u108 108),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3231,(R Z7505 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z924,Z5403,Z924,Z924⟩,⟨(R (R Z1814 u97 97) u103 103),Z6366,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2685,(R (R (R Z6970 u21 21) u85 85) u128 128),Z2685,Z2685⟩,⟨Z3489,(R (R Z7627 u21 21) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4727,Z7803,(R Z188 u72 72)⟩,⟨(R Z1196 u85 85),Z5604,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2175,Z6664,Z2175,Z2175⟩,⟨Z2877,Z7236,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z546 91),Z5069,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1392 91),Z5792,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2381 u102 102),(R (R Z6793 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3052,Z7362,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z753 80),Z5323,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1547,Z6012,Z1547,Z1547⟩,⟨(R u98 Z2587 98),Z6879,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3272,(R (R Z7569 u21 21) u85 85),Z3272,Z3272⟩⟩,⟨⟨(R u91 Z977 91),Z5427,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1850,(R (R Z6426 u21 21) u85 85),Z1850,Z1850⟩,⟨(R Z2748 u85 85),Z7003,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3645,Z7662,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R Z7698 u108 108),(R u1 Z15 1)⟩,⟨Z1030,Z5467,Z1030,Z1030⟩,⟨(R u37 Z1909 37),Z6498,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2804 u102 102),Z7023,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4947,(R Z7825 u108 108),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1240,Z5680,Z1240,Z1240⟩,⟨Z2241,(R Z6710 u128 128),Z2241,Z2241⟩,⟨(R u57 Z2917 57),(R Z7273 u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z643,Z5136,Z643,Z643⟩,⟨Z1470,Z5842,Z1470,Z1470⟩,⟨(R Z2433 u103 103),Z6820,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3149 121),(R (R Z7382 u108 108) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z822 80),Z5369,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1621,(R Z6074 u108 108),Z1621,Z1621⟩,⟨Z2650,Z6921,Z2650,Z2650⟩,⟨Z3351,(R (R Z7599 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,Z7772,(R u65 Z62 65)⟩,⟨Z1110,Z5490,Z1110,Z1110⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z6600 u128 128),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2839,Z7179,Z2839,Z2839⟩⟩,⟨⟨Z459,Z5017,(R Z7845 u128 128),Z459⟩,⟨Z1324,Z5736,Z1324,Z1324⟩,⟨(R u101 Z2316 101),(R Z6730 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2944 121),(R Z7292 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z681,Z5177,Z681,Z681⟩,⟨Z1507,Z5865,Z1507,Z1507⟩,⟨(R u80 Z2470 80),Z6851,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3204,(R (R Z7489 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z904,Z5391,Z904,Z904⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6202,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2667,Z6957,Z2667,Z2667⟩,⟨Z3418,(R (R (R Z7615 u21 21) u85 85) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z7791,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1142 u85 85),Z5536,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2139 u34 34),(R Z6636 u108 108),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2865,(R (R Z7221 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z504,Z5041,Z504,Z504⟩,⟨(R u91 Z1379 91),Z5770,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2359,(R (R Z6766 u21 21) u85 85),Z2359,Z2359⟩,⟨(R u121 Z2980 121),Z7335,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z709 80),Z5221,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1526,(R (R Z5980 u21 21) u85 85),Z1526,Z1526⟩,⟨Z2571,(R Z6867 u108 108),Z2571,Z2571⟩,⟨(R Z3258 u128 128),Z7510,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z929,Z5407,Z929,Z929⟩,⟨Z1824,Z6390,Z1824,Z1824⟩,⟨Z2691,Z6976,Z2691,Z2691⟩,⟨Z3564,(R (R (R Z7632 u21 21) u85 85) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4912,(R Z7807 u128 128),(R Z192 u72 72)⟩,⟨Z1208,Z5621,Z1208,Z1208⟩,⟨(R Z2221 u108 108),Z6676,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2888,Z7246,Z2888,Z2888⟩⟩,⟨⟨(R u91 Z557 91),Z5083,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),Z5811,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2389,(R Z6799 u108 108),Z2389,Z2389⟩,⟨Z3074,Z7366,Z3074,Z3074⟩⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z5329,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨Z1552,Z6022,Z1552,Z1552⟩,⟨Z2600,(R Z6883 u128 128),Z2600,Z2600⟩,⟨Z3276,(R (R Z7573 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨Z989,Z5436,Z989,Z989⟩,⟨(R u98 Z1857 98),(R (R Z6434 u21 21) u85 85),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2776,Z7007,Z2776,Z2776⟩,⟨Z3661,(R Z7667 u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,Z7703,(R u65 Z21 65)⟩,⟨Z1034,Z5471,Z1034,Z1034⟩,⟨(R u37 Z1959 37),Z6570,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2808,Z7027,Z2808,Z2808⟩⟩,⟨⟨(R u8 Z366 8),Z4958,(R (R Z7831 u108 108) u128 128),(R u8 Z366 8)⟩,⟨Z1249,Z5699,Z1249,Z1249⟩,⟨Z2245,Z6717,Z2245,Z2245⟩,⟨(R u121 Z2932 121),Z7279,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z654,Z5146,Z654,Z654⟩,⟨(R Z1494 u85 85),Z5846,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2437,Z6824,Z2437,Z2437⟩,⟨Z3172,Z7386,Z3172,Z3172⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5374,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1640 80),Z6084,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2654,Z6926,Z2654,Z2654⟩,⟨Z3359,(R (R Z7603 u21 21) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R Z7777 u108 108),(R u65 Z66 65)⟩,⟨Z1114,Z5496,Z1114,Z1114⟩,⟨(R u57 Z2067 57),Z6608,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2850,Z7185,Z2850,Z2850⟩⟩,⟨⟨Z478,Z5021,Z7849,Z478⟩,⟨Z1344,Z5748,Z1344,Z1344⟩,⟨Z2325,Z6752,Z2325,Z2325⟩,⟨(R u57 Z2950 57),Z7315,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z691,Z5183,Z691,Z691⟩,⟨Z1511,Z5869,Z1511,Z1511⟩,⟨(R u121 Z2519 121),(R Z6855 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3208 u128 128),(R (R (R Z7494 u21 21) u85 85) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z910,Z5395,Z910,Z910⟩,⟨Z1773,Z6248,Z1773,Z1773⟩,⟨Z2673,(R (R Z6962 u21 21) u85 85),Z2673,Z2673⟩,⟨Z3441,(R (R Z7619 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R Z7795 u128 128),(R u65 Z130 65)⟩,⟨(R Z1146 u85 85),Z5574,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2150,(R Z6644 u108 108),Z2150,Z2150⟩,⟨Z2869,(R (R Z7225 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨Z509,Z5047,Z509,Z509⟩,⟨(R u91 Z1383 91),Z5780,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,Z6771,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7339,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z713 80),Z5308,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1535,Z5994,Z1535,Z1535⟩,⟨Z2578,Z6871,Z2578,Z2578⟩,⟨Z3263,Z7536,Z3263,Z3263⟩⟩,⟨⟨Z933,Z5411,Z933,Z933⟩,⟨Z1828,(R (R Z6402 u21 21) u85 85),Z1828,Z1828⟩,⟨Z2699,Z6980,Z2699,Z2699⟩,⟨Z3602,(R Z7653 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z247,Z4918,(R Z7811 u128 128),Z247⟩,⟨(R u8 Z1217 8),Z5634,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2227,Z6684,Z2227,Z2227⟩,⟨Z2895,Z7261,Z2895,Z2895⟩⟩,⟨⟨Z580,Z5090,Z580,Z580⟩,⟨(R u91 Z1421 91),Z5820,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,(R Z6805 u128 128),Z2404,Z2404⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7370 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z765 71),Z5341,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1566 27),Z6038,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2626,Z6906,Z2626,Z2626⟩,⟨Z3280,(R (R (R Z7577 u21 21) u85 85) u128 128),Z3280,Z3280⟩⟩,⟨⟨Z1008,Z5442,Z1008,Z1008⟩,⟨(R u37 Z1873 37),(R (R Z6444 u21 21) u85 85),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2781,Z7011,Z2781,Z2781⟩,⟨Z3670,(R Z7671 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R Z7716 u108 108),(R u65 Z31 65)⟩,⟨Z1039,Z5477,Z1039,Z1039⟩,⟨(R u37 Z1970 37),Z6578,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,Z7031,Z2824,Z2824⟩⟩,⟨⟨Z406,Z4965,Z7835,Z406⟩,⟨(R Z1253 u72 72),Z5715,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2278 37),Z6722,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2936 121),Z7283,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z669 u69 69),Z5158,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1499 u85 85),Z5850,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2443,Z6830,Z2443,Z2443⟩,⟨Z3180,Z7390,Z3180,Z3180⟩⟩,⟨⟨(R u65 Z866 65),Z5379,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1649 80),Z6092,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2658,Z6930,Z2658,Z2658⟩,⟨Z3376,(R (R Z7607 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3823,Z7783,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1134,Z5500,Z1134,Z1134⟩,⟨(R u121 Z2102 121),Z6616,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2857 u103 103),Z7207,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z484,Z5029,Z484,Z484⟩,⟨Z1350,Z5752,Z1350,Z1350⟩,⟨Z2350,(R Z6757 u108 108),Z2350,Z2350⟩,⟨(R u57 Z2956 57),(R (R Z7323 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z700 80),Z5189,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1515,Z5954,Z1515,Z1515⟩,⟨(R u121 Z2532 121),Z6859,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3214,(R (R Z7499 u21 21) u85 85),Z3214,Z3214⟩⟩,⟨⟨Z918,Z5399,Z918,Z918⟩,⟨Z1799,Z6280,Z1799,Z1799⟩,⟨Z2678,(R (R Z6966 u21 21) u85 85),Z2678,Z2678⟩,⟨Z3447,(R (R Z7623 u21 21) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z165,Z4305,(R Z7799 u108 108),Z165⟩,⟨(R u71 Z1182 71),Z5594,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2162,(R (R Z6652 u108 108) u128 128),Z2162,Z2162⟩,⟨Z2873,Z7232,Z2873,Z2873⟩⟩,⟨⟨(R u27 Z518 27),Z5053,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z5785,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2376 u102 102),Z6775,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7346 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z740,Z5317,Z740,Z740⟩,⟨Z1541,(R Z6002 u108 108),Z1541,Z1541⟩,⟨(R u98 Z2583 98),Z6875,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3268,Z7544,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z967 91),Z5415,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1838,(R (R Z6418 u21 21) u85 85),Z1838,Z1838⟩,⟨(R u101 Z2732 101),Z6988,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3619,Z7657,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4934,Z7815,(R (R Z294 u69 69) u72 72)⟩,⟨(R u8 Z1221 8),Z5643,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2231,Z6694,Z2231,Z2231⟩,⟨Z2904,(R Z7265 u108 108),Z2904,Z2904⟩⟩,⟨⟨(R u80 Z596 80),Z5100,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1425 91),Z5830,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2411,(R (R Z6810 u21 21) u85 85),Z2411,Z2411⟩,⟨(R u57 Z3118 57),Z7374,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z806 80),Z5352,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1586 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,Z6911,Z2641,Z2641⟩,⟨Z3284,(R (R Z7582 u21 21) u85 85),Z3284,Z3284⟩⟩,⟨⟨Z1019,Z5452,Z1019,Z1019⟩,⟨(R u37 Z1880 37),Z6462,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2788,(R Z7015 u128 128),Z2788,Z2788⟩,⟨Z3692,Z7676,Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31773 ok31773)
