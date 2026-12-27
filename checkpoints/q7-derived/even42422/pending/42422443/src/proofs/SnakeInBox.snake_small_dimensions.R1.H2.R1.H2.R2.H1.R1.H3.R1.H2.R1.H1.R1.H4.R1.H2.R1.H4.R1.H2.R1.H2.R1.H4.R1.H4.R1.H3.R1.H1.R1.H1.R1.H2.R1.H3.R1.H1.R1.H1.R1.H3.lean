import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s33511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 1008913530458210348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1468229559387799558) (lf 138553498501216) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 7449976939) (lf 90169349013516) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155211) (lf 3293511) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 963877535526600768) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353737) (lf 8855301938875533361192) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372022478413690945710) (lf 120956211920916) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10330428900450345598984) (lf 3416479) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098979476296204436) (lf 1135030264486920288) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853147) (lf 8855473077860397006892) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 122056797306916) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014166282395) (lf 1026927927625547800) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123837) (lf 139649252048936) (lf 16980123837) (lf 16980123837)) (node (lf 15101321377) (lf 9372063005305799114848) (lf 15101321377) (lf 15101321377)) (node (lf 140203773386943) (lf 8707854091473201627184) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204363) (lf 3227925) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 963865987097739310) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925325) (lf 139654889193596) (lf 1925325) (lf 1925325)) (node (lf 13429734148749317144620) (lf 8707709956493916209164) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96217938911367) (lf 3490133) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 954873085252239432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531287651155091538) (lf 9150593959243499175976) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8657969233) (lf 87971265249306) (lf 8657969233) (lf 8657969233))) (node (node (lf 12416458905) (lf 11543863340) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 1117019164512288870) (lf 3825639449) (lf 3825639449)) (node (lf 15101305045) (lf 8264979113515059462196) (lf 15101305045) (lf 15101305045)) (node (lf 16980598971) (lf 140748495257636) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104910) (lf 878307491057238046) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 123156980039726) (lf 8523341855) (lf 8523341855)) (node (lf 15772459235) (lf 9445363544462503018504) (lf 15772459235) (lf 15772459235)) (node (lf 70927023611969) (lf 140752253354076) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222793) (lf 1008905281906409524) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832738445) (lf 9150593950447406153752) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 84671925010446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182836929063844724740) (lf 3342687) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106114751783085) (lf 1144024269602144328) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868629) (lf 9372080988917983051816) (lf 16711868629) (lf 16711868629)) (node (lf 1153054011731607728) (lf 122056126218266) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14832378011) (lf 15033524320) (lf 14832378011) (lf 14832378011)) (node (lf 16711622809) (lf 1144052856904466556) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 8855446067257749012544) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768221) (lf 129754989428796) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 106113677910169) (lf 783718703467708456) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 105565599039546) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 6936714436824497684488) (lf 1892455) (lf 1892455)) (lf 141304359002305))) (node (node (node (lf 40134926082057) (lf 3424567) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723149) (lf 963872584167505978) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027448463) (lf 6641602578033813061672) (lf 14027448463) (lf 14027448463)) (node (lf 132507192090855) (lf 6051225691885624573972) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268893331) (lf 3211631) (lf 10268893331) (lf 10268893331)) (node (lf 31339638464533) (lf 1035945575126450262) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711753881) (lf 8265006130714777223212) (lf 16711753881) (lf 16711753881)) (node (lf 8121131061) (lf 96767761055776) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832607373) (lf 878294296514854936) (lf 14832607373) (lf 14832607373)) (node (lf 68723570860077) (lf 131951999451166) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 8855464086054305038408) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345000124) (lf 140752253354076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414891845003001860) (lf 1035935127954047016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288670369) (lf 139650862661696) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016393) (lf 129751499767816) (lf 8121016393) (lf 8121016393)) (lf 141303419248833)))) (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 1035935128222482476) (lf 3154452519) (lf 3154452519)) (node (lf 598025) (lf 136354743648356) (lf 598025) (lf 598025)) (node (lf 16846266603) (lf 96766418878476) (lf 16846266603) (lf 16846266603))) (node (node (lf 147335430619140) (lf 3244363) (lf 147335430619140) (lf 147335430619140)) (node (lf 91277957943850287122137102) (lf 1026927930309902400) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898670284) (lf 7822320299542938452008) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 96766955749396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893333) (lf 3408255) (lf 10268893333) (lf 10268893333)) (node (lf 516119) (lf 1035953271707844708) (lf 516119) (lf 516119)) (node (lf 14698569883) (lf 9298276000423524368428) (lf 14698569883) (lf 14698569883)) (node (lf 17249018101) (lf 96768029491236) (lf 17249018101) (lf 17249018101))) (node (node (lf 105014166282383) (lf 1080971123154092056) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091053) (lf 105564659515436) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 9150666049822886068324) (lf 15101305041) (lf 15101305041)) (node (lf 1153061708313116862) (lf 122058407919676) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 1080959577409585198) (lf 3288670245) (lf 3288670245)) (node (lf 1925327) (lf 8486258962213521129496) (lf 1925327) (lf 1925327)) (node (lf 132507057873125) (lf 129751768203276) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 927837190347636870) (lf 3424599) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737416622125) (lf 1008916280780783688) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916693) (lf 8855464068462118993960) (lf 14295916693) (lf 14295916693)) (node (lf 132507192107217) (lf 103364428267546) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404368998033136959498) (lf 12080734260) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8120705081) (lf 1144040762276560998) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 9298023803242437673012) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846250171) (lf 9445795905419894161444) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342749209) (lf 963877533244899358) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 136351119769646) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8781289765007005958152) (lf 1876069) (lf 1876069)) (node (lf 70926889525345) (lf 130857722298476) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1105927) (lf 3408175) (lf 1105927) (lf 1105927)) (node (lf 828759099802173576) (lf 1035926879670681652) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 663631) (lf 6420223629252828135454) (lf 663631) (lf 663631)) (node (lf 9298240007367613317292) (lf 120955809267726) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 1026937276360065108) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255833) (lf 8264925065921484406828) (lf 15101255833) (lf 15101255833)) (node (lf 1666398940121808978) (lf 8781641055673546145818) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 12684845197) (lf 15436177510) (lf 12684845197) (lf 12684845197)) (node (lf 138001394393243) (lf 105563317338136) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 9298185939426093072448) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067049149) (lf 1802332) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15101075617) (lf 864783496760524840) (lf 15101075617) (lf 15101075617)) (node (lf 96718788228421268288241712) (lf 131953878499386) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15973802210) (lf 114358336749576) (lf 15973802210) (lf 15973802210)) (lf 141304358904033))) (node (node (node (lf 79791760605869319544422404) (lf 3391803) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915728511117) (lf 1035930178205564986) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 8412490009113151242280) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 8781343814799604269076) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546515) (lf 3359091) (lf 10671546515) (lf 10671546515)) (node (lf 11363716799950966136868) (lf 1135024763170685014) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1117010369560772760) (lf 9371810775139363586092) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 7852564533) (lf 120957017227296) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282853200012) (lf 878300893584719896) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 68723570810925) (lf 95668786282536) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010313249) (lf 9371981927318366765128) (lf 70925010313249) (lf 70925010313249)) (node (lf 2089087) (lf 130857722298476) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499043) (lf 1134999474403246120) (lf 99517413499043) (lf 99517413499043)) (node (lf 7121298999747529801888) (lf 131954818023496) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584129097) (lf 9445723832432693313544) (lf 7584129097) (lf 7584129097)) (lf 9482770506746634698944)))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 1138821) (lf 1138821)) (node (lf 11745435815) (lf 1116999921515298860) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 136354877866086) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 120955675049996) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 3178833) (lf 11610988677) (lf 11610988677)) (node (lf 131404458762415) (lf 1080971125838446656) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 8855337967672552390696) (lf 6107619411) (lf 6107619411)) (node (lf 7584210993) (lf 122055723565076) (lf 7584210993) (lf 7584210993))) (node (node (lf 88520954912905) (lf 3277185) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515671) (lf 1117018065000661092) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 8855247898978539700270) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 8117414159328276348964) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076311) (lf 1143997877564981272) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 123156845821996) (lf 4362592303) (lf 4362592303)) (node (lf 123709890896033) (lf 9150666050922397696102) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841393) (lf 120960238452816) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 872488965) (lf 3195163) (lf 872488965) (lf 872488965)) (node (lf 3288670217) (lf 1135014320159031342) (lf 3288670217) (lf 3288670217)) (node (lf 1925339) (lf 7084324427007554584600) (lf 1925339) (lf 1925339)) (node (lf 130307900350637) (lf 8781641047976964751372) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1812111379) (lf 3195229) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 1035937878545055816) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364884) (lf 8855473075661373751336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507191877809) (lf 122056126218266) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550660251) (lf 12886040640) (lf 12550660251) (lf 12550660251)) (node (lf 12416622761) (lf 1135039060579942512) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 9298185932829023305780) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889607277) (lf 122057602613296) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1297089471455674392) (lf 1080950781316562974) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12819226783) (lf 109963242962996) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 81372987424776) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926621089857) (lf 8781650092559614853200) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 122887) (lf 3309873) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 1116999922052169780) (lf 26941055082509) (lf 26941055082509)) (node (lf 778319) (lf 9371702681051725103134) (lf 778319) (lf 778319)) (node (lf 62129856897071) (lf 103363622961166) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295441557) (lf 3391851) (lf 14295441557) (lf 14295441557)) (node (lf 132504104607913) (lf 1117009268907638868) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101239497) (lf 7084360466799689891884) (lf 15101239497) (lf 15101239497)) (node (lf 2056419) (lf 103364830920736) (lf 2056419) (lf 2056419))) (node (node (lf 12684894357) (lf 16644137080) (lf 12684894357) (lf 12684894357)) (node (lf 137451571470490) (lf 138548666662936) (lf 137451571470490) (lf 137451571470490)) (node (lf 9371954918371161129118) (lf 9372026958916594040896) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224653533) (lf 2097280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 124255955353763) (lf 954855489308098600) (lf 124255955353763) (lf 124255955353763)) (node (lf 106115691323553) (lf 116561118134336) (lf 106115691323553) (lf 106115691323553)) (node (lf 130857387704486) (lf 140746616209416) (lf 130857387704486) (lf 130857387704486)) (lf 141304224751841))) (node (node (node (lf 900803497552822404) (lf 3375425) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884133) (lf 1135009370007896122) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890756686) (lf 8855220874082240544808) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140203773452495) (lf 90169885884436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429642887) (lf 3424633) (lf 14429642887) (lf 14429642887)) (node (lf 103916265447589) (lf 1026943873429831776) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376104027) (lf 9298113870836938735660) (lf 6376104027) (lf 6376104027)) (node (lf 16712114389) (lf 140748226822176) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022454287) (lf 900803497686532120) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107373) (lf 109962437656616) (lf 12685107373) (lf 12685107373)) (node (lf 12987084341976450596896) (lf 8855473100950141190230) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14093889002893577273406) (lf 8707709976285125509168) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 99517145063557) (lf 810742500255236140) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445602264933327044768) (lf 131955623329876) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778593321) (lf 6051225687487578062860) (lf 6778593321) (lf 6778593321)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 3260687) (lf 1138823) (lf 1138823)) (node (lf 15503515811) (lf 810743599766863918) (lf 15503515811) (lf 15503515811)) (node (lf 1486246157188972554) (lf 138554572243056) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 62129722662957) (lf 140746884644876) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9961448981879698046982) (lf 3293521) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 855780697969049742) (lf 1135014321366990912) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 8855401018067335692328) (lf 14430134419) (lf 14430134419)) (node (lf 7584194641) (lf 8707854076080038838292) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268876937) (lf 10604339230) (lf 10268876937) (lf 10268876937)) (node (lf 104465954029718) (lf 1144039662764933220) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218715) (lf 9150593962542034059310) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266875) (lf 120957285662756) (lf 8255266875) (lf 8255266875))) (node (node (lf 122608365592719) (lf 810734803673841694) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 136350985551916) (lf 4228341791) (lf 4228341791)) (node (lf 141302345375905) (lf 9372081028500401651824) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023808609) (lf 140751448047696) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2483134469) (lf 3178785) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 900818890849321012) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832771277) (lf 8855220865286147522584) (lf 14832771277) (lf 14832771277)) (node (lf 139104396091565) (lf 81373390077966) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161240211) (lf 3162463) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126824) (lf 1117002671837872200) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967038103) (lf 9298239969427482083368) (lf 14967038103) (lf 14967038103)) (node (lf 141303419117745) (lf 96767358402586) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 8043618172539877081226) (lf 14228217940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526425) (lf 1135043458626453624) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 9298167921729048674362) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68726792364093) (lf 1540156) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1297089473536073752) (lf 1144001176099864606) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 35738356162593) (lf 131953475846196) (lf 35738356162593) (lf 35738356162593)) (node (lf 129757741858980) (lf 84671522357256) (lf 129757741858980) (lf 129757741858980)) (lf 116061638510497148122693696))) (node (node (node (lf 10134610055) (lf 3506485) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 1144021519816441908) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989263) (lf 8855301933377975222302) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567834702) (lf 129751902421006) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822230218758660702340) (lf 3260781) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080969475564880044) (lf 1008923977362178134) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711852185) (lf 9297969755648862617644) (lf 16711852185) (lf 16711852185)) (node (lf 2007157) (lf 122056528871456) (lf 2007157) (lf 2007157))) (node (node (lf 14832607393) (lf 17046790270) (lf 14832607393) (lf 14832607393)) (node (lf 35738222026797) (lf 105563719991326) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 8412724213885960978504) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664395965) (lf 130855843250256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894308389) (lf 1008913530189774888) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171361) (lf 126456722931776) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040425) (lf 8117414143935113560072) (lf 6913040425) (lf 6913040425)) (lf 141304224555201))) (node (node (node (lf 900812294652502148) (lf 3547567) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062952877965025444) (lf 900827140743299136) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 132506252353743) (lf 7084387486198430908456) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017710) (lf 8191093040436098662420) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 31338296188949) (lf 3187075) (lf 31338296188949) (lf 31338296188949)) (node (lf 134702322458773) (lf 1080987068958376032) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255135771) (lf 9298167914032467279916) (lf 8255135771) (lf 8255135771)) (node (lf 16980549813) (lf 96768029491236) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165839) (lf 963877532842246168) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559221) (lf 126455112319016) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490653) (lf 9150666047623862812768) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887647) (lf 129754184122416) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229502117) (lf 878307491996762156) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912925769) (lf 139652339056726) (lf 6912925769) (lf 6912925769)) (node (lf 8120770601) (lf 9445426597056309575692) (lf 8120770601) (lf 8120770601)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 1026915282369413164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 13355992209000642732130) (lf 6936714439023520940044) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1171595) (lf 3342663) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 1008911878976176192) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966728) (lf 9150449844055423057960) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385))) (node (node (lf 10330428900450345582600) (lf 3539325) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1098981675319459988) (lf 1144037459983581280) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967070931) (lf 9298194935630231552044) (lf 14967070931) (lf 14967070931)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326811) (lf 1035911486507892760) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685058221) (lf 95669054717996) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 9372081019704308629600) (lf 141302345490641) (lf 141302345490641)) (node (lf 1153061709118554334) (lf 8781641067768174051376) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1335435) (lf 3277077) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 1008901983371526190) (lf 1384489) (lf 1384489)) (node (lf 1679499) (lf 8412426949922274918424) (lf 1679499) (lf 1679499)) (node (lf 13429788193594314407980) (lf 114358605185036) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 113811198828687) (lf 3539285) (lf 113811198828687) (lf 113811198828687)) (node (lf 1071961176664227982) (lf 963880280748900424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509879316) (lf 9298167911833444024360) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8657969201) (lf 90170288537626) (lf 8657969201) (lf 8657969201))) (node (node (lf 12416393353) (lf 13087637548) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 1135033559263707238) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218701) (lf 9297996781644673400884) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816747) (lf 8191345250811324891172) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 900806796221415454) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 125356003328046) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 5460875831733246869512) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590897) (lf 129757271130206) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 10000375941) (lf 10000375941)) (node (lf 828759099802173604) (lf 1008913530995081268) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15906480269) (lf 8486529178191163850776) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 87970459942926) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981044251920580612) (lf 3375457) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 132503030849709) (lf 963886877818667092) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150809) (lf 6641611587432091074604) (lf 14430150809) (lf 14430150809)) (node (lf 1153054011597390000) (lf 129752707727386) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10403094669) (lf 15033983072) (lf 10403094669) (lf 10403094669)) (node (lf 9150449853405299277976) (lf 92369177608216) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025097375) (lf 9150593972437638709312) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224768189) (lf 130854501072956) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123708011454623) (lf 810740301231980584) (lf 123708011454623) (lf 123708011454623)) (node (lf 35737953509409) (lf 123157785346106) (lf 35737953509409) (lf 35737953509409)) (node (lf 843875) (lf 90169080578056) (lf 843875) (lf 843875)) (lf 141304358969585))) (node (node (node (lf 9740061028098481635332) (lf 3506487) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915728511141) (lf 963877535123947578) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 6862963506918730334248) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 84672327663636) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671562903) (lf 3285391) (lf 10671562903) (lf 10671562903)) (node (lf 64325255864341) (lf 1080981567642140758) (lf 64325255864341) (lf 64325255864341)) (node (lf 1117015867253227720) (lf 8855301941074556616748) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389566565) (lf 8117360113933724549152) (lf 8389566565) (lf 8389566565))) (node (node (lf 846764701211852940) (lf 774702708119928856) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 35738221977645) (lf 136350046027806) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329633) (lf 9150611991234194735176) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872513899808129212) (lf 129757271130206) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044227608580) (lf 1080956278874701864) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197695665) (lf 123158724870216) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121016361) (lf 130851011411976) (lf 8121016361) (lf 8121016361)) (lf 9482770506747171700960)))) (node (node (node (node (lf 286727) (lf 3244301) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 1080958477897957420) (lf 6912548903) (lf 6912548903)) (node (lf 5436416009) (lf 138553766936676) (lf 5436416009) (lf 5436416009)) (node (lf 16040943843) (lf 103363488743436) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206988890263601156) (lf 3260747) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524477583) (lf 1035933476740448320) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069898670280) (lf 8265042157312772997160) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 103364025614356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954929289) (lf 3441023) (lf 88520954929289) (lf 88520954929289)) (node (lf 1396149973103722518) (lf 1080989264223535204) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16846119067) (lf 9372062976718496792620) (lf 16846119067) (lf 16846119067)) (node (lf 16712114361) (lf 7674638258362913259556) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606352326799) (lf 1116976279800709144) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697964) (lf 109962706092076) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821469) (lf 9298276031209849946212) (lf 17248821469) (lf 17248821469)) (node (lf 1148555359906676926) (lf 130854501072956) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597603) (lf 3490073) (lf 1597603) (lf 1597603)) (node (lf 31338833158153) (lf 1080971124630487086) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695883) (lf 8855193843688383250456) (lf 1695883) (lf 1695883)) (node (lf 139104396091627) (lf 130851279847436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927837191354310794) (lf 3490135) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 35737416622121) (lf 1026930675532202056) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 9150611973642008690728) (lf 16443482325) (lf 16443482325)) (node (lf 132507192107185) (lf 1261594) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404369013426501148682) (lf 13087703092) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8120639529) (lf 1117024658312331376) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 8265042163909842763828) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 103365904662576) (lf 16846119099) (lf 16846119099))) (node (node (lf 53328528793625) (lf 1008893187278503966) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 139649654702126) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 5682263782215928414216) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889525313) (lf 140753327095916) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1006706695) (lf 3440943) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802157192) (lf 1080962875944468532) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6376005711) (lf 7084306415907579953182) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 129751902421006) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 3539297) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766697) (lf 1035944471856726100) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711868617) (lf 8855220876281263800364) (lf 16711868617) (lf 16711868617)) (node (lf 2056437) (lf 8781650062872800903194) (lf 2056437) (lf 2056437))) (node (node (lf 14832328845) (lf 15436636262) (lf 14832328845) (lf 14832328845)) (node (lf 104466222637210) (lf 123155503644696) (lf 104466222637210) (lf 104466222637210)) (node (lf 9371954918371161194702) (lf 8855473088855513284672) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719085) (lf 1818718) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880453079192) (lf 878307491728326696) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228421268288241696) (lf 136351925076026) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 130857387704486) (lf 120955406614536) (lf 130857387704486) (lf 130857387704486)) (lf 141304358904001))) (node (node (node (lf 110511187370119) (lf 3522875) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812916909) (lf 1080966174479351866) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396716473473078771784) (lf 8486276985408123666472) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735759) (lf 6051252713483388846100) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429642899) (lf 3252619) (lf 14429642899) (lf 14429642899)) (node (lf 11363716799950966136852) (lf 1144031962425442390) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1117015867253129368) (lf 8265042159511796252716) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 7852433461) (lf 122056528871456) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282450497676) (lf 878304192119652376) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 11658900736126696718380) (lf 98967321215016) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 70925010214945) (lf 9150666034429723279432) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023726687) (lf 140753327095916) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125905692565667) (lf 1135014319756378152) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545776) (lf 136352864600136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584129065) (lf 9445732839631948070920) (lf 7584129065) (lf 7584129065)) (lf 9482770504547611443392)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 1135014320024813612) (lf 11342766215) (lf 11342766215)) (node (lf 876623) (lf 138553901154406) (lf 876623) (lf 876623)) (node (lf 68727060930667) (lf 122055186694156) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13758734477) (lf 3211601) (lf 13758734477) (lf 13758734477)) (node (lf 131403519221903) (lf 1116998270033264704) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 9150485872852442087464) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202545) (lf 129752305074196) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101715631349909) (lf 3309953) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 1135032459752079460) (lf 1564839) (lf 1564839)) (node (lf 1567305453124927572) (lf 8265006131814288850990) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 8523849851) (lf 8191201135623248773156) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 1144021517937393688) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 125355869110316) (lf 4362592287) (lf 4362592287)) (node (lf 17248821457) (lf 9372026979807314968678) (lf 17248821457) (lf 17248821457)) (node (lf 70927023841377) (lf 122059750096976) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1409359877) (lf 3244315) (lf 1409359877) (lf 1409359877)) (node (lf 89462576903014139050622984) (lf 837768496066019380) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1794187) (lf 8264916047727113371672) (lf 1794187) (lf 1794187)) (node (lf 139104127639725) (lf 9445723834631716569100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 1080973871060746312) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 9150620980841263448104) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 129752707727386) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698143899) (lf 13087801408) (lf 14698143899) (lf 14698143899)) (node (lf 12416622745) (lf 1144046256076603504) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 8855473082258443518004) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 129754184122416) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625756967207516225560) (lf 1116979578335592478) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325167) (lf 123157382692916) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 8117233999950018412552) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926620958785) (lf 8781650099156684619868) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 1135006071473012788) (lf 59926672416805) (lf 59926672416805)) (node (lf 909391) (lf 7084333437505344225310) (lf 909391) (lf 909391)) (node (lf 69826572574767) (lf 114358739402766) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190661) (lf 3539307) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446912544936) (lf 1135023663659057236) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950549) (lf 7822230229749414133804) (lf 16711950549) (lf 16711950549)) (node (lf 2056403) (lf 1310752) (lf 2056403) (lf 2056403))) (node (node (lf 14832378005) (lf 16644595832) (lf 14832378005) (lf 14832378005)) (node (lf 137451705688218) (lf 139648178307096) (lf 137451705688218) (lf 137451705688218)) (node (lf 9371954918370892693662) (lf 9298276011418640646208) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224653501) (lf 120960238452816) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 954870334661230632) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 117660629778496) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584145509) (lf 96766150443016) (lf 7584145509) (lf 7584145509)) (lf 141304224751809))) (node (node (node (lf 900812293645844612) (lf 3408193) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739076749) (lf 1144016569262653498) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756680) (lf 7084360464600666636328) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773452463) (lf 6936714443421567451156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 1035951068926492768) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869907) (lf 8412724198492798189612) (lf 6241869907) (lf 6241869907)) (node (lf 16712114357) (lf 8191345248612301635616) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165851) (lf 900827138058944536) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021037) (lf 116559507521576) (lf 139100906021037) (lf 139100906021037)) (node (lf 12987084341976316379168) (lf 8855464099248444571744) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 14093889002892771967038) (lf 114361021104176) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 125906229469349) (lf 878300894926897196) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602263833815416992) (lf 138552693194836) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121098313) (lf 84671790792716) (lf 8121098313) (lf 8121098313)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 878307492130979886) (lf 11745419399) (lf 11745419399)) (node (lf 1695949) (lf 139654083887216) (lf 1695949) (lf 1695949)) (node (lf 68727060930605) (lf 96766418878476) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593097067773902854) (lf 3342673) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1071961176731410598) (lf 1144019867797536832) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698569875) (lf 8412724196293774934056) (lf 14698569875) (lf 14698569875)) (node (lf 7584194609) (lf 8781641052375011262484) (lf 7584194609) (lf 7584194609))) (node (node (lf 12416393365) (lf 13087522846) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 1080990363735162982) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 9371954891426951331886) (lf 15101305051) (lf 15101305051)) (node (lf 17114833147) (lf 122056797306916) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 878300893987373086) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 138550008840236) (lf 8523341883) (lf 8523341883)) (node (lf 9445746397716005126304) (lf 9372081032898448162936) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70927023808577) (lf 122060555403356) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2483200005) (lf 3211553) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222821) (lf 900827139937992756) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906513101) (lf 9150368770466037219352) (lf 15906513101) (lf 15906513101)) (node (lf 139104127590605) (lf 8781316789903305113614) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 945840594210685075) (lf 3211615) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11216124835161333678124) (lf 1135017066589290568) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122060220809366) (lf 9372026945722454507560) (lf 122060220809366) (lf 122060220809366)) (node (lf 1153054011731837136) (lf 8191147086930162090010) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10805797013) (lf 14228676692) (lf 10805797013) (lf 10805797013)) (node (lf 16711688377) (lf 1144050654123114616) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 8265042170506912530496) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658419772) (lf 114361826410556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805829785) (lf 1144021518340046878) (lf 10805829785) (lf 10805829785)) (node (lf 70922862583841) (lf 136351522422836) (lf 70922862583841) (lf 70922862583841)) (node (lf 134155788370084) (lf 8117261021547782684680) (lf 134155788370084) (lf 134155788370084)) (lf 141304359002361))) (node (node (node (lf 11208351879) (lf 3522869) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 864793392365174842) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731087) (lf 8412724190796216795166) (lf 7449731087) (lf 7449731087)) (node (lf 110620845065368920025317422) (lf 130851414065166) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080579607) (lf 3309933) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564880040) (lf 1026938372113596502) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711950537) (lf 7084387488397454164012) (lf 16711950537) (lf 16711950537)) (node (lf 8389599349) (lf 129753110380576) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684796045) (lf 17047249022) (lf 12684796045) (lf 12684796045)) (node (lf 68723839311931) (lf 117658348077086) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 8486511190180933402696) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104127525053) (lf 122060555403356) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894341157) (lf 1026913083346157608) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557105825) (lf 131954281152576) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121098343) (lf 114358336749576) (lf 8121098343) (lf 8121098343)) (lf 141303956250849))) (node (node (node (lf 106507) (lf 3162439) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 954868683447631936) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556937) (lf 7379562412976084877352) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855513644349823500462) (lf 96766955749396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330320810210796666888) (lf 3219847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 846777897163456660) (lf 1117015862219309152) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967087323) (lf 9371954890327439704108) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 103365099356196) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 1008889888743620632) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 131952670539816) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212065) (lf 9298240000213807661152) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358887615) (lf 130853695766576) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229436549) (lf 900827139401121836) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229559387799624) (lf 126458870415456) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 13282160192310947151912) (lf 87970325725196) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3178761))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1026927928967725100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 663625) (lf 126459138850916) (lf 663625) (lf 663625)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 3162443) (lf 1269899) (lf 1269899)) (node (lf 61026184060943) (lf 1008913531800387648) (lf 61026184060943) (lf 61026184060943)) (node (lf 1008921229322191048) (lf 9298023796645367906344) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7584211053) (lf 130851816718356) (lf 7584211053) (lf 7584211053))) (node (node (lf 88520954929301) (lf 3359103) (lf 88520954929301) (lf 88520954929301)) (node (lf 516153) (lf 1144037463741677664) (lf 516153) (lf 516153)) (node (lf 16846151899) (lf 9150666019036560490540) (lf 16846151899) (lf 16846151899)) (node (lf 8658034745) (lf 140748495257636) (lf 8658034745) (lf 8658034745))) (node (node (lf 88521357582479) (lf 1035935126880305176) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 98967589650476) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025113761) (lf 8855473108646722584676) (lf 123710025113761) (lf 123710025113761)) (node (lf 1153061709118554302) (lf 8781650074967428808752) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597579) (lf 3375385) (lf 1597579) (lf 1597579)) (node (lf 2751782921) (lf 1008913530592428078) (lf 2751782921) (lf 2751782921)) (node (lf 1695939) (lf 6346436649659320827928) (lf 1695939) (lf 1695939)) (node (lf 13429788191944845590572) (lf 120955675049996) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 783713206178758790) (lf 3359063) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1450033) (lf 1008916274136809483) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304852) (lf 9371954888128416448552) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7583965233) (lf 90170288537626) (lf 7583965233) (lf 7583965233))) (node (node (lf 6789122479188201341064) (lf 11678081070) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 1135033563021803622) (lf 4362543145) (lf 4362543145)) (node (lf 16980386013) (lf 8265006135112823734324) (lf 16980386013) (lf 16980386013)) (node (lf 17114816731) (lf 8781641061171104284708) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140077751713934) (lf 954849991749959710) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 126455514972206) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 78074452492296) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590881) (lf 130856782774366) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 792726454291169416) (lf 1026919680415924276) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062970472298815628) (lf 8855464059666025971736) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9298240007368015970476) (lf 90169483231246) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 83418980840614172431630340) (lf 3440993) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783081) (lf 1008922874092453972) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255881) (lf 6862972516317008347180) (lf 15101255881) (lf 15101255881)) (node (lf 1007733) (lf 130852219371546) (lf 1007733) (lf 1007733))) (node (node (lf 12684845205) (lf 15301959780) (lf 12684845205) (lf 12684845205)) (node (lf 1414197357364871227) (lf 94568200896536) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 140202833862815) (lf 9298167925027583557696) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 140750105870396) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12953329817) (lf 878300894658461736) (lf 12953329817) (lf 12953329817)) (node (lf 70922862469153) (lf 125356808634426) (lf 70922862469153) (lf 70922862469153)) (node (lf 909415) (lf 8117306057544056471560) (lf 909415) (lf 909415)) (lf 141304358969569))) (node (node (node (lf 9740205143286557491204) (lf 3522871) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 1008908580441292858) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972559) (lf 7084324435803647606824) (lf 14966972559) (lf 14966972559)) (node (lf 132507192090799) (lf 84672327663636) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268893319) (lf 3309935) (lf 10268893319) (lf 10268893319)) (node (lf 33538661720085) (lf 1080981571400237142) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008923978503880856) (lf 9150449846254446313516) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389566549) (lf 103364830920736) (lf 8389566549) (lf 8389566549))) (node (node (lf 990879889287708812) (lf 878297595049787416) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 68723839311925) (lf 139648580960286) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313297) (lf 8855473093253559795784) (lf 70925010313297) (lf 70925010313297)) (node (lf 9335178535360133824700) (lf 130856782774366) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 95119098552483) (lf 1080971124227833896) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197695649) (lf 125357748158536) (lf 141300197695649) (lf 141300197695649)) (node (lf 6912811049) (lf 140746616209416) (lf 6912811049) (lf 6912811049)) (lf 9482770506747171700928)))) (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 1080971124496269356) (lf 6912598055) (lf 6912598055)) (node (lf 14027399305) (lf 139653278580836) (lf 14027399305) (lf 14027399305)) (node (lf 16846282987) (lf 1146892) (lf 16846282987) (lf 16846282987))) (node (node (lf 147337511018506) (lf 3293515) (lf 147337511018506) (lf 147337511018506)) (node (lf 131403519221927) (lf 1035935129564659776) (lf 131403519221927) (lf 131403519221927)) (node (lf 1080987069898653896) (lf 8412616109902717845544) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8657969263) (lf 114359142055956) (lf 8657969263) (lf 8657969263))) (node (node (lf 10805780631) (lf 3506559) (lf 10805780631) (lf 10805780631)) (node (lf 1564857) (lf 1080989267981631588) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 9372080991117006307372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018041) (lf 8707655926492527198244) (lf 17249018041) (lf 17249018041))) (node (node (lf 122608365609119) (lf 1116999920173121560) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 9372063007504822370404) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 140750105870396) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1116999921649516590) (lf 3825541157) (lf 3825541157)) (node (lf 1794243) (lf 9371702677753190219800) (lf 1794243) (lf 1794243)) (node (lf 132507057873069) (lf 140746884644876) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600842271574514024582) (lf 3539287) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62125695688745) (lf 1026930679290298440) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832803989) (lf 9298185926231953539112) (lf 14832803989) (lf 14832803989)) (node (lf 141303419363537) (lf 114359544709146) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10404369013426299748362) (lf 12483387450) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8120639513) (lf 1117024662070427760) (lf 8120639513) (lf 8120639513)) (node (lf 53332690034775) (lf 8855446060660679245876) (lf 53332690034775) (lf 53332690034775)) (node (lf 9372081034554964132026) (lf 1441840) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293663) (lf 1008913529518686238) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 102266661453876) (lf 12819325087) (lf 12819325087)) (node (lf 7315693605) (lf 6051198663690790535176) (lf 7315693605) (lf 7315693605)) (node (lf 70926889394241) (lf 140753461313646) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 73735) (lf 3178801) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1080971125033140276) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 7379454321087469649950) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574827) (lf 96766553096206) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268876933) (lf 3539301) (lf 10268876933) (lf 10268876933)) (node (lf 132503030833321) (lf 1080980468130512980) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430052505) (lf 9150368781461153497132) (lf 14430052505) (lf 14430052505)) (node (lf 2007267) (lf 90170691190816) (lf 2007267) (lf 2007267))) (node (node (lf 14832607387) (lf 16107266160) (lf 14832607387) (lf 14832607387)) (node (lf 137451705696443) (lf 131951596797976) (lf 137451705696443) (lf 137451705696443)) (node (lf 8265145767599913156766) (lf 9150666030031676768320) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224719069) (lf 1933420) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11208532131) (lf 900812293779554344) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 138550948364346) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15503999142) (lf 129751499767816) (lf 15503999142) (lf 15503999142)) (lf 141304358772929))) (node (node (node (lf 110512261243017) (lf 3326269) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577741) (lf 1116994971498381370) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791076936) (lf 8855211866882985787432) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735727) (lf 87970862596116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546503) (lf 3375481) (lf 10671546503) (lf 10671546503)) (node (lf 11363716797751741415444) (lf 1144031966183538774) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1117015867118911640) (lf 8855337969871575646252) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980582645) (lf 129753110380576) (lf 16980582645) (lf 16980582645))) (node (node (lf 990895282853150860) (lf 864774700667502616) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953559227) (lf 102265856147496) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450695248) (lf 9372026963314640552008) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 14093889002893577404510) (lf 140753461313646) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 99517413531813) (lf 1144006673658003496) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933595545760) (lf 138551887888456) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121000009) (lf 78074720927756) (lf 8121000009) (lf 8121000009)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 1144008872681259052) (lf 15503532199) (lf 15503532199)) (node (lf 647179) (lf 139653412798566) (lf 647179) (lf 647179)) (node (lf 68726792478765) (lf 129751768203276) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891447050372) (lf 3244369) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 1116999922857476160) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 9371846801737359360040) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 130851816718356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780629) (lf 10201686040) (lf 10805780629) (lf 10805780629)) (node (lf 1564823) (lf 1135032463510175844) (lf 1564823) (lf 1564823)) (node (lf 1567320846489067610) (lf 8486511175887282241582) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8389615675) (lf 8707709969688055742500) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218076303) (lf 756691608145297438) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 126455380754476) (lf 8523358271) (lf 8523358271)) (node (lf 15101206689) (lf 9298276037806919712880) (lf 15101206689) (lf 15101206689)) (node (lf 70927023841345) (lf 129756331606096) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483101701) (lf 3277083) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 864790093830291508) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925259) (lf 8855211858086892765208) (lf 1925259) (lf 1925259)) (node (lf 139104396091621) (lf 8781650055176219508748) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3293533) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 1080973874818842696) (lf 62126769446953) (lf 62126769446953)) (node (lf 1540282755446358038) (lf 9371981909726180720680) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 141303419347121) (lf 130852219371546) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550627475) (lf 13422911560) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 1144046259834699888) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 8265006138411358617658) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 130853695766576) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1297089473536073758) (lf 1116999920575774750) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 17114325151) (lf 125356405981236) (lf 17114325151) (lf 17114325151)) (node (lf 134156258156770) (lf 8191020976244990836744) (lf 134156258156770) (lf 134156258156770)) (node (lf 70926084087873) (lf 9445804943405474496604) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 1135014320561684532) (lf 33538393350157) (lf 33538393350157)) (node (lf 647183) (lf 8264925058224903012382) (lf 647183) (lf 647183)) (node (lf 69826438324271) (lf 120955809267726) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136316053) (lf 3178861) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497320616) (lf 1144030862913814612) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711852233) (lf 8264952087519248678956) (lf 16711852233) (lf 16711852233)) (node (lf 1859795) (lf 114359947362336) (lf 1859795) (lf 1859795))) (node (node (lf 12684894349) (lf 16912572540) (lf 12684894349) (lf 12684894349)) (node (lf 1548349) (lf 92369580261406) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 9372062987713613070400) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527069) (lf 122059750096976) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29140078370853) (lf 963877533915988008) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744801) (lf 123158187999296) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121016421) (lf 8117360100739585015816) (lf 8121016421) (lf 8121016421)) (lf 141304224686305))) (node (node (node (lf 7379454317793297612932) (lf 3440961) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884109) (lf 1144021520219095098) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085573321) (lf 8486313014205142695976) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773255855) (lf 90169885884436) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 1035951072684589152) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869851) (lf 8486511174787770613804) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 8781641058972081029152) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022421519) (lf 954846693215076376) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091067) (lf 123156577386536) (lf 16980091067) (lf 16980091067)) (node (lf 15101321437) (lf 9150612004428334268512) (lf 15101321437) (lf 15101321437)) (node (lf 14093884496544365527102) (lf 120958090969136) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905424130181) (lf 878304193461829676) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 139652204838996) (lf 1728707) (lf 1728707)) (node (lf 8121098281) (lf 8191048000041778364428) (lf 8121098281) (lf 8121098281)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 900815592314437678) (lf 15503581351) (lf 15503581351)) (node (lf 1679555) (lf 138555109113976) (lf 1679555) (lf 1679555)) (node (lf 68726792429613) (lf 8707655913298387664908) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961593105863866925062) (lf 3375445) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1071953480082833550) (lf 1144021520621748288) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8043744303020015894674) (lf 8486511172588747358248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084186161) (lf 9445732846229017837588) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715631349897) (lf 11275427880) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 1080990367493259366) (lf 4362543157) (lf 4362543157)) (node (lf 16980353243) (lf 9150666020136072118318) (lf 16980353243) (lf 16980353243)) (node (lf 16980599019) (lf 129753378816036) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 878304192522305566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 139649520484396) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 76974940848136) (lf 6913040483) (lf 6913040483)) (node (lf 70927023743073) (lf 129757136912476) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9463472261) (lf 3277089) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 963869285632622644) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432077) (lf 9371729699350954491928) (lf 14027432077) (lf 14027432077)) (node (lf 139104127590573) (lf 84671925010446) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333661736) (lf 1135017070347386952) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101255893) (lf 9298275998224501112872) (lf 15101255893) (lf 15101255893)) (node (lf 1153054011731837104) (lf 103364428267546) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805797005) (lf 14362435670) (lf 10805797005) (lf 10805797005)) (node (lf 12416524441) (lf 1144050657881211000) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195679) (lf 9150485886046581620800) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852675792889672658288700) (lf 120958896275516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12953329823) (lf 774711504212951080) (lf 12953329823) (lf 12953329823)) (node (lf 35738221944865) (lf 138550545711156) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099008066820260004) (lf 87970057289736) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304359002353))) (node (node (node (lf 747680011046158471) (lf 3359031) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 59927477723173) (lf 900822189384204346) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966989007) (lf 8855446048566051340318) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332567638062) (lf 140747018862606) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5838675991) (lf 3342701) (lf 5838675991) (lf 5838675991)) (node (lf 1080969475564863656) (lf 1026938375871692886) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101141145) (lf 8855274919476792344620) (lf 15101141145) (lf 15101141145)) (node (lf 8121131109) (lf 130852622024736) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832279693) (lf 878288798956634136) (lf 14832279693) (lf 14832279693)) (node (lf 33539064504365) (lf 123155906297886) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051105) (lf 8855446071655795523656) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131228) (lf 129757136912476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88253503491431971867082756) (lf 1026927928699289640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197728433) (lf 136352327729216) (lf 141300197728433) (lf 141300197728433)) (node (lf 7584145481) (lf 120955406614536) (lf 7584145481) (lf 7584145481)) (lf 141303956250817))) (node (node (node (lf 122891) (lf 3211591) (lf 122891) (lf 122891)) (node (lf 1062952877965025420) (lf 954870336271843392) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 132505178579145) (lf 8265006128515753967656) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762365821102) (lf 103364025614356) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428900450345598996) (lf 3375485) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098981675520925860) (lf 1117015865977405536) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853203) (lf 8855464070661142249516) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 1343524) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550765582) (lf 1008913529116033048) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953559213) (lf 136350717116456) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 9372026976508780085344) (lf 15101321425) (lf 15101321425)) (node (lf 141304358756543) (lf 140749300564016) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6641602578041397330052) (lf 963877534184423468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1468220762757857286) (lf 131956428636256) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 13282196226605658472488) (lf 87970325725196) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3211529))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 1035922481624170540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416009) (lf 131956697071716) (lf 5436416009) (lf 5436416009)) (node (lf 15906726115) (lf 8707601870102859120652) (lf 15906726115) (lf 15906726115))) (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002214) (lf 1026926277485690944) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1080978823360118984) (lf 9371810772940340330536) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084202605) (lf 140747421515796) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (node (lf 466967) (lf 1035953267949748324) (lf 466967) (lf 466967)) (node (lf 14967070875) (lf 9298239971626505338924) (lf 14967070875) (lf 14967070875)) (node (lf 1693423836756607032) (lf 6936768495413189017636) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 122606352326807) (lf 1080947482781679640) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091061) (lf 102266124582956) (lf 16980091061) (lf 16980091061)) (node (lf 141302345490593) (lf 9150621013826612281444) (lf 141302345490593) (lf 141302345490593)) (node (lf 1153061709118423230) (lf 120958896275516) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1035923581135798318) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794255) (lf 8412471985918548705304) (lf 1794255) (lf 1794255)) (node (lf 13429788193594314358828) (lf 122055186694156) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 927828394254614662) (lf 3408215) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 26941189365801) (lf 1008916277022687304) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804051) (lf 8486529186987256873000) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363565) (lf 96767358402586) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269787) (lf 13087653934) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 1144040758518464614) (lf 4362543129) (lf 4362543129)) (node (lf 16980353237) (lf 8412580087702768582708) (lf 16980353237) (lf 16980353237)) (node (lf 17114816699) (lf 9445723847825856102436) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 963857191004717086) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 131953073193006) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 78074452492296) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590849) (lf 140752387571806) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074183301) (lf 3506473) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 1026927929504596020) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 8855473066865280729112) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 1163278) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268876947) (lf 3490145) (lf 10268876947) (lf 10268876947)) (node (lf 132503030849705) (lf 1026937272601968724) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950551) (lf 7084333445201925619756) (lf 16711950551) (lf 16711950551)) (node (lf 1007699) (lf 140747824168986) (lf 1007699) (lf 1007699))) (node (node (lf 14832328853) (lf 15302418532) (lf 14832328853) (lf 14832328853)) (node (lf 11585104751533025091610) (lf 98966247473176) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699612319) (lf 9371954901322555981888) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067180221) (lf 1704016) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15100813465) (lf 837761898996252712) (lf 15100813465) (lf 15100813465)) (node (lf 96716463925156082222497824) (lf 126456320278586) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 843815) (lf 1114120) (lf 843815) (lf 843815)) (lf 141304358969537))) (node (node (node (lf 9740205152082650513412) (lf 3359035) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577765) (lf 1008913531397734458) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714383) (lf 8264916056523206393896) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 8707556838504631844884) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429659287) (lf 3342703) (lf 14429659287) (lf 14429659287)) (node (lf 11363464596172608667668) (lf 1117010368419266646) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1117015867253227672) (lf 9298023798844391161900) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389566517) (lf 114359947362336) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853200020) (lf 810731505138958360) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 68723839311917) (lf 94569274638376) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555735073) (lf 9150620998433449492552) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872510601273245884) (lf 140752387571806) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517145063587) (lf 1116999921246863400) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197630113) (lf 126457259802696) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121098341) (lf 8781641045777941495816) (lf 8121098341) (lf 8121098341)) (lf 9482770506747171569856)))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 1116987274916986924) (lf 11342766243) (lf 11342766243)) (node (lf 13960290440) (lf 131956831289446) (lf 13960290440) (lf 13960290440)) (node (lf 1126030764565946594) (lf 114358605185036) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1206988890263601156) (lf 3342667) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015240155279) (lf 1080969473014235200) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 8486403086197690269736) (lf 5839167571) (lf 5839167571)) (node (lf 7584211025) (lf 120956211920916) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268893321) (lf 3211649) (lf 10268893321) (lf 10268893321)) (node (lf 1515687) (lf 1117018061242564708) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 8264952088618760306734) (lf 1810525) (lf 1810525)) (node (lf 140754200461496) (lf 103365099356196) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 87421577519247) (lf 1134990678310223896) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 117659287601196) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474257) (lf 9372081021903331885156) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841401) (lf 8781641074365243818044) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 2751766537) (lf 1135002772938129454) (lf 2751766537) (lf 2751766537)) (node (lf 1925315) (lf 6420241640352802766872) (lf 1925315) (lf 1925315)) (node (lf 139104127639781) (lf 8191345237617185357836) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 1035937874786959432) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443416725) (lf 9371972902526925963304) (lf 16443416725) (lf 16443416725)) (node (lf 141303419363505) (lf 120956614574106) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671579283) (lf 13087752250) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 1135039056821846128) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 9298167918430513791028) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 120958090969136) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293657) (lf 1035914785042776094) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 105565196386356) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382426148) (lf 81372987424776) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926621089889) (lf 8781641085360360095824) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350181) (lf 1116991672963498036) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465167) (lf 8855193846986918133790) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574823) (lf 8191147080333092323342) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12147957909) (lf 3309929) (lf 12147957909) (lf 12147957909)) (node (lf 132504104607917) (lf 1080980471888609364) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868569) (lf 6862999537914772619308) (lf 16711868569) (lf 16711868569)) (node (lf 2007251) (lf 90170691190816) (lf 2007251) (lf 2007251))) (node (node (lf 10805747853) (lf 16107724912) (lf 10805747853) (lf 10805747853)) (node (lf 1126004373065261210) (lf 136349643374616) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9371954918371161194654) (lf 9298239982621621616704) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719037) (lf 1949806) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15235063971) (lf 900827139132686376) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421873) (lf 109964048269376) (lf 106115691421873) (lf 106115691421873)) (node (lf 15973802150) (lf 130851011411976) (lf 15973802150) (lf 15973802150)) (lf 141304224751857))) (node (node (node (lf 756688309476966532) (lf 3350935) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915460010125) (lf 1116999922454822970) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271052884099144) (lf 8264925063722461151272) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140203773485231) (lf 87970862596116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 3408249) (lf 14429708439) (lf 14429708439)) (node (lf 11363716799950764670996) (lf 1026943869671735392) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1794139) (lf 8265096202707324796972) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 130852622024736) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 878307490654584856) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 105564391079976) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450695200) (lf 9298276015816687157320) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14093889002893577404478) (lf 103365904662576) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 125905692598437) (lf 1144021519011135528) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595480224) (lf 139651399532616) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8120999977) (lf 81373255860236) (lf 8120999977) (lf 8120999977)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 1144021519279570988) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 136355548954736) (lf 876635) (lf 876635)) (node (lf 68727060930661) (lf 130851279847436) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3260753) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1135012668542779456) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 8486466136592473571368) (lf 14698602707) (lf 14698602707)) (node (lf 8657969261) (lf 140747421515796) (lf 8657969261) (lf 8657969261))) (node (node (lf 101715094446217) (lf 13087473688) (lf 101715094446217) (lf 101715094446217)) (node (lf 1368215) (lf 1144039659006836836) (lf 1368215) (lf 1368215)) (node (lf 1567320846287716436) (lf 8855446057362144362542) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8523833403) (lf 114360215797796) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218043535) (lf 878297595452440606) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 131952938975276) (lf 4228341807) (lf 4228341807)) (node (lf 17248821409) (lf 9372063014101892137072) (lf 17248821409) (lf 17248821409)) (node (lf 70927023808625) (lf 130855843250256) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 878307492533633076) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478226382986) (lf 6641611576436974796824) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507057823917) (lf 9445804899425009385484) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 3342685) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191848) (lf 1117002668079775816) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14967038163) (lf 9150666016837537234984) (lf 14967038163) (lf 14967038163)) (node (lf 132507057660081) (lf 140747824168986) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111123) (lf 13423370312) (lf 14698111123) (lf 14698111123)) (node (lf 12953526441) (lf 1135043454868357240) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 9298023806540972556346) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889361469) (lf 140749300564016) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756967207516225560) (lf 1134993976845107230) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 126455917625396) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 6493947543058389352456) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 116061638510497148659695712))) (node (node (node (lf 11208302727) (lf 3424565) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 1144013270727770164) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449862223) (lf 8855220868584682405918) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 122055320911886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295670933) (lf 3195245) (lf 14295670933) (lf 14295670933)) (node (lf 1080961229026328744) (lf 1008923973604081750) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295834777) (lf 8855247897879028072492) (lf 14295834777) (lf 14295834777)) (node (lf 137455329886418) (lf 120957017227296) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 14832377997) (lf 16913031292) (lf 14832377997) (lf 14832377997)) (node (lf 35738222026805) (lf 95668115193886) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 9372081002112122585152) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 129756331606096) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528357437477) (lf 1008898684836642856) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557171377) (lf 125357211287616) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040457) (lf 103363220307976) (lf 6913040457) (lf 6913040457)) (lf 141304224686273))) (node (node (node (lf 900812294652502150) (lf 3522881) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 846773498580074636) (lf 900825487919087680) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 132505178595529) (lf 8855247895680004816936) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 8117306064141126238228) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 18143619751945) (lf 3539321) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702859460773) (lf 1080987065200279648) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087579) (lf 8855446056262632734764) (lf 6376087579) (lf 6376087579)) (node (lf 16980549845) (lf 8781650066171335786528) (lf 16980549845) (lf 16980549845))) (node (node (lf 34636831121423) (lf 963853892469833752) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557138605) (lf 125355600674856) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212113) (lf 8855473106447699329120) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358985951) (lf 122057602613296) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 99517413499013) (lf 864785695783780396) (lf 99517413499013) (lf 99517413499013)) (node (lf 1859779) (lf 123159664394326) (lf 1859779) (lf 1859779)) (node (lf 7583899689) (lf 8781343810401557757964) (lf 7583899689) (lf 7583899689)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 954858787842981934) (lf 15503515783) (lf 15503515783)) (node (lf 1794253) (lf 139654620758136) (lf 1794253) (lf 1794253)) (node (lf 13429788193594314408036) (lf 103363488743436) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593105864873598986) (lf 3391829) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071961176731410574) (lf 954873081494143048) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 8855446054063609479208) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 87971265249306) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10805780617) (lf 13087604776) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 1117019160754192486) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 7084387492795500675124) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 130852890460196) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104918) (lf 864777999202385950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 105564793733166) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 76974940848136) (lf 15504023779) (lf 15504023779)) (node (lf 70927023743041) (lf 130856648556636) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10000343173) (lf 3326241) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 963877534721294388) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 8264952076524132401176) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 6493947546356924235790) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 1144024265844047944) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150857) (lf 9372062974519473537064) (lf 14430150857) (lf 14430150857)) (node (lf 1085498367919390896) (lf 120956614574106) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12684894363) (lf 14362894422) (lf 12684894363) (lf 12684894363)) (node (lf 16711622825) (lf 1144052853146370172) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 9298059838636526469184) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768237) (lf 122058407919676) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15100813471) (lf 878296496611885096) (lf 15100813471) (lf 15100813471)) (node (lf 70922862567473) (lf 139650057355316) (lf 70922862567473) (lf 70922862567473)) (node (lf 134156258156708) (lf 90169080578056) (lf 134156258156708) (lf 134156258156708)) (lf 141304359002337))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 954865384912748602) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730831) (lf 6420241649148895789096) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332299202606) (lf 8781650056275731136526) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5838725143) (lf 3162479) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 1035945571368353878) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 9297996777246626889772) (lf 16711950489) (lf 16711950489)) (node (lf 8121131093) (lf 140748226822176) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607381) (lf 756688309610414104) (lf 14832607381) (lf 14832607381)) (node (lf 68723570860085) (lf 125354929586206) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 8486529204579442917448) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345131196) (lf 130856648556636) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414894044227608610) (lf 1035920282600914984) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728417) (lf 138551351017536) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584145449) (lf 122054918258696) (lf 7584145449) (lf 7584145449)) (lf 141303956119745))) (node (node (node (lf 221195) (lf 3227975) (lf 221195) (lf 221195)) (node (lf 1062952877763625100) (lf 963875882702389312) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 132506252353741) (lf 8486367057400671240232) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762097385646) (lf 1212436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10330428896601853558792) (lf 3391869) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098981675520925844) (lf 1135030260728823904) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16846135515) (lf 9298185928430976794668) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 114360215797796) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615247) (lf 1026904287253135384) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 138549740404776) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821471) (lf 9298276029010826690656) (lf 17248821471) (lf 17248821471)) (node (lf 140204578824415) (lf 8781587024572645507120) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8412526040113757855906) (lf 1008900883859898412) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1468229558850879494) (lf 136354475212896) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 1925227) (lf 8781370831999322030092) (lf 1925227) (lf 1925227)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p33511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcec188830d010a020c51989a3146a259c3d080db14ae40c44cc49a38022008438783350682036419d89a314f625b453b89af817e41524d1c01100421c3c19a834101b20c44186808501061ed43d089af01b6268c4d2903115a926be1a090570bca25c24d1c0db017e268c82a8abe93471c6c3c287870a92268c4d885e50cce26ba519c021002203642198423010a020c816852901b61fcc51180bf14662a5c4db87a1034a152459f4a338f5a14445198a7694472b4c3d68a7a8fe7294c3d68a34853f247437786f3053e28f452284cb0be228e214fc0230de6004437782030de21bb448e84330846008400c87f30996131c26780750a52036414f8a2315b72b1c2f88a9e9447288c0ec897f16262aac05f8511146701846d94a23944625fc2f88970944702fc73b8dad0a22018455d4a2193221e4c4c74a19804600643c287870cda199c25c90348fe71bbc37686cb123a2b6c57487f315ae1eb43d4879314fe2b8c57583a90bb21e143338ade8fe71bbc56d81d90de22b0c01186f30022080c010801909be136c06c897700ea2a8c05f80611b5916fe48e830d06360cec1a08a190b7e135426084d3154629fc4bb8a6115ae01841c783570f6a1eb43d081af15c62ba457581010e3620a43c287f30cda21d44baca23144116fe48e8a1906820cec18d830d010a16fc4ba8ac314f6132c2638a9f158a01843da87ad0f4206bc5668ad315aa040438d882906a61e143f98a5f0cda21d41c78357143e288e15583c694330cd41a0833b06360c340428967146a28f426584c71472290403087b50f5a1e840d78a4b14a6295c080871b104a0d4c3c287f9146619b442e838f1432258e104830a8b7f0cec187830d123a020c4b18a2314fe29842df820914420a8c334867315c61e7c5754a23923a258c00883350e160cec01184cb144629dc2fb85f1151e2a1c2cf90598b7616d431b81fc944724744b1830f1446414e36885cc9b571eb43d0882b0e422cfa4b1c9630042004419a834101b20c4418680850106414c0d28daa94470c340428353098e24744b19057017e1bac18d830f010641644158b0314ca1e7c2df8af70412288c33482a290571e840d78a7301fa0d5c41582eb0fea216282cc30d010a0d4c00880190682132c03a84c7066a1c2c48e80230f0a1e1c3338673096e1b5c2cf8203053e1ed45358a29041216fa82bc34106760c344b6898312ee131c828c97b205a1ed43d0898713221c6c333878492c7082c4b185bf20a22986186808514c20d4c393872115d61e545744dab803200444c18adf135e02fc2658075155e01846d550538042004419a834101b20064829898315be02fc2658075155e41560308db0a0a7082c4b185bf20a20c441868433085602140418a6106a61c9c2a585550b02066a828c30d010a132c26385e5154e29743d083530e4e2afa4b1c33b14fe132c2f28a768b7f1bac1a0870b06760c6c1c78357061621743fc885305d60ba405f81d303aa07644bb896312fe131c816863d0b7d413e10e86690b9d413641488f310e9412e376870ea0930ea438d9047a0821e1a822c38102d1410e01080190972061c0795041886610ac0428083004a008c00c80110a9a03840e0819aa07f1bf41804db5810a0204010801106f203640b24dab810a020c6d18db502f636aa81ec4df12a10a7e4bd8aef14822a9c0ec829ea077066c2a650398e361d741358760a06f2a4c3da8afaa06b088418c50338fea20aa818c5490349280e39386d693e327c40eb81d5148927c650181d913e140be54381d713ed40b64bd898f0f5a25b2815cf790e663dd2814c11900e93be677c8f3304be3822813c2611e5540961cb87150689408e48388a4a0431c6c3c2429f80c2370a14ec29d06260a7a80fc1cd0441208e47188228ecf1d9c3658762a03b1c841a8501b8dea1d9436885b6a0331bdc3b24fe39fc621c22dcc2190b4a172a1f9c5b90d9a16fa1f7c3f3061a0fba641cc8718fa1e646415017861a0c4c12350159a9a36543ca8d96a0271bec2da50118f9a403e1d48786a01b0cf412448cf808a3f3a1e9c3e307a60c623f7c7ef119d402e04082730886011404a5009866e0924803c31307d50a26144830b109623cc430500596762bec3d08a92a0070cdc19e81caa003099404a424b842a173a122c245061e092a070c0e301c21534219802c940f020c05449cd939a178c55749bd940e178c4de4fff8572213e40488fb109d3ff62048fe89f9f02047e74ffb84620ae27fcc80d1167238c4594ff78c0a10da7fac6b709113fce28186d69fe3117c23082a29fdf1aa430286429fdb0a1404e4feb8a0e10da045c07b01153fa60268066813b01f404e487b91f221ea7f3c68b0c413f9618588531fc7241c42e4fe1847a01ca7efc05101393f7621d86a91fb7117c24340cd876a1c6c0664fd9900e3f5e47c88128217042c18c4fd591f220ba7e9c83111f620527e8c8db117e203a7e7c43d01293f3623080a89f9716b4310448d884210a4242448b8916106c24648c79192231a7e4c48f096903362a287bf0f0d031e06380cd00593f1e231867e9f8b085418c4fc3875e1c9c1a74fc188ce02b21e6c393035a0f322e8c21d0ba13efe7df8d910bd632ca7dfc5d30bb232da7dec5d30bae35aa7ddc2150b953ee625d80e709d93ede18e83570791347615982a91a39) (ReplayFast.packedGroup 6 0x199c52b429f844a01d414f84b3123a10cc21580850106209c520882b0dde1c3c1868311067628d43f987b50f42292c52b86350e361d743af878702b240ea415c225148212cc01280210866127421a8023148a20ac387830d067628d43f987b50f42292c52b871b0dae1e1433385a690571b2c37687f314a61ea43c98a4b14ae0ea43c286670bb22922413c22509b628e42f28a49077617c452243bb8dde2974187870e844b1bcc19a870e80eb247401180210032004416f882b0e1e1bbc3788203044a137c26d80d900ea2b6c1dd897f135e2aaa1ddc1d90be20eec4b8422580460b7c008882b0e1e1bbc10186f10dda1b64365891d053e0894413885515a62b1c3d48793159a2b541d487850cce17645654855923a0a7c415870f0db21bbc37686f100460b7c0088203104e089421184330a521b2c18f84b3004200644b18b130f521e4c5858b1707521e143c386670cda410411080d912fe0c6442a904313e20b3c1f84963884610cc29484b30be2258c2708abb0f262afc1d4904692c7076418f82df0042004406c8855131e28841d487850f52261c2ec86671305215606e80bf05da39dc429855b0ff228ca413c01105be00845628aef03b217c455384e101b225ec1ddc0bf1ce9089618f896312ea2b145778aff03b20d9417488550fe2209c2f88aa709c240b406e80bf01fa03fc1dd822492eb258c18f87ad14462c4c0ec8975205a13842f88aba92eb037405f81af05da287407e49679202209a4b1c423086614a453d8a83150e2a5c0ec88e98a223c62415c91d063e0b7c14f84b3086610ac042808300420044186831106761c2c1a0896309b6135406c8975105629ec541896d0dd602fc06e88e914b6259c54d89770e361e1c295854d1f92066c45281a70ff2209407e497794f62a0c21984230a522a5c2888e8092cf0e6c11248e9810a0d4c3908727152e1e4c54d482b896600940108433093a0c44186897701ba20ac56286eb017e259c36888e914ca1c845018aff0f2a2c0a474c6eb11d1259e042835314ca23a61c782248d931fe447486c890570374188830f061a0c7c25980850f6a1e8450f905306a620ac5668ad50cce259a415c1af01ba1bac05f80fd105620943c387f90a5628ce4528fc8943f1e8401280210866127418f8a1f0da228f437580bf1466280c6d54a3d94461c6c56a4a338f5a06bc18f86eb017e03f441588250e361fe45918a7110ba082c5304a1f885600943d080210866127418f8435010a008c1a986d70b4e287c2a687871465287e3d6805f010a020c0cd8a1f14e2288c1c786eb017e089250fc42b084628f450f875e947b10ac21181590eba287e31a89a58912103a4bbc025004210cc24e8435085602140418023205a25ec828897692eb0a7c2598025004210cc4b184d5093a136c1a0870b06760c44186891d063e10d421580850106008c4d28a1f12ea40b44bd89778f6a1e844c389910e361b5c3c385a70a9a18d40cd875d02b21d7a4bac30f061a0c7c04280dd147a2b144ba897714461e840808ad5104a1c6c3fc835310ba297c530c38f061528f606e8085091e1bac05f80ff104a209c3fc87f1114a215444f8fc905d6128c1aa83570ab60d2c5324a1f94f62a0c4b6848f0dd602fc06e80ff104a209c3fc87f1114a227c7e4855b094526964b184d509b60d0419d8311061e0c3448e831f05be0a7c04280230022297410185cd0da20d4c4d28a7b12da2a1c37580bf01ba076407f82ed143b268c41349a58042004416f80d9063e12cc219842b010a020c82880dd134a287c2a581a5143a1e84519cad50dd602fc4154a1d886612cc215854b158a2bbc58189ab017e076429a8e78934b269457b85eb15dd269618f81af0f6a04045668b0b104e1bac05f81d90fe221541764967861e0c343c286d10b95258e1a0833b061e0c3414f891d12ce134c4d280dd143a17944b18a8b14ba17c4543496380c20c3c5198963147a297457987a1164d29762cf85cc947b17c458b87a115dd28ce2fb8b1b0b9a167c2f88b0a92c70c3c186831f010a287c57981af0f5a040459188250e361fe41a9878510ba29a4336838f12c6289a50fc6670b9d287618f808514ee2a9c3d687b50f4206bc55d8ab3157e1c6c1a9878514ba199c336838f06ae2abc50e820b05560c2c7f183c6934b25b4816897b12e21ed43d0898713221c6c3c286670bca260a4b3c29f09660064008834100ea0cec48e82df004203642728967122921ce43989a3920221524b3c30f061a0c7c06e8967153e29ec030897512ee040441287f910ba0c2c1ca838f07262b5452f89a50a8a2666393878692ef0c4418680850106069c0d4819b134925d610582091596287c2e7904f0ce62b343cf8ad492cf02fc82a8934844b0c7c11782251fca0bb22dfc7f910ba0c2a14fc91d00420064008829f0e1e0d0419a85bf09a6131c26d80d9158628f44bb8aa300ea26ba2dfc29f0e1e16fc184833506820cec18d830d123a259c26a84cb158628f453f897715ae1bac05f8a610f5a1ed43d081af06ae2ba45718aeb05d61c6c42a87850fe219b4439897492cf0a7c38785bf06820cec186891d0032004403a8967098229fc56b8aa30f5a1ed43d08ae915c62bac38d87850cce179456f49678e1e0cd41a08021002203644b38a41158a25ec4d78aa692cf1c3c1a084e5066a)) (q (ReplayFast.packedGroup 6 0x2176042808102c9209629f894c8feb1ec44a642898e3640443c38783071a0ed41d9864b0fea2094144896d0f62261a412c9c90f62278a144c0db065a021441286f50eba18f416a885d0f6228a410482ab05123a9c0bd8f3090bb17d454748258bea17bc58547f5933e1ec44d8453f8e3614fc2c087830cce16343fa86f5104a277c2ea89da904b1bd452d47f58fea10d42198025004600843ae86350b4e1b5c24e84c5126a24742f889448feb134449a891d0bca252229fc5250e361c0c29f88250f0615f443187f4904b0c5438d87810b361204354875d0d9e1bdc25d84e88feb0ecc36086bb0c720b4a29fc86313d21c6c4e887850f0e199c336852b0a7e21a419689a70fea021404089c9138e27044ca89df071e06a4106830b10ba1fe441280fd017a0592431c9e90e362474808853f146a0ea44e8852b0f0a199c43489a7065a1fd62f18a2714d22b7c10483970616218c3fa88ab1f9217e456584d113991fc648388ec8ec71d8c3f8486992be178c4c1485f90be1e9c3d18a8e90bf2cbc3d88a968fe301d44aa87a712611d8e4de892100ea1d8c3f88a3512491fc614f8075122a0ea44e8832d123a2554496820906c21c541cb834510d21fc442f830b0bf2037449a84c5127927a604280830a8a06724e8c0850e4e0d4a4dec37d00ea0ea44de832f07d60b3c3b149a781ba036c4d349bd8ec609de04082cf04ee09f23b1c9550f46253213bc081004600441678637040609da14fc94113da01d43d787990ec60a7c4e88a3d142a0dfc54f497f8c721d9a14fc0750f4a25543b180750f5e27b414f8085010225fc505837f13d125fe3b183a90e361e1433389ed053e01d44bf87670c7226f23b1c0750f661e643d789ed053e287c4fb8a8f153618e438d83890ec527b603a89ed157628bc529ca9b0f662c0a517c07513da28bc4eb8a830f62294c57b487590ea23c647988f0945f01d450f871b0f5e1ecc5478a239392178c2f78a8b150e27c6333859f0b960c4c3c249ed853e01d44f689f114ae1e941bc8a1d148a28d451783a914660cac4f6835514461b840ea82e90bc60db44298b2314e21fe4333839710ce1e14388834494af01d44f88a45143a28cc529c5e30bde2bcc57786671493167c2e44a45947a2c0c3c78afe947b1e943cc8b3e946b020c1648a52943b287457b87a5165d28763d187af15fd27c603a829f070227b24f4c9e902d527b64a087a50f322564040808502d625544f4c02100221c6c3b086f70df203624e1c6f50ec120a657b879716050a7e03a87030866108c010801113d214a4273882902be054c06c86f913860a7c19783ed075225ee4a0879912b10a7e126802300222aec4bd87af0f662a3c4e4896d15361c6c14f875f133e18d40d58201205e3b324bdcabb049a008c00889d712f62a0c58187b10e360a7c57b875f135618d40d4820115de075c76649c3884610cc29486f913da2aec4e189ff15062c0c3d8871b14be2bda4f6c3ef065e0fb41d4894113a31ebc3cc8b33059e2852414c0750e0627a42738423086614a40428081105225fc0b189d112821ebc4908081156609f43aa8a611545274655d89c316060a7c0e549c38102008c00887b3143a27dc37c86f50eaa080c13f497f87020e24522482980ea1c0c4f484e7084610cc29480850102008c008824d12fe058c41483810eb607f455d89c30f6628d453d89c912da2a6c0ea80bf053e39ac0d5899e93870934011801103fa28f24bfc97f0f3225024bfc423086614a40ac897f1281264681988f492ff021480e824d004600443d787b312fe1b2c38d89ed13222a6c5398a6103fa27c452b835d159925fe042901d049a008c0088ac50eaa25fc547863504020c0c524497f810a40741268023002229840fe897f15a6271c4e189e313a20d7431a80bf1586276a569ca61010a40744f88acd12520d744964acd9ce624e405f892892ff257c4c3863512fd2b16042901d0ebe1be437a8ac512be25fe2f7897e958b0934011801103fa296c4e389c313a2276c1ae80bf1587076c7394a5b8bde2512524c24d004600440fe8a7b139225b452d8a35205e02fc1ae8e7293d301d425684ab149205644f44abb8f321e6c5414a3d947a275a529c66d053927a655d8a61158a1e94561852713d127c612681d513e2292c5298a56958f1c6c3af4ac593ae2b0e29389769577149c50f4ab3859e2532551c0810046004413b863d04052a7e0408b3314fe2852530c32f05fd28765308a1c94ff18e413e4a49810a0204524816294c31ebc3cc87b3153627dc547871b14bf18e43af4a538e3618d43af4a498a4e28e2522c9f70f6627fa51ec5ef07e62bba51cca1f14660de44bb4a3393ae1e944f44a2394821e945294a21934623ba50fca1d15fe1e9c5414a1d8f4a1ecc54b49778bea178c2f78a1d0f4a2bbc57b897715e528765978b1312ee2c8a4d7c0e3076a066a0d0c3a7033506760ce8315034125de2cf8023002241624bac6f50c6a16d44b8c6d10eb90a7e1da829e92c72bec219842b065e0fb41d483a7167615444d9853303563b6242ac6f90ec120ae3fb8876905310cc2118085010205940b183870a51209e2c48528878f0f1c82681008fe723cc414429f810a020c077903080eb254448e8075044a0a7c26a86f109a628e43878a41061e0cec2f28a3514921ed43d085cf1496) (ReplayFast.packedGroup 6 0x269e058812893230e9c1f883110335263e0948fd5100d25de1d8829910ef0c5c0cd476390fe23ac40b40e18ec621c2011c87710f2240a00cc1a7010a00940118011003210ac0418963033a15241da819b01c225040d7891492c724640d68940926b24640d48914923b0464038485791e6215a433c0bf05d520a648388668feb2bfc0d7898e878f275c49a80751052264448e859b104a16042c681a7132a10cc012802109ba131424e89db0fea0b34152802300221c6c066893d0cce25dc3c386ab12c61bd41c68767040a0d5480b805f122a24c419389a7078d276e48e8025004210cc41484c5093a264403a859b0b2a16042c6802300221b0436186350c72276c38d86670f0e258c1868313040a090a4edc82913b601d24e4c21105320c34121459b93ae2644414859b090224d22cdc829104a01d44c889d7123a2654414859b0aea277c53b8ab712ea1e6c5558abf1392175455749df8aea021404084dd13bd166e41485250b35275e414852500ea26544a88829104a275a4b1c435004a008c37c89630eb9278e0bd8ea093af01d44c889e313ae085452e85ed150d278e03a89910f36278c4e489d792ea275a4f1c9750bda2c5a4e4c66704952476414891d0b2a01d44c889950dee147c268842b086a27224ebc5e10bda2c1a4bbc71b12ee24f248ec82909a2147c37b807513ae166c48e89db932a25444ac879b104a24c24ebc8290856134428f86f700ea26444ca84350afa27264e48951128a17b449a47f592621fd44a849d1842a17324e4c6350eba1b0c35d871b058e0a243404991932225324e3c3a5138d264629f88251051217618a81248a7f27244148075132a2a4c3cb8a9b0a7e1bd42f38a868a7f1c6c4ca8a9313220c3419e87870aea160442e85f30a7e134453b4991932a2a4c4c885f314ed264626884dd13c6134401280210866131424e871b086a108c3c389d71321272641480750866009401087b113921c6c4e884d109ba131424e89e30f0e264418989db0d9a17324f1c085010215d42c089df8a7e05924edc71b086a108c3c38991061a275e18986d70b3e149438d876113b61d724e8c99513a208544eb49db8c8609c481c824293af274455b8a5d0bd22c3a4e8cab70bba2c7a4c8c71b086a10ac4c849cd871205a24e4c79f0f6201d44ca8b3a938f0844162829892bf047c038482990520e044af49c18856108c4dec40d0909258e36b86350b4d257e4af89629367103412449b1894e1b5a4c5c6f50c6a1d724b1c96300e925b61d383f092c726544a84869876619b442dc211054520a642d8225105201d44b6882910b601d419886f905fe10cc215886905a20fbc1f58115062a0e9c2a880d702a6258c4c3c6d30ec1258e25d84e6905301d442d83310df20bf40f981ed05fe10d421186430ece1d7c38d8829019e054c112898712c6262a42dc07510b6265619f904a93231e1c49e8983876619ea42dc951132a01d442d8987066e008c008882913220ea41f582cb040a260a4cac07510b6261c19b802300222cac41483a907d60b2c4c189950409261e4c38af716561ecc5474987a06e261c3d78a829307216c042901d130626544a8899180ea10d42158829130e1ebc38d89911505265603a843508562bdc59587b310522a3c38d8991866e0ea43c283eb058a0a2433d49839306108c21a864314da293c5878a0f13222caa4c1c9950f5e292c5358b0b1306282a4cac423086a190c5328a4115ee2bbc4ff899183b60d7430c8f14930f1ec43d98af69307076c1ae8efa92f70c4c186824890b7216c03a896d914a25444afc9410f6624c2452c33707520b441f5485b90b601d4011801110d20cdc16883ef07d60c4c0e284ed2012090c20686c30c6a18e4102486992da401242dc075010a020401180110dee149c3b0876702d21c6c434885b12da0cdc41486350c720b4410283eb0626090a414c8290f5e1e6459948698b6e01d242dc085203a10cc215802300222bec5368a4f167640143ce81bd165626cc2a886350c7214cc5878a0f040a076c1ae8f128b6f0cfc3874289842a297213bc7f1114901d603a82770f661ebc4af885b10d20a242db897b06720ea41c083ec92ef1aac3ae45b792ee25b213bc85b10d20a2403a80230022275c4c1898716061e5c57b89910bc617bc5798aef0b3e1bd431a85b703fa0dfc13b49918512216c4c180cf10c5261e82484cd0bf22a9a4c1c07510d2275c42d896d15061c6c4c3495f90b621a403a895f12da1c6c4c189d71506261e3d88af70bc617bc57989f115dd260e03a87b312be21a442d896d0f5e25de547871b144525b655d8a5292bf0714144485b90b601d44348a1f148a0ea41448339143a28cc0428083010207140b4816506f204240cd8977086610ac36587871432153242dc07510d2287c52283a905120ce421984230a5212ac0e28a3907d91fde3fb885a90d30a2426e886900e924f638d8782923b1c6c3c18fdd0eb921a648e85f912690a7e480889e85130a2414f89588ff3264407f429f80ea0a7c3c78954853f0a7c3fc88258a4a0724412486386f60cbc37c82fe904b021404090448ff30a2403a89310feb1e6c4ac47638ff2219c1a2453f810a0204010801101b20e1c0b44289853e1d8c2928075053e1d8c29f808501020a242c087f5104a41144e4482580ea0a7c3b185f51049))) (q (q (ReplayFast.packedGroup 6 0x101c237407780ee003c03c4b038872163c2444aff8e72145257dc04d12c5081e2bf87ea83ff081c00a81fe8153020c02d829501512bde37a876495e712542864aef831e0c62575c4fd0dad2ba622884531f612b8e41c81b490cb0c2c43c886494531fa451487ea906323ec4184adf84b2382a56dc7fd101323ec4044ad783de091256ac3c50e662f7a569c3f5086d2b362be848295973e1c3998f8c958b00c45394ac3950a2a743cc8a94957f01740164abb8e4a1e1a55bc231150732f46518799198125564aa841f1545296e06c816a8157020c0c580ab0b0a10e427d8a5b0912154454983b315052ace029803f00dd29a619c8a6902492abe1188b6e95570eb41a74aa78996152a551c5830f992a7e368860d0b9a1a0254dc43d09112a5e5f08bd50f322f72549c0ab0cda1542547c5690a292a2e2568528950f0ef415d4a838f7a408253dc11f039529de09081ca933f003c4cf485190a2203a539c2311ff929c600e8200933f00740fe482f905e267c0d94a5b8b2210e427d8a5b0a51235e46b88fb112529b63fe881f91f6207a535c0f5039529a618a83e8904323ac41048a991e622a2532c2110535297e25f854c94b713ec2bb818b0a9a12fc51e4a57905e267e47c883890a322fc428899e935f1de44d74a53913620fe437883e949f183430586d692ab062c4aa4a4b810602aa522c3bd0369259e10182f30631227e4b3889e948302c406049ab89f626ac5638550947b10e42c8848492ab161c4aa4a398f02154251ac6cd0da21d92519c6ad145f1de433e4a298dda1d92513c7210699288e1fb86d6943f155c28a4a1d8a0e154250cc33907d128562ad851493ef0bcc06c49a79272072a20ac5990f99104620a8411134d27c62cc848893db044403849df880612124dcc583091120464378810936f014c503483d91c620f2458c8fb116126be2bf8550935713ec3bc85790aa126460408990933f08c415e49998106264602980a692ef00c404549638062019a41ac8e310692566357867c92ab1de42a847438e861d3c36b4935926a022a4a8c26305a5253639c82610c463f4404649458c4622d62a988b492730f541f28318926b3f4431149318e121b5a496c7ed0cda1f9a494c70d09cd249645f8850923301ec01b8088920b06140c4831891b700dc0478fd10c41154e45f88da8a9f154c213854e91fb10a4218854c911f1c943e4853b0f0519ae3358663086d217e1d78998904b0cfc1244813819e1ffe19982fe8f9b1ab4244477590be2a4c59b87ab16551b7640988f90ff5166e44784188a7f022c21ac46d078f2044437889a83430ea41f5419b9016019c03ac8eb0ffd006603a89550032069c1c083ef033600640d387c103421f320cdc01900ea20944aa401980ea069c21980850856020c00c859b033a24642a5819b152e2bfc29f8b3f0f4223f479b419b8b36069c04280830866067400c842b1232152c077819b075a0e3418989150a5610d41e38f3712622494325867d0d021f3c52e894512b224b44a886dd0e2e1dd419487070fe31fc44824925810a069c041859b033a10cc00c842b1232152c077819b0626173c0d3859b003224544ac89251292195c7bd492191f6235a1e3c78d078d246604281a70106166c0ce807512aa15fc1e38f36922b021404189768b37006403a81a7122a3cdc48c89210b362a5a490cf3700ea10cc215892113e2155426489349243069c2cd89b69233245479b8019086610ac2a889f11356267c3d089b8922b0064219842b122a15443e64915926224d43c68075034e021404087cd123225542bc839302ca05a41ba87d1017a03440678355125a254449c892906521b7c7db87f590e60baa29fc7f5152d006648a8075003225344aa87bf0a7e3cda48ac075034e021404189150f7a1f2454b8aff035a1fd44d789b6922b3cdc03a83c712a923f626787e68fbf13ac27287c30c371bc42db4019803224c20d0c433010a10ac04185510a9612e40d044bd87521f2c1f8407580ea1cbc0d384350866108c042842b0106250425e87cd0fbe24540d58919142a0e9c4c883e903360df425c89210a961f2c4a686450c363cca3efc7cd097a01d44a0872f0866108c3ef84c30a5224e42888f748fbf10cc21590410752152a3e6c1a7010a020c0ce89f6897b01d404181a712821cbc2198085085624c43d6801912c606bc79b87e7033a2454267854a80eb277c49887df13e21f3450c81a7086610ac03a83f10752155447e857507de12f46da48fd943210cc3ef89f108561f340d3807507e20ea4264855480eb1f3479b833700e91f7e50c89188f9b277c49887df0fc21f343c68a19034e0214040891912b225344a889ed13e20e8438986db0af21dc4482890711fa05a41aa873b0c360df44904a19834e0214041819d0afe069c4ef899112612856042808313d30c44186819a93230214041899093bf069c50a8f370f2a277c4f4895893bf277c48c4a1593be069c0428083123215fc0ce4a0f90e227fe483890493bf277c0d38085010205bc1c989ff0f1a24d40b4816506aa02f406780d1125224e418e86eb05d6282e43983c893ff3cdc3d3816f207a24d24efc57513be27de48c89f1810a020c4f68ebb02e2393a4f6c085010605cc0bc8e3e93bf069c042808313d206742bc8f370f2a25624edc4f702f604a24ebc1c907dd) (ReplayFast.packedGroup 6 0x152c1da8784a1ff062c0e550fd8862190a2bcc5791fc941e60199078a1f7129c2559068a1f32014236410d8242043418c4fe588c63f9287bcfdf0ff5419e32486430e3a419a87ac4650316029a879c3e705b943c640e889aa1df22447eb8b06a1db159c2364845908a2372873c69921cd22266da86011111439e01a907b12022016402889a920f11248738906a1cb013452bc03114ad438e3a88528a0d7112401890e320d64392875c87f1129417630286ab0526119c054905d0c8543a61e38088a1cb01343fe887d21c9439e0268089100e202c43d807521cb0ffc2ef8afa9fa318847e8808aa1c700c4870c90121bf0f1c04550dd89ea221a86dc18b15452c6e0c58b1aa1b300cc0268901112a01d483c50d7806e022a86ac2b9013e434e7eb884ca1a3249415e50cf88b205e404f50cd9fae4302727c6050cf9045e08b82bf01c62aca442ce4f1109432e390834ea193046455950c784460b5a862c2df032f065c05350c38b3e1b5a860c05108aa026a444c87f111142fe4c883b1136d42f62328199132142ee142809e9fdb116c7f650b9850a2cdc40b887f1b6942de18b829aa16b02c482850b38e4e0ebc3c250b188ca06544c850af84da0252856c1790aba4222854c04d0066102485450ab91661062854d079214f1fec43d8db4a14b0474842881d116d428e32d90a191ca206a84fc033009641e43fe87fb10623f5c208509d82e22c1a84dc87f1065045e02982df13b6045a84cc5750a51045e08b8ab29fcf18047f34b278246043c18c42df814e2c9c50340af804e02bc10182df0181425e0298cbca12b065c0cc8318964f0ec459350938082014c7f0411d8aba0472848c4fb0a51423e3fe8809167d4236186819ea0a305cc27b812895df162c2944a57a0a241e24fbc11b13ed22b623380a690cb016402d83188a27064c57744f390ca22b425a8fc909e6144a0d8ca5703613f3627a81711f9a04a2845c01d04053ede5278fb68213046c0848318a11342140d89087907a2062814c03f2051421622c9084882305c4208809a818702c4061508582f2026a841c4b709394206028845502e241fe04d8fd9011141f63028fb7810a3eda83dc22f1ff941e607b8064a0ef0ffc3b1809aa0eb0944045507388b205ec04f5071831611944cc506f88ce02a448289989677119c59d506d88a617141fd506b9012022a834c60920cf181c36b50658162238a831c3ff20c30a0c2e0867aa0bf2bac36b8609086d417652e867aa0b71164549504988b2412282cc0270401415e1ff8763166d415628486d695a71d543a28aeb15a61b5a829c3ab144d41368268ac4a0a32b6c044502f8c0a099c817504d95b625da824c17b0135411e2338990a08b3f6459b504380a606ec0c4818513b601ba574c26715d1410640a8809011940f63f687eb0e361e2a81dc3af0e4e1e2a6dac4531b6940de20d84290c8540d60538059063140c6302902f8d56190a76cc45b1db140b608f806e963711942a84ae980821aac11e82d716360b74146810b15d10476278851282170474085500590220222800c80701113fee43e880901113fae43d87fa9fcb1de42a54fe381d203b40164fdf9fae026a7e6c8351032026a7e0c0b102513ef600d80709f6f118c7f54fb18e661a743114a6b876e29aa7c6c11f00ed3cc600780a69e2724947fd4ed980963fb23f2c78b0fc93b361f381ca9d7717a42f580669d4f1704740c4b3080139de1f386af05b539ce3118e6b882e1452727c8e50cb538fe27a88609c1713d4058812c9b6b17141ff4dad8cb636ae4728880997b010411e806e90d721ac1a24b1f87a22c7a59fc03101112cee1498a06961713dc0474b078096026a574cb1f00dd044e12c8976820b0414089831895470a4c2338a4a9527012c04e4a778e4e0ebc1a64a5f850a2cda51cc17b11c628ce004809a93b708e4120831893570f8453b495588ce2a4a489c46514bd244623189aa91b701ec46d408f806e023a483c449161524062248b0680f3112403c48ff84ae2b7a20ac45f082923ee231895491f3118c55148f388c628ca475c4631471238e03f89da91bf0204800412d80fe04b2095c07f025523262ea8fbc825301fc094409f80fa027a04cc07d0131026e03e809a90f30e3c7db408980f60222046c07b011921be2248ae890d721e4435482d90f220b2185c8f3061521b6437886c908b21bc422481d90de2072443c8fb110d210647d88409157232445548a191922282445c9011115234e48088fe906f241c41b48bf917e244a468c8e3122121fe475887e90c323e443048b991f2237a446c8f91171180e469860291172344301441991161062444c8890831221e4438418910b223420c4861910a1062185c86106152cde22a807d1fbd27062ca89c0914b1f2c4524139810a04e2052c08301492cce0418fc0815b020c056449d87ea12722d3c3f70b4d029e04180a6965f020c7e6409581020252054c46701512cae2308998931f1f3c4ca48bd91c622f2047c07b0162263c0474aeb89fe2baa593c28b0631239645f88e496471dac32e4b1f87c22c5e02a8b1696370f4414882da961701ec5854b1780ae0c62589c30b10c223cc42582868af7118c27d857b0a992c3e24f8b0e961700c4585480590de2012585cb0b00f12c3e25980f509c92c2e449880901112c1e202846e80f3)) (q (ReplayFast.packedGroup 6 0x1cf230bc6e30e2a185c39d52478dd20baa3ffc5310205035637f80d50ffd071e06781c6a48b0cb48c7521d87364872921c05f048d49065078770a47f1654244523d9052214a91dc6e105d148e637c82fca46f033c0b151a98dc246a291ac23d04011c5e329879f0e2e44ea919c3b30f1148c63898770a45f0eac1a9522d870a1d9a7efcfdf167d1dbe4ff876e8cbb116c32e522b8e8a474243ac6db10e948a61d9911ca44f0c5c15152258e2e1dc2911c0310096488684780669c3b1aac70e521f86621bf40f98300a43b1c5c2998770a4370e9c1f65219866a0bfa90bc3350de60bf290ac45520c5484e3589132a2531ad43a98644838f02140408163038e44a40b552118eb61912894c0cf0866108c199815905fe44a437f85289283250c4a0802c83430cec3e381a0a2a70ec48a9520f895a139248ec03f1239213e15e884f011948363be818d0aa1479e37785b68a6f479c29b520b903a2302904c37d07dd481e04f90d3057544468888900a40b09540465075807241d23acc7590dad480e27d845d0aee15428e3c24f238d480676c828523fd464e22c9192a3ff434c15c44718ace11c28fec04504de02528fdc42f0d0147e602d829a900b01342038804a3ef16142424805900a01e28fac33305f5197632e809ca3e701446da51f180a606ec052404f809e05d404d51ef823201da87bd0f700c947b612682d2a3d70d048254a71801e29c232ec81b11ca197283dc03520f547a622991bc9b5b114c6d691bca3cf230440e809a80d301a453680c09fd73fac0344805900a019a8f2c40700f2201457d51e3883602528f0c00f1f9d477e0298b2ea3bb00f47e750a7809a10248538ffca3b7014c1208239120a02928ecc8091231475e19882faa3ab0bd40fe4ff99ff202328e9c23d05b947462d985b10dad473e23280a6a39b15648e5c44b08e143f620f90fca3930dfc3b344738d4a11ca1fec45507f929ee2ca8a7aa0c701447eb887b20c602728e3c3bd0579471621e88dea33b15f48ce51c38aba13c457f43fd90f63f5c02883fd013647062599162a37f10e42c48482a37b01341ff51bb8aee12128dcc259011546de05381cb00b2016c49c51b58b26122a8d9c6cd096146c628a9005116d46be05c849ca35b10ec2c186b3090546ae1eb823b05b9438e21f90e28207037c7e440fb82060c1c07d51a986461c1a1e3c03701120f1c8bc51a788ba12ea87cd0f900c946967dc84e28947123c25151a3874e067c18883ec886b10d404451a186720fb28cfc6a108e5422e007908aa33b11742424695889a1a54237485d867221741f64a2194420bb28cdc04701b2009c101519986b22eba8cbc4b3232b11541fe519382f62c1a8c8c461014d463e36f8706a31b15148c5c3b50f11461672285ad1cb10c2e19680db0615359e6b38c930bb6323a70ec267223d380e02590f700cd33c612a90271e65337e66f91851c05337e66c90271c1133667108e1c99a7336467886e719a5336637586e519b133466678cd11c2a096c7814cd1999e09741308e00999f333c6738cd906ae337a667cccf19b60d7c6684ccf86b60d94667518996ee17d46035187880a10246ed518584b2388251ccfd51fae116451c5183906a225a7b8c809112611ba78ac6a7223d03ae075802c9e1b1a6c3528f949e0f098412f8f069c4338847b8825b1e19388612a82511e29380e7018e211c0f093c70349098e2644c439e88d3121146062978fc8a2ff27fc461517d80a202626accd59191617ac6ae5171889e11ba8b7d17122dd380e12c825304ae380a481c7f71205359e2fa85df1acd45ee2ee85f30bee32ca8bcc44908dd45de0258066a2eb02c483951738576434c59b5073a0e6238e7e988e2a2e345c48b985f70bd232aa8b9d171196e17c46c451718be617e42f68ca8a2df45bc8b88d610bde35aa8b8c5eb0bea358a8b7cc911926179c646516d8d4a24028b5c013001e03ca8b4c45f0d5a120a8b3c601089a21828b2c69f08e13f7e0258fdf100d25663bc8958a2c705bc2a64129946604a28b0c4f50251457e01e8070a2bb13d428a515b80a20ffa8acc3b10535455e21e8486a2ab03b40718070a2a701c40398211164d454601e90aea29f1184242514d8ed614e2473c81111cd0ff602883fca29713d47e05149831a072a8a3c17f014d4516407881b0116000404d5143809a0ff2857c443215d450623389b68c9308940fe46418c821084324513f8cd21742465c211048520b60808571105a232a89ec02d042e0c6238ec71d0e3e10da89dc39f0edd44e6007801d040944de14b91358312292a7e8c0390b5a3f42899c4390b2212221a3c717068d07260e4837907d944c6389876e90cf1b94193836510cd44be77487331dd90f2e1ca83caa25b19ac3c2512b870e204a894c6f91025449e0988aaaa24b44946498c8f0baa3232892d1250bde178c6af51259ace17646b15123872621d63d383290e0e21d41e55121889e11bc878809ca23f1814322511d8e361e1a88dc43b090528562788a14a23313ec88bc463086d445635584670cf5444e226868f08dd44468788b36a21f15642354fc78ef23f1a886c04d1b6a1a3c88645fb8bf61fbc440510da1d601e2885d0e921d944261da878aa20f127483350e38b16438a882c5ff0e5e1912881c86111aa188a46fc04511bd440621488fd91fa) (q (ReplayFast.packedGroup 6 0x11742bb933485470c341515371908207729b7c26b0c821d5c83350f788b243da883d0fd220d4db63ad843f0c8d431e8638a92a6d7327c652879f18f94da611e91eea6cf0b5c16e83a507a646829b2c3a90cf9418e22a846320c50a461468290a6c70f3c58b536187ba0b729afc40d1fc14d760b790c0a6b71ae48da51ef881a47ba9acc40d23390a461488318a6af1ac49a74967808e007402c8966a6ab15f42455279887249e29a9c59309114d462ab848aa69f10e4935436b8e6a0f041b5534d81c604929a5c769152e1e6c3d08bfe87cf0f9c35c82d8a617171498553498da21e1a9a3c73525e94aa613192a8a1ff4abc147858121ea016c232810d120a0f8487f495187b62542235c55f08d54d1639992f4a68708941015341803a0054038533f8da61d7299ec6010d0e187a87bc04b21ed4cee358845f247d4ce624086baa427117c9095337884e107c243533589f60ff2999c58509154bd634392f49a7b1e543c78d3ca6630f6c1318a9305060b4a993c3db264d4cbe201823d1f194cb622790dea6531ae499446218c021a24310532ba0aa04e2994c59909154c9e13182dc81330a0c0b78098a64b109420e8488a647046c25784eca64314a44d8c4ab136149b621c858f22d12a3e3998a8ea2a700fc8a94a8b887216245455091887215dc8484a278aba49b227cc4f91f810dbe1d1836f144d27de02389f6a63f0f140dc531d87ee073c01641b78ac60f140db531b843a173a98cc4bb09c545ae2808138897312e48b55317892612ea8bfc77122fe15ba7ffcfff23714c2e226930aa62b046425684eca62721ec9415311865e0c62987c2511e05221603f84f71109257e020895ea61b115c95e4ced84fa33b217cc4af05f20362985c6010cb522d645a8626934f165c4d35309815244dc233832f12094c1e12b87390c4d443e225910ea60b1f0481048d791ae189a981c3a507d54c061d2829a948303dc1728a40a5ff18042298860a5fb18042298886a2071ce488140b7895202da97dc43725f31ca41a840b7816e420a97bc1cf0b4d4bbe03f92eea5eb18043114e7384ae1ce473952f3883e152a978c38304054bbe27a9166a16f0c5485b52ed8daa16d2975c00522c14ba60f6833107060bea973c16104f1081e3bc8206a5cb17bc60b52e3982e4b862f18c0e847f0c4c0cf4237847e08dc18c4a4f949e19f2543c0e30631041e12b8a8681e7041c05980f2a5bf05cc52252dd8896158423552db8a921f9a96cc02703f94ace1d983a50fcd15562328195256604e2264c55509921542881c6010d16440a436c86d11b94b5e1e285630369470e45791c2928b470c39c8944a57b01fc95e52a78a0e4a9a96ac3a707d14b4e1e081b4a5a30a3c52583a705b141660099058a59f301460385db18114b360b692a702d1065e02c8196a597103c49b52c9883e10c432252c780b60b7a962c28f14950626147818901494b0e0888ab281db1aac07650dfa1be11ba908c26b2421417e21f905ea58310fc31f84310a514a4e20d9292a57f1134347846a945f1ad423282930c0a28ba95ec4f710c14aa611d92a8a577425c09190c4a57304645598241218b119402990c4825713dc0b9812aa56f029c0c782dea56b11940ca80a6a567006c05352b18b2a453a82ac50b20a9472e2b091caa55f11940c58a4aa55b17146d652ab802e00ac0fe52a985e207fa953c0b502714a9620d84290c8d445637e82fca06b1b2c36885ba920b241481a40ed8526119c3029115167619f416b82d9149603b41da83371f894a8e0778318a54304c41c5529f85ae0b6419b8246a53b22e44484b2388ae2c8a94dc5c50d1a1dac6c952998dea16ea94bc3d705b94a561ed82d292ab020c4aa4e3f80fe38fa483c031120d448e36d9122a21b102c8864fd184be3f424a6c07b129927c621e89f0a41b161c906517b84c20232678c35519e13c1e12c8f06a04f09648134d67a2f6359a93ec6b9160541ae204906a83930cbc0e451158526445291dc44324f91cee1d3873aa44b0c8c91d515b88aa456a1cdc39b244946b622e91ac868f0e6c1a3513788ce44da841c503210544ae37c912aa52710a43225291983e2f843d38c20a42310fc908528f87b60b72946c45d1fe94a2e345865a8cab195429c514d8ab64532944c7870cf94a1e37e85b49307260c33b5235808248d22cfc59f1f75475602391d4a50b03dc06052838892101c8de5281887249fe2c4914ea13313ec84c527d84ea025293dc8b71022246293cc577091149de21d86b7090d27b601f89eca173014485c4fe180823f828accb2b22b2477a740c5c11d0215324afc05312bd221622b88849feb10ec7fa5275819200b2939c519086d49c6225855908d949662259258a4df012c842526d89e21452935c5890911288e1fa8a22a4d309cc3235267a42a1fea932c44d0d1211ba863c283218d498e3588fdaa4c300c45628adb2371497e278845110c1497633d8679076a18342a28786a4b7102444450ef889e43bc87652598ac211b229bc17908b215742788536a4af113c876525588b2026a929c45d091149462028db4a49f10246da524d8d322402925c053167542260bc9088a3ef11748fb5249850a41ca8a9c0531656454c8ef473b838246821b9c37320a519fe23185c88cf319fc21486788ceb12e42a6466f8cde19d421b47158e2a) (ReplayFast.packedGroup 6 0x13ac249938b20e212ea9c5c595081a047c03b848b058e08449c582989a9301446f64d279a4e35241b18d309a4f0d9c1b48d2692bf047c20680770b2a122c16382112716232c4af8298a7170e941d88a7aa3ff47fc04e48cb858e232a802c17b22963f4c86048b78ac61dac5ae918b1805047608e90a5116e00048024e77852639da9bec4630d0219ec3bc86c2946720c47eb8a32a40f1a2c90353478d16041a8ddc45d237539ce0ca855088e3159c34f8471112622c44908e729e2b09d43a98f14a67b00f491d4fb184b20234407880d0aa622cc7d8931f882e2a3a985c58322d14bee3548488a5df0d4439592fa8b4b08642d285cca5bb05c486052c3811a203c4068553116639ae735862485db0c8405f82eca5834b0412a82511e1d4b067b7825b1e114afe95f92c11a861e7c6c052c18f3a1ed46aa52bf8f621ebc3cb8d4681cb038c07280a6a57b1e3c5ef52bba696300a95cc73312694ade230927ca54f281c1d880a6a53b10fc3a88f14a52b10f492949af88c626ba92dc569263d49562208589249f1184244524b809649528f8c41f247d47a65bd8b6f055e2da28f1c6051e9d104e34c803904be3f4420990dea3b7099c2dd51cb877e2dba8cfc605087e44628b3c24300dd454e2ed85f516f1215e42b890aa27b1e2c3f1510f81ee2d0a86cc40721b1201601986a50462201287dc40720f1434e5d78bc106be2f7a866d0d3020d4326449924ca18b02fc5de46138c26221a84bd0cd100d424e2b5919ea0870a4c23386050d5619ea21ac0370869155628385549fd70d5c3fa88788e2b1b9c38a4ecd81623f32750c5ad1c0936d697788908b73092c52485b9040133f69c5888087c70f8c3f649459e8e028c8868dc691a302e49be47b987821cd49a387b911a2236247ec4290aea12dc47e486f8d6a21ba442c6b51109239e8548dee910b162c3a8843f258243ec31f486f8ea21902436c80710f61fbe026924e8eb305cc85a84f72721045e172825d0e6a045a2fec195254d17ee27a8a8e88d701fc27a83fb809a114c92d436b806a08bc85342df8e664cf2145c5c50d0a102411785ad0bf647a20c4c409031107460518dc6831301341178feb1b69045e1b5886d0c4d03ce2788f1a814703cc0519097023e045a0c2d00b1e99045e08b80a3212e014c091810f05be106c46f8e0c822f045c04380a32126100c11e90c9030a444c449880925764e720c2ced3014608f486481170146424c20192591126202448c8e7e822f028c029935f1e8d042e3f785fc8147028c079d24b1e9d028e08592b91e96042c0c2815d22a2014c48e811721923d1c051840307e600fc0ad80f31e9a06243008689049a025420d89b705060b1c4428ea50b5a301a0c4cf4d08a6180434481d100fe13dc95e81891122443c77441d19d423afc4a28ebc83131a2496e92ff11210616085818501e700fc0298189022227b496189db23b6410c16280f3098a072a0c2ce0d0216454c08592b91da63d2c77e8f4700721a3c87491ca814708e4120803f00a6020c05a8513256e029421280a3051e00b40e881450da20d32085c05307f606240c2803d23c6042c037418580a60fec0c4846b23be0a2c595818513b644f2235ce7f272e38342e2924b07f641c44378f470d1e1014029907108d60a0c05291db02de05fc47387591e95239e126929527311d665858eaa88d741c47a5875908d63b347a8446b8ed611ac94e865e8eb305bc0bf875927323aac0ac84f71f823d2441a8897221d1d663ac8eaa87f73bf41fd91511e9a0fec2e2915107e600f4029924b01061a142d688e7140e029420d842508ca0254862806f19fa0c4c2e78c04a18b092c1668d8499fb043c0cf812f005a16e460248e780a6492c145828f0b9e2c9c6c282c700dd0fee473846107f6103493b8f4c91cf38347a3868f117314b473f4759811e105c4734621a2f243ac6da43fb87f611362268efc8a5b10141e3444d84be38321fdc61107e6113412090c507f61d648ef8283058e0afc8f886850b5a33f2226d39b0eb21a241fd8465136e0a0c8f885ad0c42235445c930a87f71a24226939707f618842d68e05080a437a1fdc689089a235446e855310f6204444c939d239637f403d840522ce4afc2e2852d07f54e7674889191c4d4e6e8ef828b051e44f6206913ca3e34e5c3008e050d0a114c2e288e78116239c32d4f1793e6076450247599c463c5c74685ad0eb1042e085828b23e1030601d82e501814e6679c825b1df94a5e1359296a72f4e546f7803b1c094e5601c80371ce9045e8ef8b2b08c247741478116a3c708e4120803d00a606248ed8905057e478a9c9c1670aee067a0cbc465032d4a661fb841d085e191494c8642a72320c445d85389087105c29c48239046210a5cac5c517294e3e32286410c0e16ea8a9c40d22a54e3620692809d9b047c2cb8ecc930f1b3c4c348858b8a221246dc26b11b5028e21380a302714e2e4728658a6c3038c0cf48db8d6a4d823acc25f0c021a1446d47498e921d629c4c13906da0dc416e53878ebe4e16366860ea70704e40b54d6b9ace35ac6b285e319214e060259078a6ff0e0c06c537d894e12729bdc28305b108ee11d8235063128ce0b88a3322c14de62c48ff4a27b2c9c03b421ba27a086c18c53778b2a3fd2151c30f05454dd6206858909154dce2db84eca66b))))) (q (q (q (ReplayFast.packedGroup 6 0x56c0a78ed102b6050c75e8bbb008642bc0ad8f4101c2050c0ae91c5029e0fcc79e87331e8a1ae49ee8f3f02e615742c9838f18b52eee02190af02b63d048e28bb98b5a3c3a5dbc311062a0fb25dacd2f06ae35125d7c6d50da214325d2c8b1124239aa5d1c6b927b9283e2308a4a871f10f42449295071d21ce0b98e3c8e2f177c655447788ee1c5c65485d519611c5e2f785e31b0911de2fa85db0bce329a185c30b1dd90e3e230819c861716b476740e1887a050c0218fcf02ba056c85791c5054a053c05e808108ee1d9c80e878d0d720c2c5d7838f0eca1c6c070894f182e306c38e87d108ba11845fe8bc9033a2d8429992171e7e0d5c5dc40e1854a1d9c3c6838f0eca038415f8716871f1bd437688731796302418e838e8e2f1b4438d8bb50ece1e3480d89d1141e174c5e38ba50e2e3052507cbc51746303438bc879141e1c5a5dad3cf12561c7422f824b20362edc2e98bb481c30edc3b386b9054a0b6c07088730eca1b445dd87d1242e12245b5845f0ba2177c5db4bbb92a62eec38e9239061e0c347f848738dda1be45dd40e18ece1e3418e80e10eca1bd43768bcb18120e3e43c835710e6491a070c7670f1a1c445f8838f10f20d5c0704bf18da22db4497871d08be17442ef8bc6975f0c2c1db815d02b6010c85787670d721e3421e8143203a471415280bd01022fc416d8ecb1cbe2ebc2fa8b6c9cbf02f480e8ecb076e397c2fa8b6a9cbf1c0c3b386f90eca1c6c72f4ecb8ece1e345e4894f175e2ee437c92390eca0c3c1868ff10e392ebe1948bae97e30c2c194815d02b6010c85787670d721e340a1901d238a0a9405e93cf17e22f245d78bb897e347140ad93cf06160ca40ae8043215e1d9c3c68143203a0a9405e85e720362f145da8baf8dc23faa185c15d02b6010c85787670d7210f47e791c506160b2c5ed8baf17ba179c80d8bd6975f2f6c3b387d10912117c80d824b17ae174c5ec430b82ba056c02190af0ece1ae48e28bf106160c6c195831f24722eec3e98bae97e31d9c5b78b7b0fa62df42f3901b16ed0c2e0ae815b008642bc3b386b906162f6c16d8bf10bea2f7272fc5930fd52fc65ed8767087a1eec3e884891452117c36885d10bbe2f62185c15d02b6010c85787670d721e3421e8143203a3f3c0a787c105821f643e992950912117c230819d0616305c5b18c1f17522ffc32985331cbe3b2c0b88ef686170c2c2fa8ba686170c2c2fa8bc88617082494a843d0286053c2448461033a0e5c2fa8bfd16c2306c90e890b11e20c2c8c78b4d01a22fc223bd3e3183a4f7c23b8c1925de2dfc2f385db18160a2460952efa7be11dc60c93e30bea307223bd3e3183a255c21e814302b6020423b93e125de2f329efd3e3183a2fb49ef85f318314f8e0218fcf215e47149f38bed27c62dfc16683f3183217a460553e397da17c49f153e7a38a056c0218fcf215e053c9f38b7f059a30649f48c1307e6174c60553e9867e08542068246a7cf485c5de83f3181617ac0ec8c19059e12042708bdf18022d440d78ecea7cb177c60c53e387e6302a9f0c0431f9e0b3c5ef86b902b6053c9ef848118021ecc7a28edf06ae06bc5de80cf16a14f7e0218fcf059a2dfc2fc8beca7bb160c94a53db887a4d62519c44f1466495a9ecc22f24454bfe0188ffb22b5470e33e8677043a17328b8c4f125fe470a832d0eb22e13f4e8328fd3232543e602690f8a7af0ff42189214a7ab102487253d388ba120a9e8d1d717614bee21e91f6a02710ec97d44ab89564262599c29716651bee2a6854f0a0a4eb230bc6fb09621b5480940238f560d6c1e480230c2d4f3e1989238a73708449cd53bf86620c623fac7bb12790f2e18e87f50795347e1b483611a3d4e762308482a4b31e6c3cf8cb69a470d641b383631a4540569cf9015273a3542440d25921e24212085c10b11013fa601a82271fd1370611882291b8106c60b981b099e333c49df539f8ed24e7a9c8c79b27211c561af8714a5f7117c97d53238e164c8a17cc04705f146ae13191aaa79b10f493142ed8dd60bb28ddc43923753c562218f1491a313f4468527988ba49e2034c03300d122262298888815f004c05753cb92be477a9e4c723086d45a62c99168a41f16249074189806a0622483c407120d4f1e028877908c6415e33e86770506170482b53c58b0a4a529e1c45900fa21829e0c467015244dc48241b1a16a158407b81b09c7f116c71f8807011200040028fcc92b3118c4ac53bfa04e3d02519c893146622429dec831229543e6224840721f11f3622f87cca77719dc4c18abaa7730f147a253b7881a4eca9dac4290c7d4ece359859322354ec616d805700aa0f4a95cc25f0d0e180495c50bb88b642ea9d7c7330e723d127dec0131f794c3e12c930e9efb3df47d586a31ef13df634d86971ef936ae8f98dab0cb5470620f841b22fa47048ca465b8d0a171430084530cb54bc69788200a75b19b49d5c3b30f0925c637a89710b793c1e009801b00e538867838e20a7534a9c14d53a7858e29929d2d39d202a4e869ce93a0a73f4e9480a939d273d4e963cb879f0f22354a9d1c3b105414e863d58d9aa73b1ec43cd939ca73f1e5c3c78d4ea73b1e9c6cc539b87624a8a9c8c78f0f3235129c5c2c5066e4c0a7c4ce1f1d7a3a2c5858f8892bf047c206859500ee257c188833f09da) (ReplayFast.packedGroup 6 0x33c0f383ef0db21b3437986fd23ea1e34049816d0a1e162c87184390fc609f482c806d0d7e192c13e8b6517ca33c4484861d1c2924265e28c0d06c22422049c1c50172024c82c806d07de2d6c43191a497cb2e2c5cc85ed17252d966058c1d0bda2fb25adc7e113a2357a50ed311074e017400a80d5076e03d40e2912b1026033c0f383ef0d9a1bcc37e91f500822d6c3f18a0f015e2b2c5b28bf724d23d0479e861117ca1afc79f846314392fde2068abe97cb1a0c79d8559239a226c41f81b91da12d965078abf099a402c2a7842b16c72d747cd87391e992d766058c1d0bde2dfa5adc01503ce033c0e291f510261bf402086f307de1f8426e858b015e45bc565c1ed01292afe2e68ca6941f140429448c98fe20e6a456c4430c7d218e20d841f0aa110ae215886316ca14bc5ad48638a6214cc5fc473b853222b414d40d38666034c01691f5008204920e0c1c10d770e9c0cf40c98666032465941e78666079a309c6b9091117ce0e682008a5b14d4081442b98062fdc29a8b5c88470f445658f4087a31cdc39a8f9c846b09847a64015802a1bcc40941f783ee35ac6b385e10bf232c200ac0150dfa204a0f8c6350b690056067801480bb0ea49884015802a0b3c655805d14e20ccc11a81f11fc2071409242c18f321e946c742358e7607041e981cd0c2507c619982ff0d9a00541678cab00ba29c411a81f1024a0f440868d87203d07c600a82cf1956017482c82351042010491a81cd26220f4c1d483d1081a1aea00ac2351956017416b801503f246240f8423583e201741648235058217d497042c1a2a62dea11ac3a5043a4c4210cc5df182107de6b58d671b22179465b41f1802a204c37e8c0880bb005465581f300ba30220f3c1c5038f033c092405d995608f40e381f305a20b2c0f3823503e2005460385f300ba2f920e3ccab03e60b4400a833307a23f1496740159956005411a81c707a24efa0e3c0151956079c11a81f1047a0ccc09280c905960b14168805d11923f1412589d107520fdc305867d0856119c55f405d8666049406484dd081e4c9402e842b08c22afa02ed3250912108c016805d25a24efa057c0cf02d900566b081c70b5232ac00a81e905820b3c38b81dd015e034c10c806b2622017420783a7141d07762d48f8d195102be0e2833305fe1b342d48015059e1c5c6b081250b9a0c4c05191a10b92137443187e30ef2068c035840d1956099c0fb81e904ca093420181c701ea00b46a480a30b520a940ee80af1d2107760ee8eed16c639620eec1dd1dce14b473741dd96c6077471c852d8d3214b25b1c17916c6179c5b04d499c4e37f47118ded1a92220200ac1c51956362400a80470c25362665585a90402073482c8a71038a20841e9873b23420ea41d29367019e21749af86bb8b4a358c8a880950d76106c21086809ac705b48b581629ac3358c6b04d87881e1ac42e44d858f1e32926bac7931e89358e2f885ed16f935865f585ef16e1329e653912499670bfc36780ba9957033c8fa4ca7994e175c2f885ed1965329e65385e10bca32aa653cca70bf2361a6afc8c91abe35846c285f31b0d35862f085dd1b11357e6b18d5f0bb63582464c8c917ce17a42f68d90992336346c587931ae9086610c8c909f1b17bc2f389e49953279c59685eb16211c5e23b8fbf1b121c5c6c34c91843e034a410c3a31041323e39c8f38991b32346478ca91962175c6484ca98bb217c46b24c8f991a32a46b085e51b0932366478c8d0bbe17dc6af4c8d991e32342ee8ca6991f174c2f585e9191d3c0e32285b4904320844094ef780b64642410c6cb069902be01b90d710162084057461386660bfc09286fd2469034e06992748427084c3094ecb87fa1fea735c405120243ac8ca4e5f8fbe152a724c66d053538f63998a149a5f1d447a24c5d80fa3f5c430809b09de458a62dc461226531560bc90f68d1f014420292510d1e41925f8cfd921092f263598f40978f11548ca93c7096610c47f2407980ce46f42ef80789777177c7fe40cd8c0a02a4149904314ba292c33e80cd0c7d2c7e028845520ad2c1e2308ff493b700f404a48c182f242ea310c68f0c411fa60f693ce8ca701b419e82c70491184e107802c89731c8c3c1438f8d52446a0f1c2e5000d077e10882a083bb394c0518f728367020c2338ff6830f3e340d9818d030e276a0d9cf8d023e072c58f83d100e212e44ed412b8efa0ec42a8400783c6001c0ef40e183ba050c0a7804302ba42bc070838f177604ac39a87390366194c7b093dd033a01fc7ad8e4902e613dc22887e91b962c1c5b0861310291fa61c780e102561ce40ae87350ca63d8420691b48ca71ae47b041dd871e038409587390e6a05748e284610146077435c86b11bd23c9c1458fb483bb10f424485931ec106ce1c780e102561ce40ae81431d5d04ae02190af02ba050c070838f029e3f3c5dd91c5025610f47ae8737178e3daa095c72f049a111c22f845d08c206747598f5d1e063da47b18e4b0e6e13d42ae81731ed61ae4095917d103222f429c87690b261fa41608c5482571ae45e48005001a05cc1418653117623044188841107e2074095909d06b60d7c6e681b303ba03d411193b100dd194e0b98652979305cc8289073106222ec329c5390ca6164c62e4bbb97763b6a5e3c6b926a52eee39c8ed6871f)) (q (ReplayFast.packedGroup 6 0x32467882571c110e7e18b91db22a90e3622e8e5e831b1654206848b023e01dc0c3861b0d663d320c3c595081a122c246811f00ee257c077818d0d9e1b348d381e9030e12ec4e885490d021af438484ed0dee06f43f34187881a061c25d4301871a23aa0c6c0ef0b2a103424591cd2796063435686b326520e7c38684c10f9e1f7418084b71556270404384bb0da6449c13e8cf11e9a2bbe486813b05fe333c79c490d9d563d24486845308aa396a4e0c4b70b2a1034245818d0d6603bc3569329073e1c3426087cf0fba0c048e68aab13823d32555c43915dd27064e089ed829e38324e0c11f081a01dc17f89c10262060409e823704fa334470f49c18b2a10349e5816b23ba24e621e824d090a111c755890d1f363dd47478f9f1caa02c4924490d80fe13d47968f3922063d3a25bc3010b2a0634206848b26521acc0b78155027e05440ac808f87963834755808f1f362c2c747408f89ea023c73f43cb96b63d32180c11f0b2a0634206848b073e1f743e187cf09821c3499486b30d5a1e34077848d239a4d0403b81a708d2017c295845d25f646ec0c1920d096e092c11b8b1707e627b42d3830102d61b5c1aa87110e5a0dc41e587f3871a23ac71443cb99a62e741e58571118a230c3f989ff0ee20c141848395020230c21e5cc3319aa338467780bf07950e7e206818d2652165424586b30f1a03bc8e6811f00ee3ef44af89c1034e11a402f84ed0926469c51e84850962107421e84bb017a00fc2958183241a1524109823712721f9c0a88fbf050240643888cdf121a2e743b8839b073e3312486c90b121a1fcc46380fb0ae230ca0c6c0ef0b2a1034245811f00ee3ef44af89c10b6e13b424991a703d228f42428bf9097612c420e843d030e060c0c6803f123a08dc1098b170d7a4efc19b8a9f0eba0544555828119a2337c7a28ce599ca33a24d3c595239a0c4c18a81cb134e0ea430d91f50d9e124c9b951f58976469c2a8461b89ca186c2754a7b87460eb453d51db8082090a8e6c427083e1212543c211150d46e66bc8d7b0f4e350210fc5cf209e087c59751938ed6115c67ec5c519fa1fba6c1c25121bd36066c08d830f4e351a199c6ab223d071e19981c6a3231e9428887149a170cf419f84ea9a1318bc31d843699cb3424673878f19c934263cd87951a1133a66868ce90f4e342a8c4c50923a145fe1978337040545f68a98644a2d71b2c2da51638e7e1d2c51151538e8e1d5c51150f18d52191269dc4170c3d34ae224840721d9039e07384ba99d70e9c0d1487599d634ac1b18d3a889f0e4443a409b889e026c8789256a20b22c444391050a2944ce27893c2a24b15f4946511b8586281a45ac733116a38f20c3c581030d3f463008fd09fcf09647f388d511ba3f5c4088fed000246e287bc53905061da433e4621880a1882865d0c121e2493284ec8e32325419622e8503086d2da61188b68a0b312045ff50578d5a2c0a828c6910462480280fd2a7033d3fbe21d8fee8dbb012c8bb86dd1fd93f463428fd0a037067c1da86791fef19f47f9c5a30b993fc63b187ee819b117c35b843b019a2c1a296c04d24ce019a0d5c589160d02be28881ab0f2602ba291c52324e509de36f852d04ee1c1a7f5c33b0e1d3f961d48aba950f0ec45434fd98dce0d9417448ab870e215229ac0dd02010e8629a83a10a5a48c4455890c8de71bcc90c40f18de60cd418040eb81e203aa7e2c2cb241103fe06e80fe9f7f0dd48654d9781b20bd40b44d6d8c961e34346876b127a35b46c985e10bca365c2db8cba9f1b13c41fd4f07a3b618fa2cdc60108b6166a77cd215100d3b9e20693549c0310349e64acd88ba2b326c8c58524a5363e2788559236128a63bc8a289b1b135426887ec982317148538c110bea303a6c5c76b0eb136262ed894e9b0f4e7c9d28d568387070c0534d6b806224d26b3c05124a135863c98a829abf0a6c5254c9199062a0c3ca87a70f5a36025d5c29b255d0b061608c9097532e845d487991755352621e91fc98f30a1422d91fe98e731cc63c835f190932ce2d68b76981710e46054cab929632a64a385d512a530365be8b790baa2dda605c40d0b1212125e6c5e116212ef65de835717992fe62a483b501de1e1c36984ba97ef0e7406d85be97cb15942b48ee6978b19ec3c24b6597fe30043c78c0296c71adc9498ff496b73cb412c8e0c95bf4e3c1f94239862608e41f84acb8f1e2e021cbc3a505920fc21a2c397068928761d487c707e126f63928ff292131194035482190423e72475cef904a63802410c5ad1e3110ce219842d0059204e2268f4c871b4c3c77c401586f200520f4c43b1379079e20e842f0c8d01ae02d80a6802b0ccc00a806b062607141f440af8e2614cc1d0917e812714cc1d0923080d7024c03580ae81ab10948fd40d390c64f4a064cf2b15be3d02057c1c5246d01ae04980c9002a035404080af088207148958813019e079c1f786cf0de647d4020858b21322bbc216806b01a607a404a42738c3a3d32035c06b263102be00a80af038a0fba057c0931272033c0b34093a6220e9c02e8015104203540498421086204e40e2912b1026033c0f3801307de1b2c36686f30dfa47d457780af159641641398f070c1e137426688eb08562d8c79f4093a6220e9c1c6805d002a208406a8a1d083e04e40e2912b1026) (q (ReplayFast.packedGroup 6 0x31fc65a831d0f6a0acc33f4a0b8bca364c6998d4b063e0ac43d083630cff0e5450582e889cb02940238041008a1bd433f918709c921d62ad91b08cff0e0457784ed038a05b2272c0411bb601147118017002218bc31d88751e761d4c3a391d10cfe13948f584e290eb01046ed80a503f6011c02280170022004c2d8862f0c7618f437a835510ea30448e8873f0e423e645f2855b02d63e4c0c1932a98230d54711867f1ce6127233fc4b3092e10dc223914323b221f22afc017002216c4317863b0cfe10dc38e850323a1146628291d0814b18d431d80a50a4a07d42af81f7175201048c38635014a07d42af8b710a322fa25d4c48308be29225c1d1d11362420a2afc525014a1d1402081f5008a004c2d8863523a226c4841855e96672ccc2ee8c8106c631da599cc7f06c631d2549ca9318da17746354a938bee1794680455f8ea2412c187848b230e33a47a38a930abe0d3c7134a939c5a241c6f248d197ce2dc42ef8be88a3317d45f5434f9f26241c6ef40a58082005c00885b10c5e18ec37a80a501922bac21b40a58c7618bc008801700820d3c2138d5d0b6202942e88447002618d420187450ea20b548e889b12106127425982830a32220c40e851f1526377c6f2877ba536378a28fce571cba4a6c72d4519a0da450c8ca8da8869f18d431d862f0022005c02085231349029605286350c7a07d416b8f2c8193118420740a58c7618bc0088017008202942808d5d086e0a9400986350c7a01141a787450ea21d6c16a81f523a22344262840f028211841f7877b1e8a0a7428f8f711b41029615280130c6a1bd431e863b0c5e004400b804500820d3c3a8875b05aa07d4017800f0b62032480e8313061a146457583ef26060e9c6ae858d0b9602921a7c7450b621bd426a91d115d6132c24e40c98eb61d141a7863d0c5e0a9431a86f50c76004400b804500821d4416a81f5005e003c2d8851907de0fac1878aeb1aba16342e5829b037a029605280c90a3e19c66ce8c111c2d147e12a8b9716ce0ab45c140c99e8a2ea40648e508a331d6c31e862f0c6a18ec0088017008a01040fd87450ea20b540fa80130ce23d143bd85190a3e13144dec49d23a11dee95f877b137a0ac46a68d410f3235424decd0519c61ecc67b477ba57e356c64146718a3a14946ae867104aa385c70c8d9d0d220efc1188c808ce319c46e8877b046231841ab8c648ef7337463182b519b519c695f83bf19c50b56338871b008e010402280170022003c2d8862f0c761bd48e8877b137a35742848e5f15763f941da83b31666011c0fa863d0c6a0b540208dc71ee23a247268eb91fa63dda7b8c23123d1356602080451c5a367c70d86a31ab1397e3a9875102d5357621b845f081d26f638d8047008a004c49e910920761d4c3a887f5a65605aa3bdd065081d19c63bd871b03ea16c4317863b0dea18d433891d08ef71c6c2d8862f0c761bd43bd87810ef235723bdc62f0c7607d42d886f50c6a1dec0fb87bb20960c34810477b802e004433f89bd086d19c638d86710fea24f43c5877b03ed19c60238045002e004472f87530ea21eec0fb8671086e39ce284816a9cbf1c6c6ae8313061a173482581f69c130c4c2e689829abb447400b80110f0a26f488b4d5b876e32ec92c87a109b64daa6acc635046207d45bd4cef81b24dfc90b4ce99ab229742544cd58b76099c2da477b86261dec2e54c798d16096463c828500023ffa5f8cbf11231334e22e848b0912132c9794cd18c721f3c3b34a87867a2a1a662c71b0dda1eec3af43098a5e27fc811923106124602619c3a7037a0fa225ec33705a212f25fbc37b0fae0cbc164930297270edc34182b523d12c5e3908764913f1bbc2da45bf94621e9c51644a58a0e11947394393874e0e9452540db81b60e4c2df40ff891e03fc44f84a495ef1b6c3d2870694c30de45304aef8fa63faa555c63d15ed2a2e293901894f704c41d68fbe8fd30e143f44a1983da475a4e0c33705960faa4d3c1c51431257e19b82cb07d124e6197837707d124367b8808c91d708c47014865a79244b2427c86501591f7e1068bf68b4f087418c45a593d24b5225bc677043a19f2254cd5d1916177c6ad44a784d24772246c5a50b9a0fdc016439fa41614e20e0c0e303810e3676c828508b6428a180c3bd109d08de1288e0c831b03247964187811e3b4a0c0d1df04224562064c2851e9d023e064811f081a01dc2ca808f2006122c0e582d1134e2c5c038804104860c5c21d81e90d6647dc30d83eb09760df41c086cf0daa16ec95240c99e9a047c2ca840d00ee023c801848b134e2c5c038804122be072c16886110602165408f808f081a122c03b81cb05a2400c4d38b1700e2457c020861107e609ec5c985ad1df9023e2ca840d0916473408f80772796061c2728d0b09d6186c37887cf0fba1ab43599329071a0e7c0c6808f04860c4c02b81a522be050409f813105020c04577408f830e0634206811f00ee1654685848b09d6186c994839f239a0e34356824b0d661f3c27286f10fbe05bc24693412796010411b8a7b03021cb406485a70dae129c25484b702aa023a25bc2ff02d624e410240c9881a165408f848b00ee061c68584eb0c364ca41cf823714f606040c691cd071a1f7435986ad0f9e05bc9e581f303de47741c580c9199e24345458f888193) (ReplayFast.packedGroup 6 0x391c7a7868f1e8d0406135842f083a12748a986470d561adc0158017182219240fe82f107ee172400f8c630202100c7f0420b93961e9c4f341a996421e9c546410187ee17240808b251672178c4f5410180be074c1fb85c9054a3d441e78ab91642279c1058221152a1eb4192879515fa08cc59e918d098a137442389b515ce263481980df035204021e7cf510f4e088454685e313950886015801f07b60e5c1e78221164e32f2631c40f230e31864e78ab90bc62ac2608cf51047a479c1688be5881e461c5d4ca7915721e9c55e4b338e3623422b5cbe51f2215ac7744887910e2cc459687a715212a4e5498afd16021e8c57c4aa5885a00a40dd938295272a4c59887af16712a4e3d487a51659282e08a80d8937b1c6c4688b350f362cb24d2ca430f422962468c8d10f3e1ec459e48d1953a1e5c54a4887910e2a643d18a94910f1ec43d58b3890eb1ec457e482d92a61e8c4ab47f9a5321c6c8e847f582f241fa3ecc2571e891dee217841d22a643c239fc9d112951c7e2f18952899310b421284c88c770fdc38f89e10bd617d4584863b16411c7e1fb85db0bbe174c4f3863b13b91bfe2ed86c58bbe279a33fc683085e109433d8b21057e19c62fa89e08c9b0fb418785cc8c771bbc66a45f793a2272a2eec01f084a446a2afc41d002e02522a1c6ff0605147e0b890ca8a2f0d641ab89f289cb17d44a944a9883a005c1be8094893b10bc20e826b22f9120e11180f500dd11d68c392ca888f1bd42da440b81ba0cb43fc870685c715f458342d5a10e29120fdc43b04ce1adc32241f588761acc24e40c9a3ce1922052c4ad087e02dc9159098802318d405281fb08ea1cfc3a982d5008e0114009801108161fac0fa84d5099626f2008c0c908ea07ec0208045002e00bc00885b10c5e18ec31a87d90fa607d46ae85c90ce107d631a81fb008218ec21389a4819311d43a981fb014a011c0208045001e07d406480a702da05fc0b541f588ea1d4c0528047008a05b417184750ea607ec20181f50c7a18d4879844709063cb2223ce511e560d3e118922285c70b8c23a8753008e01040fa863b0c7a18d43978db11bae246440688b3069e111c6ef8a271b7a43cc6e98255172e1a943488ddb082a378a24ec599249d120e118825516cd11d623a834f0906127425481fb014a0b54020802f0c7618d439784890806032422f8a4909ca147c28b929b1f3e13c443a44e58ef6377a254c63b0c6a494a24ec34f088e18d4241834f05aa0114713849d08be292424fd29b1c55127602080451b3e011c6f7862f069e11d400b80110c7610dc24e8df31ab202c4583909d1bd9120e02284831c31111e00b80110c5e18ec2234483869e0b54020802f0c5e18d46f28089100e21ec24187ef1f59127638f918888eb07ec0528047008a005c00880130b6218bc31d86f50c6a0d3c23a84370e3a1d848f8816502660dd4995434f83f6010420741f794ba07da0fdc49d0e8e18d40fa81fb069e004c8e8855f03ee134c841449d808a011c05281fb069e127400b8011002616c431d86f50ec21c7439085430fe912763a9858702d90d3e0fd80a5008e01141a787530817165c0b6434f869e127416a80410b6218bc37a8635090617242048de51bbe35b46f1434f881607ec2ab80a5008a00bc397834f1c4512762058045093e388c31a81f503f602940238045002616c47ee93370b9207dc26984c70b2a12740b6874723a1127e20581fb0aae0294017872f069e18d40fa82d50b6218bc24185c911a10d3e7c8834f1f25120e22f844b896e297433b440b83f601040fa8045005e18f437a86350896120c2058be916e21a8435285f517d61f4457782dd1e6d120e3978482889702940228e25014a01046ee81fb0aae0294023840b1d1e3e6c2258434888f419422e871d23a10d3e27891b083f707ec0208447093e0b8c022802f0e5e120c0fd8447093e0b8c02081f5008a18ec31e863508160d3c71384f10ab2112c9388aa5220a224a1a7c40b08d20d3c2ac9271095222442e09312893f0b5431786350abe127a223c1fb008a111c88689071c55111e0fd84690082461c22344839b3e363c6ef444783f6011c02080451bc6444c6cf8db123b2224a171c0a51e9107ee05282d50c5e18d40fd82e3088e19dc22f8f90888f07ec052863b0c6a2ea47c842e383f6029416a804103ea18ec31a8a491f2237747cf939d159a1fbc2e284091caa3e6c4418d6909522074299924a83f70b540238041008a18ec31a81fb05c613c47468def1b62120c5d4845f00f6111c74a84090fde171443e8d651ad2193444342e3808e18ec31a82e2893f118c33b42e39d1a2b3474841fb814a011c0208045002e0044317863b0dea18d427284b1092a10dc0fd82e3093e4e74566845f1c4e377c72b851787923e9224fcf931c46376c23284631ca63e5c1e4c5c525fd0b8e27280450c6a122c278849f0e5e388c93d851683f718ec02386f5014a1394258849305aa07ec02081f503a618f431a82e31752461a171c1f71526304426c8aef0cfe1b1441685f70bba2ccc63a8c7f196a325c17187b505660e542979241079120b663085e51b2634cc6a58d71188e0c7c3d0852f01ba01840d7882c8cff19fc5058c6199620fe464c44e58c6a122c2724c11982235dc2f28c9e982317dc2ee8c9c8cff17dc2ee8b3318ea)))) (q (q (ReplayFast.packedGroup 6 0xba4176831f03ce02b40158017040a17041bd87050c750bb6056831f05d217040808f510c7209c417687030baa177411c8b1509021e9c360870515110bb64a982ed0ad60c7c05681ed04e218e41748f510b3a2c5452387ad06ca2bc479d84db080a2ab22cec31f0b6e1b6417680ad03da18e40e982e90c223d440158017003e00a42eb859d0b5e23343fb873b09b6255c3d689408e771cec51d88e9863a3f62176c5c1063e02b413881010ad61b0438281ed03a60ba454a8a890bae16741764705a716229406a42ed8202184421784250b6e1b6437885af119a1fdc17681a127161a02176ca3714f229f417684e112dd15ae0568271063e0ba40808f510d520afc58e83bf0e0a15ac1f7808f20111cee58a85d715791c162069009126517762ea8af10f4a2c5225eca110baa2812056c2e9015a32a2190c42f084a12f419b83970d0108e611c8bcd155908e62eb8c10815b040418f824505d23d44217841d131e0cfc3238243015a1aa4047840d057e08e419083c50ad72a242eb8a788643171477740ad867e090c18988cb0b6e1bc436586d9131e0894122805f0d0617047a8841d002e007c21280290d8203543c390990e0a1cec4748a470ad633bc4c085dd06422fe4056456b823e137c2b58af091d3175c51d88e912e6047c26f856b155123a602f8017005203d4677914106411cee55085d715911c162db86f10db20894122805f002e007c212802900da281c6778917125624ec190c321017e3a3471c80ff1cd517765238ac913022b741908704863f0ba4080802b002e177431c873b0bb2178c2f28b1516222ab411284d50406291c564831f0dce23a420784cb09c2017c56e8705130123a62ec8ac90bca2ab458a842d083a1aa424082bf15e214a411488e88e7700ac00b89dd0bae17544e789e709aa089410189c513a627ac216841d002e00a426d84e10a52276467789610a2202fc74745dd85d20404015801703ce08042ee873b13ba17544f382252096454c4e2833b03b6272c1b18f0e8e7717642f18b11044a412c523833b03aa2a241588f088bbb28142ec89be85d318dc17485dd0e3d1c1605f80fe86d30a9c79642e98e7607cc2d981d30c76479c31a86370b823d441fb83f513920354501892312ae254c4958927125e1b6c3828369204a48f417449c99ea219b44ad89570f1e254a39dc1010c76479c31a86370b823d44217841d002e109439d89c90d024e2c6728c75812a4b0470f8e1b049e38124e4c8a512ae254c3d389328e770fdc2dd86fd206a040431d91e70c6a18dc2e0873b1ea200ac00b801f0052255c4a987a70f4a24cc4a084bd0b02403a39dc42f003e109434089c90422232c14b833707160d4c950873a95832ae455e878f1581286e2df8a1a857f17147bd410182020afc31d4c6b841627aa38fc71f123d31862e28e2a963b17147c5463b8b8a3d3a080c63b020218d431b86b707ee0afc2e48b1d1ea2479c16881a8963b2c947a88017003e27842ee8b210bf21e945588af50cff103c26e806e8bbb0fdc01580170c92088637785ba820318ec1fb82bf0b923d441108b0902020b3c1668639151a27840d48b250be21eb455884db15e9040600b810107ee0afc2e4863b044242bc58486b703ce28242ee8995164217b45588e0d081e08f49cc45dd94122c24015801713c208040eb93991c09088631d86b7057e10bc20e867f0c8e1774110467f8c762c7435b82bf020218e4630867e98c713840374c618056005c91a8201081e461c4ca8aad1823175455c4b1d802e42ba33fc67f140a1b169cc8e0c8cff175c2ea85d90442028c2078ab9131e273a31dc2bf07ee1724217841d0cfe190c31f86c50c762c342ea85d9165a26544f2463b8ba618ec2ed899516211b16217841d057e19fc321863f07ee172458e8b090c76179c4ca8b208cff10bc20e8f51057e19fc3228101058e3d4415f867f25321b14064c02b002e0322593d1e703f91b167a882bf07ee172459388d118221b142ed8b3c8d8b1e5c36282c5108e28b2608cb210f2e2ca2362c7970d892c9e7a882bf07ee17245968b1d166a1e6c548884714560b1424e48478cae3d3a33fc3f70b92335431e86ef110e0b2c31d8b2d163a12762f189e4857f0afc212842f0d5610741fb8225064a0c3c19f870b0b9a288c1e786770e363c1a1e7c41d07ee0fd495585bb20cd0c96217841d20961c3c377863e857f109421786ab0202107419285c10cf619dc1e785df0bb6174c58882bf13cd0f3e21286ab064a1704080842f0cee19ec20e8b2d0baa178c58689e5057f0afc1638332864b109421786ab02023d4420e83f7064a0f3c58e89d10b9a07741878313096e19fc58643cf864a0404212842f0d563d4420e83f7093a27442e681dd061e0c4c25b83cf162219fe16381fb110e40d48078d9107d91276212842f0d56107433b867f06660b1c81843cf9ea21e8c2fa89dd058e27aa192cf5102020c943508f46864b109421786ab1ea210741fb8b1d13a217340ee830f062612dc58682c71c3a2a4c4439035202216041f642c7885e10741fb8025084a2b4c38d89c28203007c212849d0d6e1aac0808325058e281c11041a983522c92192c49d0d561adc1e78325230d0f3e135842f083a12748a9864707ee16ec37786ab0b921adc630840f064b028c1104233942228242f189be8443) (ReplayFast.packedGroup 6 0x1bf42de4637803e10940538a070cda46321b4c36912ad0f3e2eb8b2486d302b47a8802b002e0fd43b386ed070e0e2431b863b040a0f3c3cf8369161a291c5788a05131e137c40989dd1302056c0ea84b11cea02fc5644369870e0e2401580170dda18ec102841d06d227cc04a881286d31e7c1c383890056005c376863b040a1134506898f06d226fa226c1db1df90f3e0568767070e0e2401580170dda18ec102875d0e36285c52c844d163218641e7463b87ee16d2226c6ed015a1d7438d8767070e29641c48a1700561c0c7a880170f6e2cd44878f4d131e22c432489ef089a07540a48ea522ba3c6231bc6ed015a1d74015876707121c6c7a8841d002e1ed43d08a17166a3d344c78649012a11322fcc6ed0e361d722fbc42f084a15ae1d29364879f076c78e42f7828605140a383ed24360e8c9664273859e0fba0d0c0ad04e63d340d084a906fa0bdc1be83791e9a12a416892ab089a248a1bdca11137e17bc50242f796b6248a139c1a107020dec7a8882d085e0f3c0d0837b015a3d441fb801f084a2cc459682730ad61e3c2da82f7014e2cd436589d1138e0ea45e2456b9ea20dec54983cf015a0fdc5988b2d04e61e3c2da8b350d9615aa139c27314190f3e1be81a086f706841be8feb0dde08940d084a9015a00ac00b82050597204c4914273966209cc586428d883a109499284db090d068614681a1083a005c1678095015a1794491423387ee0dea0d0c0ad051a1af40d0866d26060cec1e782cb07ee0c942e6827d0bca08ca1e7c3ef1ea2055c4eb8767079d06861fb83250b9a0a3405686bd059610bc212868103420ba638f894a85970fdc4e8870505a21af2146c0ad1ea210741fb8017084a17e44a785ed264a121c14689d10596136c04a85e51422176c504428d9ea202b44a785ed0bf20fdc34b868d1f520ba431b85f707da0a3419d85cd0dfe252a31bc41d267517e60568f7d129d17de21783f7084a0ba4326867a8bdb1a5c3508f948bcb383411ac2351e710da61b48efc8b5f27ac55e85f116290bde1fb802b002e0fcc2da82f703f915ae2a2900e893b40b423a43cf879e1274582878f160112763cc87a516810f3e59c8b3d0f262bf20e1c01f084a070a1ddc6f709610da678b81d503ae291a18fc7ad0f2a2c12163c7ad0f662ce2080c10116721ecc58042bf967a1e5459c42a7876a40820f3c18d1c8d07760ee8f6f078a3b920eec3bf07823b82080c7a70f5a2bf2056c10107ee02b40ee81e7057e18e431a82a7058e0c7c2f785ed156227444e742a787ee00ac00b8b21162228442e489d10cd2279c1008a2d03ae0a9c784431f83ba0afc31a8639015a0404217841d07ee00ac00b8025084a0b1c2f7831f0e362b4c8a98855040a0da41bdc6670b910da620e801718ea282218fc6350c723d4418f879b0f320bb41b489e115ea0dec24080d50d810dee19b802b002e2fdc10288ca86d30fdc2e69153064b0c3c803431f87ee2ca44e889ee85db0fdc2fb8a8c858f18d47a883f7161217242e6866722a60c3c1898b1907d61e6c54442bf83ce077405681011ea20fdc15f8223058e17242e686670d520c7c1928ac1081e0bb42f78b150f1e2c62176c313061e3d4400b801f16722cf43ca82ed15290c962f885f916210c7e0ee83f7020202b40f382bf058e172435486670cd217341118f510c6e0c9459c8a2d167a284415387951ee62a54202831f15710c961fb8101015a07740f382bf058e172433486370b9a1aa433382231ea217e4560831f14360da4672431f881e0c4c1878017003e0bb681683f0858f088c7a88017003e2c8459285f90f4a2ac457a84810cfd0afe0f381dd015a3d444a583f70b920fdc4e8866713ce27ac3c789ee83cf07740808f51085e10741fb81e70b9227442e6913f0cce0eec18783132096191c15f82c706fa0faa163ca9913962a2454e85f10f2629e426d8a84857f089400b802b04063d4415f82c7162a28c41558f0903b22952163cf510f5a1e545828b1909b617c45f742bf93d61e544f741e7815a252a0eec0ad02023d4421783f7084a253c351868d1ef60774192830f06761c2c2e68a230cee2a3438d87ab164907767a8894f015a0fdc15f888711a2454c16382ed13a207740f38a8885db2c842f38b08857f04047a8894f0d461a347bd82e90d423dcc05683f7057e0c3c19b85cd0ce22c82174c42f07ee109470442bf82020fac1be877a815b02b418f82ed05d23d44056831f05da0dec2e08101085e10941e786a30d42176c15f8f73152a2c444c1867b066e0fac108877b03de090a1e7c0ad063e0bb41bd85c102022c345968a91066e0f3c7a8842f083a10943228b3103de1e3c81a8243166a0c4c1088bc4879f10bc2129153058e4e2c2258b35108e28aa1bdc6ff093a2cb2176c32505da0cec54885df13950c7e0568f51063e089419282ed0e160f3c1bd856b0bbe1eac4ee863d13d515ae1bd8b0d13ca18f42f28b31156a1eb426d8af886f7174c2ec89e4863f02b40f382e98baa174c59641e7876e3d4417481e685db0cfc19241e787ea2cb44438b1103ce2342174c3b71ea20fd438187b10f36221c5868b3503cf18f43fc40ad9ea200ac00b82e9063e02b417681e7040a265437c837b0ad616bc2ea879b1632177638d8a228b5f0ba418f82ed03ce16764ca89528ad72a542ea8a8886f7)) (q (ReplayFast.packedGroup 6 0x2b43e183f713a217864a589370bc2254a333c28d084a007c50382110b56256a329c933128206bc48b464d8f96256a324c7f3124518de10893a2844302b41fa80ef097615fc96d41ef885e10741fb82210dde07bc781461d8b324c92146c28d015a184c30e85bf08e918761fb828d13a2252c0568613129e08f42ed85d312a608844a34613883a005c35a86b9059a11d44918095047a204a146c0ad0c26254c0eb84750d720a320ebc017003e075a309c0ad123e17bc2fa894e8bdf1c0c1fb86af0b920ba20ebcc6300e507560e981d503ae24ac88a89468947135c266893b127e14443ff84a3123602f49a645e3933a0d7c4cd45bf8b264c92110c3f7044109be27e826e8b5f10c488045ab87663922184c7930611060605181808b530fd4832452184d644a2263c4610c2511361b38d1e84171e7c10540938f26024a1e7c33b14390ebe2309146871f0844329436988be0e3a1a2c6ed15dd0c7e1d4930485db11549e342c7884e47c215fc1bf272509be36988fc8473016c4b3420b8d064e82104c0332509076601a8a4083530fdc4e841a183de0fca080c1731d69036e19383f701b61f7c104894b13a2247a064c5ab158502b60d4820b03b2074c17680c9034202b47a883f7020216d436586f5110e3d3411c8a5116720afc39a873111d24eb442985bf10520d145378a77075e05341a94239815a3d4408083f70b6a1bd433341018352082c0ec82ed019206847a883f70056005c10189d102021e9c32487b307ee274429285af089904060d481d90056005c102820304160bb406480ad1ea20404292838915fa178c16681dd02ae09f2080c3f703b2005c0d4802b040627441058b21040a0bb40d080ad1ea2221c08082cd0d86120411c41a984160bb406481a1015a3d441378887058e31ac18f87a7057e08cc0d483690bb22c421b4c3f7250d0c7e10580ad01920c7c17642c7815a3d4410580c905da09bc7a681d903e607b416387a716221874508420b83b202b4015801704164d0c165c3f7113d082e1128f5104160bb411185a923ce0da40ec420b8596076417680c91ea210b420e898f044a16dc10586f1059a14a42c681dc85970b2c0ec80ad07ee00ac00b889f25e10b2e0ec82250416098c1e780c9015a10b420e82cb23ce0bb47a883cf03b208941b4c9570f5a1eac0e980c90a1e293457c8b0d0dd223a429084c710b22b3c57288a1091e1282105c02b002e2c9c10241d981920764105921702be03c2105c1d905da03240568f5104161e9c18fc95704df3d442928387063d082e0ec82ed019202b47a8826f0416149418fc6f9158e16aa137c1610706204c508420b9ea202b47a68b390e6a3ce20ecc2ed019206840568f5106d209bc18f888702023d343348b3914a20afc30e8735142218dc1058f0f03b21934635420b82b2057c0a68161272e17bc10581d91d9e3a9470290811c8919a618f8f510ccf0bb43d389568bdf0b3413d431f84de0bb40648f510a4a0c7c2f1887515f1178e3da87b316590c7e7a882ed04de03242928369015a0fdc1fa87490bc61ecc52885ef03b2076c18f8a110c9b0b34140815703b917be2d58f0f07820d5c7678a6f02823f0a2f1cafd0bc617bc4ec45e387ee27442d7c5d515e916ae2d58b050f362bf22d5c7b30f422cf218fc9d90f66279a137c2ed019202b47a8826f0a4a1bb418f83cf198a16dc4ec87a113dd16a6064852505da3d444ca89e50f6a27621e7c0c907ee0fd43a4431f84de0324292836905da02b47a886ed07ee0fd43a48a23198a1c844d281d91e1e0d5c53387a114e909be1b485a904de0c7c2d7831f157a0fdc4e883ce8abf1354294431f819210b420e84d509b614a2137c36905da03247a8842d083a157c13785ab063e14a42ec85f10466135455845ab89b624dc2f8836884df1b8c3d687ab0a1e293457c84c703b2148457288e9159e123c13788588abf0da437182ed1ea21eb43d580c90a1e157c5268af9098e14845728acf091e128445187f710ce137c4c4455f86d21b8c1768f510f5a032428780ad1e9a1874398855f138a276429084c713a6275424784a1113a228c36487f70b5623a22afc0ad085a10742db86f10a52136c2c486c3059a3d1c20289fa889b2bc43d98b1086d3251c05683f285db068449942cb8b6e1b0c378882684df228425040c9834202b47a8802b002e0b2c0648a990ece0e1c1c4826f03fa081437a897523ce1d745998a9084df06840648a99015a1d9c1c489f9070e28dc4b8844d151103260d080ad1ea203241f98a8910421ccc7a640c981923d44056872f0342221c7a68733152a1e94542878f153a08cc54685e30b8a17846358f9f14f219a424086c2819302b41fb889f1ea202b40648f4d0e66108c11281a10056005c54492f1040a088c166826f05da40ac3618e250bae498453c840d1bb903267a880ad084608940d08a91015a00ac00b8f7d04c6032410242cb85963d440568f4d0e663d22165c1a1015a3d44015801706d2255c3b3838707120b2c10286f512ea26f43ae42cb815a1d9c1c482cb015a1d9c1c4855e8c932c542ea81a8858f3d4459c879b1682068444382c71602284c324864d0b7e0aa43338f2d0cd3221c11e86b117c9199e7a881a1110e0fdc4e881a9015a4ce42f08ba88c9b0ecc33693a68c9302b41fb802b002e080494381fc8c77) (q (ReplayFast.packedGroup 6 0x2b401187c7129e254c057842f07ee109407e40af81ba024e1fb8fba8047255c056806d051a10bc0158017003e10940148933124e253c1578093015e008c0d487c50cf6252c99289410ca23dfc2b08f848047249c4a782af072210bc1fb842512a6008c07ec9d10cf5008e194903b125e008c4a3859f01bb176c4a540af815a0fdc1fa80ae8127249c4ab80ad07ee0fd404980af8ef21ddc36b857f126601b44a782af015a0a34216841d0056005c00f80290fda25040d486f1129614a449d86510a223e0a049c927126601b44a782af015a109400f828d085e00ac00b8029012618740578941035219ec4a5903b0ca224bc7bf8f8506b6156479581591f0502be2cb80ac81270a34770406d92ae02b40498593083a024c2128485081a02bc0368093015a1acc14680ad0f1a0fdc4e8894b1266245c19b87dd0f9609241d6895312b6084419687070e26132449340af80da037420e8093084a1214056828d085a00ac00b801f005210344bd80fd09aa1f0c26588250a960c5c1088a070346256c48b8941127602bc48d40fd815a024c35983ad07ee2744146824503a603f44a5892b12a607cc2ea894681fb02b43c6831d11d2268c477836680db037420e8093084a121405686b3051a0cf4270806d075a091480681d3062e049405e80fd09ae02b43c6802b002e007c0148941127604544a98329231d045647688ef20460a7c25140fd815a1e344a980fb1256005449940fb864628848d440dd883a024c2128485015a1ab43598469051a037419e84e1071e01b41d6897b048a074c26684d7022a07143f380fb06aa24cc4a981a72246113c0dd899681f7069c0dd842d084a153481d878b0d960bfc0d080fb15022b9c07e8a3e834326844cb89b50bc6113a07dc0ad0f1a037c0d085310ae203ec4628ad114fa23c4194870683432a1457e8a4301fb0d9489140fb815a1e347e488a71152268c4628571150a23a452140dd883a024c2128485015a1ab435983f713a20a34216801f01f60cdc3ee87cb07aa0f7c1d6856f014e15440ef840b01ba3cfc1cd8aed15b214cc4d440dd851a024c20e8425090a03ec19b842d015a1f2c2b7855108161ab41ea801f014e077c07e86b30fba0eb41ef83f713a2088406e83f9034227f206ec3ad015a0f7c19b81a708d21e341cd80dc8443107400b824d19e20d8404a8e1312d60884531440b87ea102a2b7c28d01f60cdc05683df186514d61fa80ef81de12ea07ec0ad01f60f7c1ea80fd069913263f8864c81fb0a3404980ad01f60cdc07e87cb0fba107421284850d660fdc4e883f50d9616d4264818308160fe20c1c42d084a060c2a844c9815a03ec1ea83df0695102e25d831713650fe65708ae70baa2b7207ec0ad01261acc07d87dd075a0f54356828d14ca03f21d6c3f70db21b6c37185b5162103f605680fb0f960a341fb89d1066e1f741ef80fd073708844c9852f12f908861cd80ad0f1a088447689ff075a2bd45828a250e2619321d6c52f0a6230cc4dd439b967a14bc57e40fd884a007c50380ad01f61f2c3ee8337034e024c234878d07ee274414680dd92a603744c289930c6e25f206ec0dd01fa0886196870681fb23b447a89ff2046231c25a85710d8e2bd4582864d144903ee0d380ad01261ab423483f7051a0fd400f81cb01f61f9c1da80fd0a5643d43bb818303be1b5c36c8353015a1e341d683f912a61c1c47a88c70ae2250a07ec28d012611a405686ad034e03ec3f381cb044224fc35983f72076442436587110b6a0e6c1d683f901fa1b6c3718b1087f30cb41938a9481fb069c1d680ad0f1a03f41b3c70712a503f606e81cb0442069c056878d051a0fd447788f511a640cc46380fd017a139c258850f02ae05642b9873d04fa2a141b38a00875b25bc4c6896b12ca0d6c227439b842216aa0d2c6e70db6294207dc093015a0a34217842d07ee0fd43e180fb0e5a24c207dc1cb075a04c419f841d084a1214216840d099609242a583170349024e056878d0056005c00f802901f61da4049839b07f2069c2cb87e709aa132c4a0893b127e14bc20541a5803e109418c81a50422281a205c5110612230c2b743f98736199c04980fb0ed202b4216841d0056005c00f842500520fe43f389410ca613542658529127624fc2a585110a5e3bca1fcc0fb012624cc1ca839b0cce245c207805f015a1e34146842f083a1f6c26284d112a624fc49d86db248a102c47680bd017e27fc495913125d2487c32586470d7d0e6e07d83f713a21da42178017003e10944a5893708ea01c41cd8a870d02249c32b84051f2d0e6e4a5876907ea132407383f9127d024e05683f713a21f742f080ad0fc21f7419b80fb0e261e341fb89d1051a00ac00b801f0052103c333805f1296254c4a08917065a2bdc47688f513fe40cc049864d1236249c1d3939b127e14bc29a839b034e24bc1b683e88c6f02b43c683f70c6e242c47891a90baa25a44c081f30dfa16ea31bc713015a1e34049895d0c9a259431b939b0c9625e4297876c8c9b195c89d40fb815a193405683f713a203ec4ad87c30f92194c33385e08ca700ac00b801f0052194a333c06d081d03ee333895b015a1f0c3e488690cd2103c036805f0056005c00f802912a624cc4a08927122e0ca42278af706aa0d9c1b288f5124624ac81981ed06620bec05e80fa8cd3) (ReplayFast.packedGroup 6 0xa44a0806d002a06843d980ae80db3d4400a806d0e821d34511406d802a005c20e806d012a0e24011842d00560fd400f8425005224cc4a080c901aa18e466880fb12a61e343de80dd1256024c8d4872114f60dcc4768a8b12361544493902312761ffc06d893f122e13347dc40dd80da032406a8015083a005c04a80fb0f7a256c0118933071233444a9878d0c7200ac014801f12821be489581df0eca245c49d871103b6491206ac02b0052005c00f8941083a025400a932501aa24ac89587e900de11d206ac0231266253c3da8f51002a005c20e80950712039c06a86ed01b9039e00a8017083a02541c480e706ae03f479d40dd804624cc00a83f707ea3cac36b83570e4224ba064c0231266005400b841d00da02541c482a511be42bc08a92170ece33143768cd112561e344ad8b170eca4c944a78395125e1c44064406d804600541fb83f500da0a9449981150dda07047a887cf0f764c944a7895b072a1b5c8b187430e221c8449780c912560cd417e81a505ba060c06e8946834b08f423a4183802a045437681c11ea21f3c4a785eb123d04560158029002e007c4a0802312660a9400a89530f663d4406a892b0df217743f586130bdd0356011893312a60ca43d98015235223dc41583cd10f2246c53d892e81930d5c43c8f3b1e8221c4344876e80db008c49981151ea20324992801500da0e2406a8f2b1e76253c07ec69f22c63d0206ac01500da04547a880c901aa458c00a8389125e253c3908b1715561bb44a385e712a5039e00a892f129e0dcc157892681ab04547a8801522c603244a7801500da0d5c49587e901ba247c2f5894680db04547a880c9002a0fdc1fa81d70e86458c03686f9162e070a036c0c903ae0fd408a8f51002a0fdc3a18f2b22c600ac00b851701aa1bb41658b17040a01b44fa40d583ae0fd40118f51002a0fdc3a18f2b22c600ac00b87eb0bba1bd410280d500da28342f38a0480db0d8c0368a4d0c32291a06aca5106c62842064c1151ea2032400a83f70f9e1ef40d480d513a2060c0118015085a0fd4212809314f6072c2a880fd01ce254c4ad891b1276075449f40938056005c00f80291282254c4ad892f012624ac46491a8830700541c393cf03e632aa06ac1ef022a00541fb802b002e035437c818303e208020c1c0150df23d443e7822122c6069206ac11503de00ac00b81fd1ea200543e7818301aa1bd43a581a483ab0ca413b41a58fe60dea0c1c1a51ea10356064811503de03540ea80171ea200543de87cf003e05ac0c18233162e1acc24e423382d603242168029154a04e429a84e683ab032400b8029141503567a880150f9e008c37b80d501fa02f40a8834303a908861fb86350b7907564a989231256247c0ea81a283df00541c48a7e83bf035c06a41db872a23b44ff80930ee1045601181db126604544a141db802a1bb40e040fb871225fa064c0fb019207060d08942819300541fb83f51ea21d0c07d801507ee0fd406487210dad03267a880c9002a07043e78952838307040d481c303af248c159894e83873cac4918359125d07067a8801522c609f2064c0fb01923d440e08ed281931c0c06441c1802a008c32980fd2256250c499878d002a0ca40d6893b1256463c48d86df11de29ec4d1892f06ae0bac91280bd03a605b41c487530c9103ee00a86ed01f6254c4a18f5100461ecc49940fb81f6005437c892a81f700543a7816d0dda254c05e80150e961d3c3c686f50db2008c8d480fb064623bc0e989a305020bac0e08a0506c62a220e0c1db124506a601189328193008c00a85dd019106961fb83f50e8506860118933002a1e842ee895a822b1ecc4a940fd81a203f2087c7d704e503f637b80d587ea149c258402587ee00942e440af8dda254a011c0ad004600543eb87d309ca253a049c1a90341008e00a891f00460c7c049895b129603544a780fd0fa602ba07ec0151ea21e5c2ce40d5802a1f5c0564023923e00541fb80fd13a21f5c4c783211ea2254c06a80230bb903564ad80d50f32271c0e1894281fb247c01285f7021e0cdc00a842f07ee007c21287c1223a0fc487a89c701f9043e21783f7084a0b4416280fc8047005437c86f5131e0b441fb89d10056005c45284a906fe454c10287f3097a282200ac023123e045401181d7002e007c037807309ba138405680150fce08cc17440158046005c00f81d700de01cc266810f0246047c27084dd12ae02b43c68115051a1f2c00a81a503de077c21684250a960cac38388ed11de20a446981c1044228fc1848a58838310b4212854b15b22c141d089ad074e07041f4812706aa0d1c0988a66844346441108a6307460db44d34221a0461ffc18489bb14ea04c40e041ef8046005c00f81d700de01cc26b893a83bf008c00b801f03ae01bc03984e112a5075e08a83f7015a11d435986ad0b92252c011891f0bb21c7c1658946835314ac2978535127d03760fc80dc83471b8407d4115929e068c08a89528347008c2fa891e834314cc48d4025885e005c012801f084a00a425b848d0ced045601180ad0b7e075c23a40dd87ee18ea036cf411c42381c66c402380da0fdc01181ef129e254c2ed873e8047008c108806d128e03744a785d3129503761fb85cc804701b4212842f004619f4049894f1296174c4a381ef015f176c4a9402380da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424c74a929d1d0d07ce0fe81df82ae3b4a005cf2d00161a7c2178ed303be43642b741df83fa002c2178ed305023aac22481610d3e11bc44c892503e608146e38f390d3e041c1418f4b03be391a140c44900161a7c23788911fae2264492842f1da607f42558db10a5a0584255844925ba3a2c34f83ff020e0a0c71c81df1d21002e00584ab0951002e005828120163aca140c00b1b723b0c01e842f1da607f4220808102c20a0472089db00a63af41cd85611d820f5430486070c6626c484c439b8d4a11cc44c889b124a20fc1cd8ea28503014485c84f31d820c8c762400b885e07f42b9856f030a002a0f9c561050242d2005c2a51c8e0fdc15284411b8e276c0f98161049a3bf479c8f4f0076002a2b9c42f040a3b4a254c8051cfd10be0ab81fc840b081496e43619122424a140d18308e509de2178a2883fb01e47a440d59ce2439c6d7407980f203547698eab146611248768893106212ac73f811f2296371c0b7836081ab3aac06a8079095609dc0228265050208f4051902d003a29c40fe86fd14c2474c169868305064444723428181aa01e413b815504ca1124234840f17163d341408f4f0d3249345f488930d5e0d643b3861517d909de0aa8f4d04ee3bf412e8f3884ef3bf413b8f388443370c2d68de080f3035403c9151095611a47328db9023e3b4c80581551d4a3af4172840f176208bc8eb8b7080f3035422188df09ea01fc06a826d22a2110c224846900f23b4c2b390ed1466224c44a910500ea1aac1d3907b07be369a03cc46922a2103c13684ab215e05545c5802f0ade11a42078dc700f2382c77e822f1e722dc41ae93d081ab3cb475580d50ade45b44498831229605bc402822106c2371a06ad00b01a90db608691b6823f00cc2b3836c80f301342248833106a01d443f889700f10356796856f023e0354755916d112620c48a5816f04420d867a68e470502411c7a74221889245b444983590bfe224443d86a508d242e4802911122b63d3c14182211e95047e2b78eab01aa3bf48b688931062452c0b78e0b09ea110c44c892511621a94114811f1da60d84254411f807a110c0aa8095049a0af41db8f39023e0d6c50f81ca81ab20146e1916d112a01d406a8dc68adf12ac73f45358886237a299c03d2476059a296c4ab1cc5148e2558e82851b014414645179d3245446d944ab82ba12aa279d0850ac23f5c4488472897b3dec1918f768957101425584bd1e9113960518e46897b112425e814f1da643b444988b102b6050c7a68f390ace2bfc27a8eaa897b010c85744ab9e9212ac796900b089212f47a6847102b63ce2264c1451d5512f60a78ed28867126c21944ab82b611240a78ed321da3cb4254cefd09471a9444c89250452471c79c449d84a63cb2246c5ad1e3d120e30286ab242a118c76044759e960bb47a8442f88c610ba227c50505d1030e026803301ee030c87d405d8d5e3f1a02bc23d1122226c7eb883f166e0a0c16983b7037203d465e801d00aa015c53881fd14ba017434044379eb60bb47b04407880e3782217c5050c1a0ba2061ca6d018510b66e390d91cfd10960288de31d8a34ac44a807521f6050c74a441d82863ad2205c7391a762bfa115c22b1bc10fde22083f71bc10ffe2b0916514a64b7a1fcce5703623902060c0c11f150fde97389da8183207c06043f5871a3cdc1e08f2a87bf25146f143d5888202041e6c4fb08ca0ba21d8c79518350eb63aa84aa874f3c7c4a28e448747097439c8ba487430cbc17d439b877a471c24181b8845739640518f78806b34ac4488fd7166e21ec941820d080e11248a1889500ea224c45890ef02ea05dc02888810ace00d48bb822b09e50e5607b8c548723297c14290cc871f110c136905c871b0ef49dc437b855a331a1b6c0f721f10d9e00f8e5a86c309d44ed435980fe43721a8c31d0a19005600a8d08868f0054432432d802a148a195c0151fc5086e00a821a81d700540754213802a084a0d9c01503650ca600a907c864700548cf4321802a417a18fc0150cdd0c7600a871c85ff005488c42fd802a3eda175c0150cd50ba600a8436818f0054063402d802a00b2165c3b50a8e036a150c80921910a7e34c8fca851b238c82442778e7209da140cdb524c909de34c924d0b5a235a139c86b0c0508ce53b867880170b9400542218b824df2100c605040108167eb889122d9080635382ec83ef0ec443b82a083e700540a58467217e014c01e904701520204805919f033e0c44072916683e300548238443026606ca0f7c72b06a1077e23289b6801708a434a86211126002c9b841db8a62450a0ebd095109d075627d857883870efc15e41c182de06548a58e9e83531b3c28641a582f6116483f41a18342312c62982ad18b106860d08c49055e313a0d0c2ab056a315a0cdc7950f3630720c1c52b02f222da08ac6010d160e3207ec05108aa3f34002908081cf1b448b540dd802a0ecc10d40db802a2aec9e4878681ab101c7f440178892005c48040c9a5ca301a057c1f722dd02b60cf884e8127410496e406d88aa013c8608b3702ee2c4a015c3830de500a667a8cf30bb2319a012c031033625da011c0310a59007e0f38b36802f43ac1ff4015815a008c00f8017002a1f546c44023802e00543e88952803f005c00a87bf0faa00944a54017804624cc0158017003e) (ReplayFast.packedGroup 6 0x3d2403c808d04aa3ce400b84c883a316c41918021170506c68e8818584e24db2096c77f153d049e2988be282070ff43fd8a7281db182422740df884e438a045c7330f6e175498f861e8033006403cc00b1c1901b62e08145046604e2027c24d2209005e35284050892005c01dc2551219005e480889310622024202844909ea0d640448001000a005c8b0812d0b861c641cc827280333bf42028449003241ec03a889508da1fec43d822f23ca46f42e086a10d0641ac12d803b0826040c7968f4f1e9a410c72386050aae485409381750836022c7d3401980321124202803b0072104c081807900a201b47698881009e442c34186a11f3a3d7c30284368117148479f406d80f201b401c8103080a022c7a780df23c61aac07684751e961a842b2858117f903b620284490ab249c429f8891049a4e647eb83db26f62cda06fc40508263d32045c0191e9101e603680190072101422480791da6442c04580a31bb9022e224840500723b4c8858e5480f301b400c84050072040c22484e500f2378c6ee8da701da43fc1268ddf0ab214fa03cc449080a00ec209822a80db11242028f2d007700e43528d82803300ec03c825b049a006415284050826040c7a6843f23c6022c769804f0d061a8432292111a5d013e20280511102104c03d8449120244447358017112208342e18fd700da013c1828184811705649cc403b80f2096c1268019080a104c08182a50456139421f8dd70076378a03cc019054a00e42028413020601ec224808b21be14fc40386830d423f5c43d8079166e43048ca915b041a14c41ce80df0b860616143884b109222a425a86c70922222c4304079854a08ac03c8ed30ac206146d38de31bca28bc6ef41858146395c72d8e5d08c61de44428605089501e62728da71bc637948218885051239da00cc103030a01e476981b1080a0144440803908264384352801880f3040c0c281b100721014209844901164cb429f88070d061a947eb887b1ef23dec8f190c1232a01e42988f76830b061476981b100721014209844921c214fc35285610033006425e8f78830b06140d8c2511e5906162c68405082600e422490df0d4a1a847bc8f370ea23dec6e98e4d08ce014c8378a0707ca1c3449641779d723a240a38f7482073bf4202911311262024886868f020641d4796417588c64f5a093cfd710f6076c860411f9d0219ea081c1d11c8d0356058828c818745840b7854e8183079c04e407988c601447eb887b013a4304141816f0cf63a9c2bd4057900e246201dc75b0665002e202800a806b095c79c400da5ba3aaa005c00d0296002a006cf49080a00d401d800d00f204f476980a31c8e1124876889110f6159c0228265012a108420d91f300ae3d3a01dc0c100763b4c20280791e5a112423881491e7100ee202813d00f100d6006803b006a030c76984ab01aa047c29a8de081ab14d474940c3801a402c09e840703f900d634c80351da612ac2164035827a00d400540c1830a003201dc4ab1cfe3cb44028dc6806b11a48c3400d880a3d24006800b0892030401a803b1da6159c8768893112a01d483d81d11b4e45440a491851cb20e8c72840358182003400584ab027a3b4c72280a30069030600584491dfa04f476990ed1e5a052425140359cea047c6e1400d801612ac01d8ed3001a00d47ce844301aa040c8a880c101863e7c8548ddc82073dd485c8f9e81ab00ec0068ed3006a3e74221805100160ca44408f9a818b03dc0198c54806b014400581270c42035401a842522a23ea201ac0d500a2220400580c5006a3d34221832901f345446ef40d5889243b44488fd700a2188404b836700a222040058f4d08860ca47a540c580a222040058f1d08860ca478d40c39d360dac28b40c180a222043108f2306523c92006c03b1da60144255924d0d32432c4408621112622448908e6b002e05dc0ba8921103e210414185c10b8e030c78c8f9f1f363a3c06082a50019030e0288699002e171c92688931082207c49088b1219605d40bb8e6b224222443108881001612ac2b380c3054a3bf42d6800d0816052474540c380a21a6400b85c122420a0c9268893124218844408efd1e963d3c060c61108d24df42ff849d053d00ee09e800b80163aaa006cfd7007616b4143806d109603e4170822d115207840068fc90189002e0fe80c103e6030c00580d50882237a06ac05f09561a6486c80d48187002c06180c103fa110446f844109ca49344498831124212ac2348daf1b4a0f7c5518b3b02de003c7e080951b7e105c126829e818707cc28f80c183fa07cc00580c1040a02c406180a31c964b7414688171fae21fc4488d67232a424c7b48f631ed612cc0ea40c383fa07cc06082050162143c2248dcd009a43ec06181b10ffa1fec40f883110f608248a192830dd6123c2e184a1113a408c364810309f1081629180c1840a02c4005826d22a207cc0fe8441010211a4140838f0736237c4a281611b9e013487d80f70ffa03041d3439b810245441368281073642a472d439b8102454413682811b4d0e3e8a881fd01020e3c19183f91b4d0a0605892dd213e0a3440b8fd710fe22446b390931bc60c8c94e8dea840b002c8a884ab08d20814140839b128a3a121cdcda3221a38ea140c38f1c710816005826d03e607f425592dd102e3f5c43f88911ace)) (q (ReplayFast.packedGroup 6 0x165e1d988628b1713d46f9457b80a2396a18ac315244d15e61eb93628387070c79c45738a0e0ba22b5c2310ad515be1428f688ad700cc36e409da14202722b3c53f05b1159685b82708ab315641ea40198d6a1d44437858b0c8a4b2429485a10031158614791348ab30eb41379068840b011c102423f862e08fa226c23d249501a605882e500d110661d582e0818704fc226400989ea01ec3008419106a4bf4470887d0b8a22248368659001212cc3b480c28a67202441892eb01110d36394853285c30d3439482e08a7f405c42d43598fde0d6443e444d8a0e155453b844c8a3f098428f449d84c21272003c2e5000d14d6857804302cd14ce39582e885ab157416a43918d160e42296c46500a6020c85890bd136e14cc14d8a651566085c06345238a0e4b3216ac17905aa230228fc94d082e127228cc81d26b9145e39a87371f01140e47f8cf11c29013e027881489f305143b343bb87761bdc99f44f3850a3d7a251c4a32279139684b808c897b3aec31244b58812450a003c0070c4d12c612c90d6895728e4403917a892713b424984ea895328d422344a38fda0ea43f14493892603aa24ac49514bd128622c8273806209ca24ecff915fd126e66582ab19c510d601891b0804f009c21a44998b5a3c6a003c845000d125640e846c892312e43c1872505d1123e0058f548183012c06044839902496465d41a983520ba2205c6ed08150ab68f4848317260ab2241cbdb05562e9a23ac00b1f310d2e0058f3a85c30b841a5808505d1106e20d93b488e7109c9dd412d88c604b217bc45319f907060c581c0827704ec17b4435802610d21d6c43f0759043e1bf810e8597020421e82eb0d5a119c33682cb149511c60238d968603095418044238f1a108a237c57d19a511b603e859a8583155c1604469862e4b1a156c2ad173d113e36686d10ec111362c08b1a889307b41ab443799f633843ca8cf8886b1264075438f871e2fb2075c0eb09750a662b58298885f10bc72b8eeb02e23b02217c23d10e6390a1f2c3e5085e1eac3d88c1c885f2f743d18bde885b140c28c43db8f520f6a212ca830f261e9465f4413952e4d2c95d87b3183d102e11285b703fd101e60b8c1b0f1e3062202cd7d1af61e546a043ff81960ffa1d8cbdb076230621ffc01325b10d861b083ff0f621e7c60f43ff982e1e6c60d43f983360fde1ab8f4487cb306460b87a717b50d6e5e18bd506b63002146c35d05190f7e24b849509cd0f6e3d787b51aa50f1e8dc83c71afe1ec46a243c78f561ea43d18d42874f36643d08d4e87472f2c60e835b17b9066e948819b257a2f721cecb7f15962df21cdca831b0a32821ccc3b501b50e3e5f5878f17dd0d9e6c093911afe1e546a14363a6964a421aec36306ba46621b1cbad06c62f021b2c365176a34e21b2c36706ca0d7c69a43679a420d6c692436197b62f743cb8be083b7076c064c0c90bea17ac6044299896e0a6433e4357a1a62ef41ad836517590cce1998ccf089a34a41ae8d3684174e7c6c3901504161e8c6aa4333876e348c667424f849e3ce2170c72b06990a8607b804b21590a261448c7c853f0ed488e428d970a2e1c1ab8b888513328c3ca8ca4850f1a8c5bd428182f2096a139c04b0fe909c680f80a6825320ec41c88311fae04a2132d03501361e1c22542138426090a12dc56325a508f60bc89e284670f142b481b4845b002c7b9422b80163d4a10cc6d30d9612c2104d035041108365ee8bd70baa2f62104cbaf0a1a1b3c2dd4205810a02d401641a9863a06a43b041c38d46070a100c5930f9907f60058f5683e74b8c2fa821883c3370479541cf839e011c0418239263a032c10141db96f62ddc2f38b7c83ab126c05d41d19b9208c41178f0a830b002c70741758016394a088c00b1dfd02960058f4681370c4c52e898280f3098479e40198c1226c2005c0190016371a00cc90700f100368228918801705d403c800d0016006411e8449014a026c7698111030a01dc79c840304c21a64486409b814a01e4006809b02ea00348658171099106160058051003208f4131928f12a21a0c141932f2241026e04d8f3882eb01e4006869911710296272800a81370a848bd400b801a112403c8699080a002c5ad890c80db41a4174400d801a01e4202862122260004874400d801a3d347a7801900da10fc81784e5013610140a98ed300a222040528f4a813700640368267253a1aac21f902f09ca38743a28ae91da6101402880191102026c0e88e908137014403c8405110211241e3843512321a842ab880702ea3e9a036c4e5030a014400c8ae91da61aac3028405110201b47cd8463040248541b08fa080db01e407e80510d56181492b8881013622440b78fd710f6120c90a8b3722b602d4213828300d90616272801915d201e40288ed30d5618140c28e8f080a24645f8880720c63e6a0c2ced30d561814202856700f201442249257110210d444890631d2100ee9d48a06802f095479c400d9e9a005c79684050d4a45b4449889110123f5c01d80511cd64304259816f1e9e0034769857b1e9641240a08eaa801b01e448c800d028e39fa01dc0790032112448c818500763ce20c2c18502be3a520c2c605030a16cc2d8815f087e38e457581b2802f005c3528f2c802f101403c91791126202448c8e7f1e5a10148bc88931012) (ReplayFast.packedGroup 6 0x160423186e70d62122c20186151231026617580d3014a064404c92611dc1026617580d30096295c20180988323034c175803302f6029404488070d62047e23184b7023e10c437540d381a60bac019817b0b023834052843d082a06447a8823114e6200c0aa8925006a070a0c8c6c11e59040e204810281a70644175817b01a602942be82071da6187c07b84092702427c17688011d723afc763883d24b5187e28384630be3102420bcecb2701081e0a58eab1da6102484f40d383220bac019817b009606146fe8e1b01ee08c403187fd0ff620044188fd7107a10446f980d31c4a496c71686ad0e0d034e0c291bb0806034a0c8c17b032202940dbc57d0d8106460bd846305d6012c0c28dfd0d6215f40db8e2508aa3b342f88df3082e17fc28381910e0e081c4578a8f1c5917c60c286b1036e389407b857d0066118c0258ecd1be6141c0c8870711aa1fec9c08063080617c4566861f0842081c71647078a0e12dc0c241b7830a118c27d91bf080612dc3fd938082f739fc7a581b705d600cc052817b0e0e10243638f2c8e0f165422f86b109161224201842108991c1677c8976889b3be4044417b836e02942ca845f05d600cc2268e0d087a12142018459027a3cb41188e0302f63aaa35fd26714e511360db80a50b2a117c3588489087a38320dbc1b71e960bac0258bf11da506de7a582eb0e0a029422f8707087a06dc226845f00661ab48b48403072a3ba477084f114e61b8c3fd444d8d5e0a8476941b785d60294019814b036e49b420183950d7d06de226881510621c640db90b51da506de74f81b71d8d1c6677090b51d711c1e0198dfd0cea0e5421c858913bd1c167a580a50d62117c019934f0cea4f3420183951da51abe7ba8f9b1dd206dc7d046759c4e37f41508e248323064433a41b781ee05e49379087036d0bae1758dc6896f15f422f83fd0806047a103c7790d5e118c33e84b705220f4c386820685d70bac7a646eb88064852175c7050e221bac052840d01330bac02887070e32096404688071fae02647a48fb11ea11c662be805108aa117c7448f75123200dc07e880f100e203483f8eb90aa622fc7eb887b116605bc28380990a9a154479b84b30ed2022c200470780a21c6412c84e502f23d2a175c45f237e10e4043870709f60f2c04984e502de480c17580851d551c667448bf11eed1bae05286eb081a383421e91dd1fb645a407d8f4923ba069c9048f2d15aa3d42389c537215a2c3c8524705814a1c14388c18701491c1638286b11dce1c1e0288e7f17e23d2a382ce011c191bfe22c81790aba13c487b90ce823f15f422f8acd083e108408f46f1811e3b5a08fc05108aa3f5c43d90c1166e05bc141811e8dd7117c60546e987ea2d62225c17925ad026e225809b01b5113e052845f0c96181435382650ca609ac22791c31c1244720f7d2f903de0ba217fc08108820bfa088c5ad02211b9e3588d908dc7115403e88610dc317fc90a46df8d9e4cfa36eceb11ece13d439991b08db716b436cc69711691b5e5ad89768c2b201c43d880908421854830915a8d9341646b742ed8d5a0bb2363c031022608c456d917685db117c3bc858305d91b0e04286770029187e39986970c3d12f60188739097a2532360c6b125291afe04b8eeb085e39bc7708459006623aa35ac0850a020ba232ec0a508be10ec32586050a7a151417489150cb91aae35b92948c7f1814052843b08be0204174851b0ca10d461a882e888e711cc31f46a98896026c88e46a7814a117c21d864b0c0a07ec132863e87ef082c1fb46a5814a192c29cc45f269d11ce225878708e60c4c52e409f88b2192c7eb888d013e14e414187690cb91a8630280a50c9610ec290826b26de11cc30986f521851a7e118802284ef1ab42c182768a070a94281469985ce215c3b9469596c22d5415a8b588a0709f42818b888963024c2f140d3a66a201c2588e0c81334c2c21086ad0b061de4479809901a51a3e6f18e95213e3b1228cc1491bb10bb61768bc70862220c28c85508d1300c48404681848e1c5a2b9c45d0ae519fe7ce93471f0d19e60bc84e48cef142428591d121f919c61428b688cdf095c828466b8956375c7e98e8a8cd31804945466789ea0144444408b8ad2022a296d1510a59060e3c68182807300e495c4503854a140a239c43108e519763068e4e88d30c3c23446138c26447a32cc613205d195e28491ae804f008401340cd819a0292329cfef014906ce30981b286d30da405243298c260ca2328d013014919367ee80a48c971aa4052464981060214217408b8d2e022a0c1c64b030518ee3008e1683af11940eb41d1892a13bc0e84637a04e25da004c6850011042e2e2810a8c4b0a745d046219bc208843428d728c3b1d8c22d8031218e429a30cc4271fe9185640a887d2381184e21d80a48c1b117c05246038d662c0a2fbc76902de480a2fac28514be428432d45ef8d1a101a153c2a70a9907463458601050a014452f865d102e1da443f91970a95002e00581d08adb002c2b64571801615c22f3c00b1f5d178e0058eac8bc3002c6e445dd80163b522edc00b1eb1159e2b382dc8b931ae44f842a7854e152a2e3c2851b55170e1458f188b7f0a2c76745bd8d6a43ca00cc43f0031167e2c091488b3b17c418045179e56145c79b459b9c7a3d12003c25d000d))) (q (q (ReplayFast.packedGroup 6 0x29422f843b0c0a12dc08f817b03721934201869e82f7026402a80a50876021408f803108be18140c893b30806113208fcddd1b7a377c2ae804e810b0154052808f1da60264052845f05da10ec2068acd010a0da42ab8f4b009f014422a807d02f213c4842804f09c902160428051014a023c22f93b71f363ba47d080d582f2421440c883d25ad0216052845f081a49dc04793b70132015c7ba8ee11e6e3ddc0e184f1028a077404240559e9a026402a80d5022349846e3405580ae01540888099010e03540bd815308be01447bc8f751ba610240d28f77023e201c36b41a5813200c402b84f1034a1b8c75c8807028a18da088c09900aa03540bd81b902223784204834e822306e422f934f0132096422f92611b7a37740468807023e04446ef41b981323b846e98455167e09cc403811f1eed05ee2079187045a3c345f440d5816e3d3404c8055014a03540bd80a50132021c02a845f269e096434d840d0372081c676869b04b2014422a82351dca3bac28f84e5011a14c440788070aa621ec98385d7080108d634d8259011a139440781790aa63cfc2ce9306840f3e6c33c8ee88373026404b805500ae051421781b882f7026402a80a502f6035608f80d482f70264770845f269e070c02b81451eee409c33c4111911a3f5c89985ff0dfd015602a8111014a165422f84890842122c201805702a2026411a87051b8d044602a80b7811e029202ac09900aa02dc0888291023e201a09dc4091b79044604c9187040e17842bf80311ff62f1a05bc05700aa02dc04c8087007e046477385dd03fa04ec222822b01fa178c05a814505fa08d464784af05f203641f9827f02221be467f413b8132015c0a384b102be08d204fc7330ad24b0a02ac0990532015409d845f08aa027c1758235011a203c403880b0aa63f5c03a90c1048205e47748dbd09e205ea120c0511e7e3e6c6ef82410dc212f2175ced30132015c1758f9b01fa051476042eb80a20264842881510120a4659f8dc6848310246ef413b88aa177424782730bc1015614c8099010e015c17582ff081a4da499b935b23de24741208055052209fc0b4813b05b10bfe1a585dd03fa123c130867885d7015c14c809905d610340a291ef123a090402a82910af20b641268097085e1392175c5dd045603f40a285e28533026402b80970532051c21780872182205440485e501190a660af805684cb11540289076840f103c8c38be90bda11d20e1cee11d7203f47ba40d5900e03520dcd0c1102a202406ac0870796023204fceed1f4609cc6f04099813227b402b40998372029430f8ed30372015c04c814301aa057402b4099813206e4052843b08be192c70d8e27269e05e471284f10aba027c41c844b040238b204cc09903733b4c13281c3014a383402b815d012e050c103843d010206e43b383ef07ea2f7c2118f5084ef11542048e0284cb02940e18e0d1da63d3404b8265033a10bc10380571e5a0a6401a8276853310f4206811923ba01dc8b48fc50dd109de7a58dc71e7249bc1de869b0462434440d42658286015a103c15b00ad070e02b80a501c238320dcc4630d5a1de413b85a5135e10c414c40d5a0161814052843b08be0204174815b0c96082445683510402261a04cc0a50ca21624052843b04020642042c3690aae05e404f8ae280af0264052861f01aa0264052845f0c961814042859501a63fd41b484030372015c34f8e8880af0264052845f0c96181402b41b981aa0264052845f0c9618146f78e1b00661afa042c0d50386021474884a11cdd021606a81c30132181432580a508be10ec10380851dd63ba422c8fd312323f7c74f8807101a19247eb88b305d2416c28582830cf617040dc8ef1142a1cbc23941b9a766100c97f408581aa012c04c80a50876117c30280f704ca3e6c59f8a57100e20342018fd71faa20f41b493b30822155c7d38ec1037202141e082e91e7e142428586a124b63dda132c0f70062012c1ca82eb2111081e06a8099014a117c32591bf0806113c76941c381aa02640e18e911cde37bc937817904ca2064744883d0c7e3a3c2ae8a451d163c5496b8e968387035429c86751da6035404c8265014a117c0e182a11e95070e0198f9b0d5e0e5420193b281ab026406a80a50876117c3258605159a100c2068db1242a201c1038dbd278a070a103c099014a117c21d864b01aa2b34206860508064854403805108aa0ca46dc8db11d9a377417f81c39232367a06ac099014a117c32580d51b623a4404782ed276e103493b91571cde3a5c1b482071d11035604c80a508be192c30281c301aa16541b4840300af485402b46598fea3d2a103c2070cb1070e04c80a508be192c06a808f01a6367a06ac0d50132029422f864b0c0a115402881c30806103458f8ddf1b7a37743b4908502f213c41cfc55d073d196641c844a81ab0264052843b08be192c30286b505da36e406a8dde8c3f15f4328461584ce19da132c0a50876117c325860504da471410082650ca514e63528098896f14e4052444f814a117c325860524ce4e02176c40d237d0bae2ab840306d1081e2ab80a50876117c3028179013e13bc174808502c9070e32680988323029422f864b0c0a113c35386a90cb105ee20486e2813302647a640d3887a48fa04cce7f01320bac069817b032249847964191814a) (ReplayFast.packedGroup 6 0x16b41178d3123ae32b204fc07d07f5022e7628eb9238a0a2c752404fa5f6100c22e804f1e9a022c0e88ec481173d3427a84951e9d01b603e8de30cce36e2027c2a5012e402c122829d03ce2da46e34039800227b201bc20705d1003618e938680030bb4052802300020034206808f00ae00dc2c4802723763a540068e911cde060c74b4037806e008c0068e8500024da401c803700ae023c011804f1dde3ea478f8fad04be16b404f404f8002103401c8037011e1adc21d8ee70916155c0118edd009e3e9201cc1dd006f00dc0118001001a3a3c2e2805726d247bc1258fa11e321a347e88c0f0d6e3e7201bc001004600dc9ac8ee708760be49b491ef04960b340438813172900de00680371d22000401b805700464da48f7824b1f4e3c6c01c868d0b8a022c7d140378002015c7a885c50002015c011868d0ab601b405c827302f200dc272802f272a09342dc40b9811e0baa036c06d0ab61a342e2800100ae023c206802326d247bc125803703d101b63b5855b0d1a17140008057011e008c0068a49006e39bc9b4903507e61e0c35b8d92806f1dac0c18c0f08fe303c5fd8c15129211e42484021804202e482a806c8003003473f8f2d014a10340009029009200740608037049a094412a8f3923aa3bf201bd0411fd900060528001023a088c052808f081a030422d8001012e00dc7a6843b01fa051c256815f262a049c0948acd1eee3e9c2178f3f050a1a4c08f41298446116c04b8683131e42447bb842f1e7e0a1408fc25521a903f605280371e9a023c0608023012e047c34186b301fa3b847ba8f370ad2092c2e2829d03ce345207ec223014a3d240c383011e7203f4264411f814a10ec2068001159a3d2a01bc223006e030208ec57d1e9500de63c8f2c804f47bc2068589095a4c5424591cd131e007a000c0a50046017c006808f05fe3b840bc82991ef6047c08e855d04e600dc0008839115e14dc85680270369047e08f8f79001a3b840bc845902ee3dd427b8129095a057c0938f2b05023cda17fc18705f2030446088151012023400b817902be05147a485331d55047e22c811f04b23b4c0bc914511ca03041428c791fce1764334411f9dc2008c14c811f1ef612ac3008f2b1c7e057c7ba411f801a05dc75c84f10aba127408f42fd86d639e217cc00d1cfd0bb66e380c110da2cfa175c00d1cd90a660068e7a852313c48a64273811200dc403424191823cba11ac5631b1507a62e28be7180a0c2c2f4808b8d6e303a00fc4390a510036006801f1da5015e206935a806f22347eb845b00ad003600680a5004601440f4808b087200dc6f19359048100de011803721023b14045850100a2029411a824197e23e9211ac58908ba17c2045c023006e4204762805108aa02947cf80890fea41fc4078807101a3e940b78553117e21ec459845d0afa141c1fe854d0aa2100c25987690802117493b935b1e9a022c7d641e9806e014422a8659014a0904028845508ba15f40f48f4d123218044038c5d10f608d2120d0a91b8d08d625985c5080100360118f2d1e9e0a140064207875a41a2093c6b321c6109c9a740578aba13c40bc91330caa433a00fc0a500ae008c1038f65034a007c22c859512323f7c403887b096a1024093422d8b5a3c12113c59b1e7d081e0d2886d123107760118f5e80af007c48c88071fae11742ca8057096647349ae854c80af069448c880710f6015a060c0231e9d007e00f8403034a0304363856b00463ea20dcc6010d0a464a060c403034a03040dc802307923dea0dcc0230372007c20181a503ba3e7c7c58fa90e7224641309223101e154c97f85df0bb2189a0eec403079106e60118403034a0f2420181a512324f6491188071e3e088c7eb84552661030606081b90387008c7bd41b9803e100c0d2805f006e02f49098fa90112201c99a8fa502b205043358ec48183100c1e481a4803f007c20180c10d6e06940dc836b1df906e60d282670c3a47ca060c45b0046069404b91f31106207406040c9819229240f9401f8b2a008c20181a5003e1adc7fa842924464f6497f82231e3e170413381fb03e60d1416e401f8046069401b80971ef629cc3fd8fd7003d0696052808f1b8d064601185da82f7008c6e7411197920d2a07fc5c5193902661b8855502c901a61138068812711640bc839f24dd02161c48c1880af115425a4027944e0c9c37280fe8047026401180a5004e023c3258f4d02221ac479640278046029435686b10c963d343418099004e015c042809324c237947d88dbc812749846ee40859dc2374c79b8f7508122cfc2b480310e66203c97f92232362154c2ec8d3a80af015c05280230c96051c04c86b1004e3d34042809324c236f2049c0990046192c7a680a50d62009c02b8147010a096404992611b7102167708dd30d123ae2013c023014a1ab47a880570132008c3258f4d014a1ac43568097004e0214341817b1f623b4a0bdcee11e6e070c2b4851f023f051479540858046192c05286ad012e015c7a48027804e15f420684ad028e42440af931520961bb44f48910804f103408c803f095a162498a920f044a009c06c4055885a194a011c055014a117c3028099010a047c2ca8ff506d2100c90a880700ae05ec01182311e5905ee052845f0b2a3fd46e98151240a375a08fc055014a187c04c808500aa)) (q (ReplayFast.packedGroup 6 0x12e052804f00fa471473f800501be012c01980f724de205c03a80632112158c1178f2681bf39fc02780a500fa037c8e28019004600147928fb51bce129c7c786970385037e06f91dd094e09340028f610032158c3b586870f7205c206fc04f014a01f48e28e7f08b200640028de91b8a08d434385ad1b76045c28c407d800a3dd403e80190d162304142881b124a041c06f8171800a3e1a03ec02300f9037e0278e7f000a052406f8815106242d475740df800a090204ec285013a0062049c0190002367c3378e1e80db00641429206806f10c430386090c564c8200cc1e9014a162401181df034e07a47a680a5009e01b40e98097031a006403681d3014a013c7a681e90046024c0b081df034e0fbc01b4093887a1d4435993dd236a1224213841b21c640d426a84a2806f013c0f4814b00463d340b081df034e029421e8081012e037c1fa8171033a117427d8093006d037e3a886b3236a12246c680de82e32d6403681d3009e07a40c682450296077c0b88b6f045208bc6db418d809e02947a681e9004605840ef81a7012e4544206829d09161acc1fa83ef031a2e7a00cc58902ba058413686b71fea00645b190370ace1d542938feb10ba16ec27386d5176e469a0efc1e903be013a0f4c0051e9106d60028dca82f700147ba411f800a008c77a40f9800a0004708405191820a1402840b9800a08aa036c06d1dfa02e40fe406d9dfa013c805806c812709bc2d4407d800a3d7a036c04f238a10f403691fd1e8201f40ab807d23ba0934011840d0b12122c3418f3301260ef476d40938ade45ca03ec0051eb901b602791c51bc2008c7bc840921723ea2028c693103222f440d88e508b61dac2b1817910862c8a01ac04b072a03dc201935121110016052804f00a203848e2806d1cea0014036804f014a01448e2803500fa0a8478d91251e3901f68e28dc322a23c72002c06d009e029402891c500fa4f6c6e18005014a013c02880e1238a01b473a90a9006901f6036804f014a01448e280e11cea024c01a82a100da013c0528051238a001403e80f922e23bea07cc06d009e029402891c5094e370a049c04f014a01448e28f0100db024c7a6811f01f202940278051000a00d434285ad00da03847d38e9105be045c46c8f3f116605242fd8ec080db013c052805101c24f6c036817b1b6101b6052804f087a467420193db0b5a0014342811f004600d40bd8de500da045c0a48dd682f70dac002411f81f2024c02780a500a2471400286b917460fcc24c8685180d03e604980a5009e01440708005006a13c407c82a124de20742368e9281f300d42ae8093009e029402891c5000a03e42c986b900ae0fcc31040f99ea200d40bc84f10126001422d8291117622c45478f4c812702940278051000a008c21e9151224a09b435b811f16c6191432085930972292407c809302534a6c6f2409389e20294027805101c2001401a82a101261dac74b40f9806a013c02880a504da047c5b180e10d6e4a4c09484dd0c8210f48e28adf0dde008c89285930c8a12e400280f905fa03dc5a88b4f16a61e3c7d3411f814a013c0288023006a069c2878097023d03e6052804f00a2449407c411fa15e004c35b826d224a45448e2856707020dbc29a817b05ae4a7c19b9017062e047a0bdd125062a0a8c1d2811f99d60fb409c85930c310146028817b1e9501467968005006a297c40b887f10362394028828508b6008c0d380a5009e10f404080970afa4f6c0f486910fde1714200865f09661da40da854f03ee27a44b6811f1bc907a60528f2d000a07a48d68403217107a67a68f2d0bea00120eec57d0d7a4a520e8c6010d0a0bda0bdc03502f21574295800508b6008c052804f012e3cb414290bb05aa206445e829102f6164c312417b9e8a0a740d38149033a2d5a002c023000a3cd4052804f004605ec0ee8dcf238a477402b9151049a3ea47b2848d0db23db20bdc17b017a02940e8803500be008c027843d233a100c103868e82f70294011804f03d205ea0e8c17b009e029407081d083d3038474241dda7b6378a0e1c5ad022d05ee0e1800583ba05ec011804f0462001420e41dd806a05ec0ee804b08aa3b340118eb502f610240ee81e900463d94103c035014a11742be8507082d001622a804b006a05c47e6800504ed07a601a817b054207760118e8483a3008c01a8e9505423e920dac45d0ae6141c0c3c5af0182152a0bdc0231b9e02940bd804f081a4f6c2c98023006a061c7b2417b804600d402780a502f64f6c0288f6d01aa3d920c3c0510e2503ce8eb82fb065e0b72060c5050e460ba201cc6d50c1e16a201ac7111da6061c7a680c11b8e00e40da804f014a01f407991c503a200d482840f380fa0a2c07983fa83a33e347bb41b582aa013a0c3cdc7009e0294011850f012e402c0c38245053a06d404b829d03ce2da47bd41b58ce23cb20c3c1552016165413686b71fea40dc5b186f5206a1d842de853f07cd05de2df8dbc82531adc8ab412789ea42ac2fd411f8ad20f14689411d9fe23b6207ec40904c902e6805808a813b014422d809d0cb5027e01180011c2d022e0008184807300e4027c0011c1900e6052808f08ba00e42c0802325f6100c09e804f01161aac796408b8a1e3d34036808b09ea027c74a8f7b02aa47142e48f8b07e63c7c3b382e50e72) (q (ReplayFast.packedGroup 6 0x66c6e882311819037e79b8569194e12041b3401380fa48ec00780a7002609d42218005090e19042a0875709a2441a06ac07d0c0a10a491d800f00760c3c053815b02aa09d480586290c5e40fc9ee896d071500be052807d08860204230900b05d200bc36786d50b52142407f80df1e7a045c08185bb01aa22b2081c44300fa118404082e9005e16a436786d50a1203fc06f8f3d022e121c002900b003209140f08102822f3cfc28486d50d9e01f480584610d66192c4c38f4500321e0c12281e10b76156c08b8481043e329c387830f061a1654083411787363fac1444107807601640cf8d5e81ff01f423081552476003c1388317020e1adc07f410784ea402c22185bb0c8503fe230864b0075037e221808100fa118417486b7058e14d2017c443010201f423082e901be00bc79e8443010201f423082e901be03fc00cc07d08c226448a88053136e006429681330ac903fe221808100fa118417480df005e402c07f824503c2041c24486b31e8a04541f78ee507ea15a463e411580fa110c09e80230a19041e03e900b0886020423082e901be00bc07f81e1048a040c99b86b3043e3d1412281e102064cdc447857d1e7e3e2c3b585c51969040e7958481058e15f42c984db0f060fbc7a286a3090503fe03e8461088609b435b8ff50c8619142c989c2805f01f4805846102aa056c99e923b0292003c017850d165e029c29e8b07252a413c07f8ee11ef6374c74480f703123c2207fc16f01fa3d2403e92950886453c8058b07048a1acc20181031bc637946e18569045203fa081c231009a2dd403385690ffa3a5c9de8ec681fb01f47748e6f1dde36f40e080f9a1361fba06fc443010201f423082e9019a194406f815524760524007850d0cba029a06fc07d0ca2110c040846105d2037c2be850c81bf01f4066864d0ca2402c0f8813d0286137412281e11da239f48878dd681ab1834302865104020cb40d440c584120ba205cc0f7031102de6168c290c9e30aa058cc870f26321204fc6d52365027636792ec803f0e0400f40978d7226e2049c70d07c5023e04183cc811742d40b98563105d0006000817c80fb0004723406d96fa0ac45cc405d8ed6115c2b18758809f00040ba404b8242072c1ec816a806b006c4fb402781520a4c02e8ff312b1008e230818b1b2216148fb92af00d61bec14d9301099a167a00ccb2b00a600f40dd818100dd003621d924e800b118454d4001804e000400680190046001401a85f51bcd00d60008023000a3e7c08e800c804f000400680190046001401385f50bcd009e006804f0002009c00c8023000a4f6c2fa8fb28003000401a80271c4e061422e800d0032008c7158c0b1b3e318408a40358096003408e8035014a4f6c6e3404b806a13ec2ba815d001a008c0c8845d27b63a546f18033020500d601380231eca009c01a81611e7d00d601a800d004e00646ef80b707223baa01ac00d004e00640b08f3f0cde009c0118fa4801b00340138f4a801b00d402584410102006401186110aea13ec052845d05d201b40b08ba3001a46ea036c0350aea13ec052845d0096055c9ed815d1d123b842f88dd2801b015c25f800d2121015e0c382e880a31a1c08b404b8116009c0008e13006a10e49ac80350096006401180011b3e31840e885f701f9012e04f802700463d940c8803502ba052c9ed81572376100c06f4035804600147cf80f9004e00147ad804b017200149ed80351ba9012e05c805f02f600d68e281b5003200142e140278046001402b8f5f0096009c76c881b124a00641428057006a01440a78611000a3ba40ad867e80af00d40ae8051804e012c02f8035013e03e40af80928097013c01a80a501c23cb2013c04b000a08ac01a815d004d012e013803502ba009c01a80e1009605ea013c0050002389404580011b3e009c01a404b8096008c000809d1c2d012e01a80190bea008c002815d1f3d00d601a804b0296013a025ce7f0096025c02880b10046079c83940518032008c75c85f51d89012e05280350096163c02786b90916100c8e2805700a2055c00c817701bd014602780a5006a006430891c50096163c1f980570d72122c2018e7f0a56025c0d38179033a2d7c0628220809703540258035014a013c00c858900fa05841f780511dc23b940a58257011d0146295801900460fd40288f371e561dac39a85631a8e24f46a2405182f2116400c806d00a21f6206ac0d5009600d4052804f004647142c48f211d9e060c78f40d581aa074c0258035014a013c00c858926ea052c245840301be3d440c1817681bf008c3478eee81ab012c01a804f1cfe1a0c0b080d50032008c7778fad03863e2a06ac0a5006a012c2c48f5103063b4a047c04b047a39fc22c8285011e01b61c6806c811f45d474f407d8096008c04b8eef1ef615ec06a8fac809700d40ab804e806b012c01a804f1cfe008c002807d023e3e0c09e80df1d9101f60258035014a39fc002807d011e15ac797408f8032001404785c71dc5023e002808f1b9501f602780a5009639fc0118005081201f4047813d1baa36ec06fc4f322e901f600280351dd1012e02780a5000a47140258f19004600147cf828b0031001e39a80068097029401a80050de206d201ac0a500fa012c01a800500ae3772031c25d03c500d603e80a500961ae473f80330069) (ReplayFast.packedGroup 6 0xb741119220849701f40418461087603340c986b7014e01640b584910036292c125826b259219049c491e7058a082a125c07d0106118421d80cd03261adc053805902d6124493b8b070702090626d836082d701f406680a302d608ec46d423d810601f423080a7001e42bc06684690b9e2c1c35b843b0afa164c248822d9c4e127c716419380fa11841478193149508761c38342840f08bc65941b7800205940c4c001087a08241038f49031223e42be93db036e371c12283f304822ddc10e817b845a05ec794421d87e62dd45bb85690615062603e821d0146371c00082071e92082421e919d0806059c1348fcf001e473c0b7823d031213d473f8fc1106601d40269078847b05dc7a6421d840e3d24000816727b6371c0ee82090002017c122821d07e608f210ec05f04120fcc10e8241846208bc784421d80fa082421e8583229e4f74122819700022dd4120821d165e003c02d8fcf06320e241c1837d0e1a2dfc1a1851109ae2dca120c07d08ca06641c98b55035a2dba10ec29b061e08740928b43035e2dbc3ee8c0c847b0c2c770823116ed081e000820682ef05dc7774235a3c22cba0c4c2351d4a03dc0c48eb4846b39a4730828b1ccd02de05b807c841301f40008208816f0a4c05b400980023bb4774813b001108ae03e846905262cec358822105b6003c00e8a5d22fd088603e82930d6219ea104c11d1a92059a103c01306aa059a0fecb4d16920ad45a141f7823a01f20f8c37520a500e604186d3007107a603e938d1b8d079e03e84670d6212220f1c26902cd020e041807c83c3040c24241dfa61a40020e1c20b0eea036a062c3f30c5203120e0c4610106029c5978513052a02020dac311262e342a0d4c6cb270906762309356812f025c23084690d620a4c2448a4b24ba15147fb409788ba025a0c8c34d06a5049e03f8126831723cc21088f8830f18240824185832a129453b852282d711a43a9826b0a420f7446d92d10c12091c19f87e4825748245ea41058106118417440ab85c2064c1d58a4a80d714941994023a50201f2004c45300110006000807c801710e422e84fb09aa132c1538528800343fc05292af0b0a00040c2818b0016165c011400b830a062c232806b175500060c890ff020a02ac2c3878d20e2062c0d3852b0256002c122840f230e324c6268c8b191215c446288c311e220dc8c78305060e0002095c1870316161c23284cf236d04160c5858708ca4abc8db810502560ecc0d4854e820b161c0c58ef708ca0db2061cf8f05163c42055c18b0b0e11940418187014a02ac87a8ef7032e4abc00d800f236e06a458d920d01ba04140ce90030b921ae499380c302d506a626691cc833b4abc0c58ef7030a0a6a0c8c1870316161c23284c3236d04360868928830f43fc87a85870316153c3be818523f24aba0c2c0a5030e107c0c290db20e2062c23288fb0b0a493c8a792af0ca219b437d84cd09964f040e5900307b2371c79687671e723d441e88ab6830f061487a800f0036062c0c380a50b0a255400280c3278204840e5930907b2296a0c6c03112ee203c405892500ea0aec5358064830f16040c584650a9a12fc052818b12aa4cca0c2c0ab0149060e376875c830306f435d417d8a2214bc18488c30ad905ee2d68faa816302c43d687a1198105e62ca924e82eb118451e4171862e016401d412f8aaa42cc2524129a15e06fc798411f83324b1208ec43d08c206542aa81490832292a017c785033200ba08bc593098d044623091568207029407fc46100f903b603d83fa809f119422e804e81ab10dc67387a11a1902de35882da815711840554081a16e0284138803b025e085c01640198766036a009c07d0886184404080130d961b4430480b701aa03fc1a58f3f08c2402c18e82e90e4a03b432388ad04da04443258f45003209140f081031e861dac6578117064a3fac2e58cbf0baa32d208bcc8719821eb42ca8ca4820701f400980b701fe0d2c80586090886020423082e9063a03b4456864b0032191c13681e1048a184408883ef1da20fd45b740ed81da004a07fc609088609d43a3864701db402c81a40d588ca03b205bc0130da21b2c369807d01020c8423080d48027004c05b80d582c20d2a05bc01300fa11849bc807d00261184605801302ae004c03e80b70c96495205bc07d2016004c0b081e1048a118430183ef016e3cfc7a284430102022c06a82e90a3a146c14485631da103f62308565165d03560f082451e8a0fbc2c4843108c2453c244862b0abe324205bc07d02c2402c230844301020c8c1ea815724f215dc27d91bb0d6618ac122852900ae3d141f781e10982244c2a48c908027004c79c408ba2121e2c017c3b31495004e03e80a5201600bc30386050852055491d8149001e2cbc95380a7002609c43c58311062e038c85b86b71fea49dc2e88149267a056c0aa8275048e236c16e84db076e0e0406f80c901fa02dc7428ec51bc63eb407b808a816f02dc06a80f70251035606a8e8681fb3e9405b80fd1d3a035634680d481fb03dc6ef40df9dd63bc494d8eee8027029403e923b001e2cbc0178149245e449400940d5997632dc3c78cb8802701f491d800f165e181c30285d10852029c953933d02b6055413a900b0862110c040803b14ca0c3c06a80130d6618ac1a38397071603c47a480fd01be))))) (q (q (q (ReplayFast.packedGroup 6 0x73c2e58ca709a608948cd40c380fa095c014811d2502064c23080df026a019c3b38fa10b2a05b405a82550f1211a40518dc71042089c0a484d3044a0c6406c833b001e173c0618a07191a349c39a82c319fd089e03e80a31b8e091c198833f066e082c1668ce51a4e030a0a4c07d194e087c8b7411d810601f4113814908c2052c03387670326047421e80db027a00a411a8489047a136c1058fa0846b020c03e822700520524230814b238a10f4033882107e61d9c0558193023a036c07082570146371c358848102f6030c099810503520c0c132826f05920b3c11a426f86ca0b047d042659fd60d5a113c07d0052052c8e2843d04ae028c6e392630b863e7a014c029087a045c113425f87e6329a08bc11700f9089e041807d04be00a421e84610326019c0a482270912136c2878767026a036c132820b1ea10996014850f026a089c09e823c844f01f42878067005205243b38461087a02ac09e91c501c204d412b80a30d061ac40bd8133020a17fc0d48303044e09347e7800f140e0b241998f38844f4ebc31188d902ee22cc51382271ece12647d28e9100a23c6a12fc07d0052019c23081490a1e1d9c12b93af087a02ac8e280e1026a498c8ab868302f604cc08285ff03520c0c12f824d059e188c46c88b306ae089a12fc07d08c2455c21e9263238a028c6e38fcf001e281c16483331df6063e1458f4282f701f423080a71496003c1618fce805300a42878093026a095c0c9825500fa028c6e382671e9606e47a7402980fa118406f819308d20c6403e850f00ce024c0c7876702f625d495486df04ca04d40c2825708c2037c23480a30b9e099c25d825f071205dc40985690051097e033876704be05141dd418f80fa143c09a8093030a095c0518dc7031e0934133826f268a3d3a137c8dd102225dc713824b837238aa0c7c07d02f6143c09a8193012606143c4825708c2037c033824b07e608ec133826b031e179417892a1133e029a135c07d08c211a41649311133e2cba125c07d0f121184234824b05a20f5c19d93af0b9e099c54185e51a06176467f424b8f12099c125818e84cf01f40518dc71ece13c4076ce2d01da3eb2125c5e52552204a0c7c73301a905ee03e846101be11a40c983190a1e024c09a8067031e1b4c25d817b09f20eec125825f867a0cfc273424b8ece0f5c1c482dc82f701f4033818f08c2037c23481930a1e024c0c285cf0912108420f81350f12095c396834902f5063e03e846101be11a40c983190a1e024c0c285cf026a1e2412b806704be063c0bdd3af02f608ec60993e516fd05ee13f85e507e6341c67c8d0d19fe1e740bd418f80fa019c23080df0a1e04d40498193030a1e2423485cf0632099412f825701460f5c8d5818f0d2e1ccc1d38404831f0fcc2e78dc7028a099c19f83410496063a133cf670b9e1c5c19e8ef1049615745a5425f8dbe1d740c184bb0dee1bd4273833d0e2d06163588184812701f409a846101be064c23486b90b26024c12f413580fa11840ca81f70aaa15f42528a4b0e4e0a4c09a93aa84cb01f40bf85951355061603e8461091210840c98469052619f41108a4b0b9a06549a4409380fa164c23086b901be019c0c9846905260c641e9809305b20e240fd413580fa020c2c986b908c2037c00081950aaa4ad42528185149604d41ba800f0126037212fc31907a61c3481e425780ce3d3212ac07d08c211a43588293149649742e686d10c164a22097c07d0afa04ba11ec08300fa019c0c9846108d210f40708149238a455c00280db07421d9c1f683f3098a134426d83370e021c5c32b85cf0526293a116c4db041507ee16d82d9047609fa0e4c07d011640ec3928138838701f41b880aa831f070c0c78c290bd6310a0e1cc4718561764622418f8ba6177c613416b88124ab206fc07d00b2063c053406780fa020c230843b0d6e019c06f826b24ee2c1c23484c509a2195c0b581ab07ae0cc49b792a1026600520d5c51300f905ae03e846108d21adc03380df252e144a06fc07d030e019c0bf818f224a064c2309277160e11a42c4859309ba136c0e1831902d60cdc0fd807d0106118421d80cd092211a42e786b70146371c06f8717138618c40d580e1045a4e640f98b66835706ac74b8fad01723c820d5c5ef1d2a3c7c07b81aa830f01f421d850b030d05ae03e808308c2449421d80cd160e164c24886b724ee136c1b0807d00ce10ec58385890b2608f442a81c900fa118458385931e8a10ec055816a84973bc407b8e96847b01f458385931e8a019c0c7846108d2064c21d86b724ee136c06685cf098a134432b80ab03f641a411e86fd277e1c5a11ec7010c620cca0fdc07d0876019c0e4c1330209070e03e8267160e118493b84c509a2195c033818f0d6e10ec0c984690c2a08ec08282dd0c124c448e881fe835708bc5a1416b86ae18cc146406780fa44940c984610876029c00d8067015604e421885010a1601f40668461014e003c857801b24ee2c1c35b843b0146371c2ca84d10b26137426d8d6301b222ac0e481fb03863c841b58fac80cf019c0d5807c80cf01f4230819308761adc053805902d6092c7b380a31b8e08f4018807b04d6012400d92770806095432292c90bfe4e2411180670ff6497c7d0425580fa118435b80a724ee028c6e3823d006209ac02484030702) (ReplayFast.packedGroup 6 0x1c000809f0c22018c01386b900520b4c09380e102ae055407d82bf1ea201f430880a31b8e108c7a58c010ab604d2093c07d0146371c0528007004e1ae4308806300020522086c6c90f3634fa04fc07d08c21582013c07d014a001c0bc807d014a10f40038c5b0c22018c31d802680c701f43588293167644dc9e0805907c24cec21e806302a207ea031c07d1676016435893c1226e484c000846108d205e42108221025e173436a86d1013e12ec3c385990219009e03e80290146371c7158df31c4a114c1ac400780fa00a40528063024e001c2308469004e4d3c7138197023e0c648d58168812f01f459d80590526118423480c5012e047c0eb8421047608aa013c07d014a018c003861108c211a405181390526067494f80c5012e09fc08f857d004e075c096842107ae088405b85cd067e1b343ae80791c59051e03e84610526292c06280970a921084097413980fa001c0518dc71c560a2c702412f80fa0a4c33e412780fa0294295806308c2028c9a780070052049c1418b2f149601640cf86bb25a20b6c80b826302d1049e03e80a31b8e001c05280630a56031470b86010d0a05aa062c07d08c211a401482931676292c02c901a80c701f400380a50146371c35c86b10292020c03e80a500c610e435886b9000e11842bb91bb023e13ec0058347018a0b442098e2c818b01f4052846108d2047c0cb80630aee0c6435c91bb0d62002c308801f810601f42bb843908c213ec02b91bb099a12fc8488131003e0872031c0071c4a01f400380c50e6602942308063023e065c35886830052028c6e381271bee0a2c20487ef0b8a18046f8887d1b5a08ec4908283039e47b497a41279c5613d403f83fb1b8d031603e80a50d621ae401480a31b8e37e471b846b1c65018e03e80a50d621ae400380290146371c31d8063018a37e471b807f020313dc1fd40c580fa114400380290146371c0dc8df71bfe049c718406380fa029435880290146371c6fa8e3508d638ba003c07d0106029423084690052028c21e80e1238a001c03186b90d6205ec080821f0272062406d8167018a030c0078091048e2cbc9538ca705920644097413980fa10f493f410180fa020c8e2806302f6118435886b901c210f43088029020209a41678efb03de059c098813906ad040603e8083090205ec23086b10d724714070843d00523f3c0078b2f254e0b240c881011df6059c098833302730bec2a19091018504c6041807d08c20c7428e875f03520412080c08300fa1184014843d1f9e003c9538191238a038423480a302c20624061934d25460404273812f81e2412c1c5410180fa086404f8af30c1e0412031c07d238a038421e861108c211a401480a30222001408e80631df6058406d800f165e2cec05381010186136c1f98680823b49e40c4406380520d54070806302cd040603e85d10b4601465d78104800f0294003805081b7038401481e31f9d018e92a807c80a301f492a807d0146371c11785ad01c2044400284dd238a18442308469005206241f98ed300a203dc73f405180fa00a40518c45184e1a1412380c31546308c0808f64800f01f404180a5238a038421e846108d200a40518dc702f6001c0c480c3018a091c103400780fa1ac407080a31b8e001c1458e84800f01f40518dc7045e16b40b086b90d06014476f80071da1014603e802901c21ae4358816100a2028c6e3818f045e16b40ec882300c5014674f8e631d6e3ad475485ad00a102b6056807c81870c44846409383e204e203cc3c707b601e43d687a51a9901e61ed8d4f0f663652033c9450bb500a6052807d00524adc35c8593000a024a014c2570052064c03c8185025e019c0a680af80fa028c0a38dc680f301f40518dc70afa162412a814680cf01f4041802904ae11840338193015e01e42be858909b6120423d87671f42036c34b840680f3020c03e80af0052095c2308067030a04bc061847d00f21d9c18e93870d69030e03e84610146371c9a7814680f301f40c280af023a1184341847d00f2292c0bf8131018601f412b80a31b8e047409781499c4e092c71640c380fa0614097802904ae028c6e380c3028f3e8409acf9b03723e7a061c07d04ae09840518dc70062118435a81470bfe24d439a80c2826301f401480a31b8e387c7c381471d164f547724079815e11f40c2812f03261e2408e802900ce0b0c16480791e8a3e1c50785e509aa339203cc07d08c202bc23e80ab05920b0c0c2812f03261e2408e802904ae028c6e38333044a01e40a08147082638b4061cef127aa3a5a03cc2c900f23e82057c07d023a00a412b846100ce064c94081350ece02bc0c2848b1f423e1c3c480c302fe292c1648078818701f412b8029023a4a040c9846101be04d40338767015e3e847c381850f12122c23480c302da0c649918149044a3fac03c8a4b02620d5a03cc7350586035403c8e10829301f423080df250204d4275931709d9030e084816c815f01f406185950326118406f8029023a4a0409a80670ece11a412a8fa107e61e240a4816d016a0c6411d822713ee134c057422780fa1184234831904760bcc4fb81cf09a60d0a0e7c2cf04d5030e03e8595032600a4940813500ce1d9c12a8fa101861e240a4d1a109be066a061c07d0326118406f811d250204d42ca816d04aa11a4061823b00fa)) (q (ReplayFast.packedGroup 6 0x6ae2c984e6826f03fc0e185a1146a04140e08133026e164c1008199018a07240f0822b000f0d5c0038f3e811703fc04587230a160412003c5930fce1c3426580070856016c0d541c181fe00640a3821b013e12040958be106ae35d45ef410786ae065203ec1a70436042c5b7400780fa001c0e04083800e041c03e4081800e01f4041808081fb001c07e807c8117022c03e40ab815601f2017c02f00f904ae003812a8077001c01d807c820b041403e417582ea01f20bcc17900f90446088807c822b001c08a408f811e01f2060c0830181077600381dc801b003403e4005800a01f204cc09900f9026e041809a83df020c0f7423981060d4211ac0070a2d08be2ac807c8457001c98042138106001c109422781061242111c08309250886165807c843f001c53440eb810603aa10ec27100f9086e00383f481bb020c06e4207800e0f2a101c0070b5507ee0038a6483eb07d403e4015810600520f9c00712f507c6041834683cf001c49c41e3909e01f20ecc39300f9075e04185a883a3020c19541cf8106086a0dcc007079d06ce484807c83530ebc03e419f836601f20ced2b100f9066677b807c832f316c03e4195800e3caa0c9c0071e6d06460038f7c831f4f0403e40e581ca01f20c6d2a700f9062e0418322830b17f403e417f832e01f20bdd2b500f905de11c807c82e7425403e417181064c720b5c083063d05260038ad6828f001c904413981060c7209ad13700f902a6054807c8263244c03e412f800e2092096c007201904a6503807c80b7016c03e412781060ba2063c083018d047e003829a823b0a5c03e40a1814201f208bc00707d1042e00383ee8203001c1f840f3800e0faa076c00704f90386003827881b7001c79640d5800e090a066c0070491014e029807c8193001c122402d810600b2062ca4b00f9029e053807c816f2cbc03e40af832a01f2051c19900f9027e00383f5012f2d245e7806116dd022600386bc80cf09349508066810f01f498d85cf00b62cba02cc07d000e016203dc10b0fdd01ae2d6825318d1019e0038cde80cb01f41c992b30fce0ed4525406380fa001c101908b039a00ea02cc5f314e200ea02bc07d000e05c2028c07d00b608445974029800e0c3c18983f08033020c03e83990032292a013c07d0c16014200fc01f0f4a1e643d98d56803f007c3d087ad1b35007e6a987931aa9002e003827a801301f412c8b0b02de26640538a4b1b8e0124141818c800f01f4052800908c24ddc0318001000e01ec01480a31b8e002c7558f4b02023d3a005c07d0012029423093771e99002605280090016007c21c858903ce009c7778eeb00fa028c6e380291d3e001c03d84f707f63b6a013c07d003e4a0420185890872079c230927d001201f400380a31b8e00c40148089100e203443d883d21ca1fbc74a8fa51f5a3b140af817304b63e2a00fc07d08c211a400480590b9e028c6e3800700623b4c00f86b90b260224403880b10f601d401387ef1f4a15747cf402780fa001c0518dc700622ff45dd8bfa803f002c769800900b23d3403e80a31b8e001c0188089101a22cc0438029015e099c2b48e3d0db9002e03e8461160e49dc26d807d019a1adc03e80a31b8e001c01880c9211e3ff2004c07d0012009c033400980fa002c2328197023e11a418c807d0afa122c2018465004e11a42e79279224a028c6e380070062021c01480090112201c405880d00ea22cc57d801f1d8a3e7c7d481f309ea17ec38680ec803f01f443d80a30fde371a004c07d000e00a40518e9f00123bba005c07d004e02948928465023e065c23483190d7215f4003802901463d340058e9f1dde05dc0048057003d002e03e80a31b8e001c8928f4d043e119408f81970d7215f4018807b005210240058ec51d8e0dac1fd90a703a2171475284ef04461da45f381cf154e104a005c07d000e44947a680a31b8e4f54204804d08ca047c0cb86b90afa00c404488071016203443d807511661fbc7fe907b00ca3a547d682231e3e03d417985fb039e0d0c7cf800b2501009e01380a480af01f4232811f0475009e03e8293019a11940038087014615f4358818b023e11a40f3819d028e025c0eb841f08424a7c2a5822104fe17341eb86cd016e40e419f80791ea1001e03e8007004e033402b8e1480b31ac4062405780fa02940138b3b001e0334031819d01b5009e01380571c2601f405282e300ae001c714401fa502002c00f4057814a01640708027000e00a402b816103123e8a02bc0a500b20384013800700523d8c0c4808300fa029402c843d08c249f40988577237613ec84884bf00ad0166041807d238a038421e846100521adc5838013215e09b408e806a804f020c03e80a508c200a42958027087a03848e280590d6e2c1c00990af04da01ae0948355001e059c0f780f3014e49f48d1806a80b3001c7a640279c2e001c052802708763852013c0a5022e01f4052846108d2173c70c808300fa17142958007014a11843c6876b0d1a12446c986b71c29001e0528007013e18440318001004e1ae43c4805905920b0c09391c502ae05540bd8767037e3d4479c873501aa097477e405980fa029400380270d72184403180010146371c597800f025a01641668fcf029104b603e80a508c2001c04f846907c2241202cc07d014a2cbc02c84611496) (q (ReplayFast.packedGroup 6 0xfcc7a68efd012201aa070c43d012a0554070406f83f606ec03741c3857e062a0e0c19501c23f3c01e80db046203245b341ab887a001a039c14900e506560528207049a233c06d8f4d04a63bf20c9c0ff00a605ac0a48041024a029a0c5c14903c1062619881ed248503a610a833f0199038e18880e901c6074403781e5042505ce06f80a9063102be61a8c31056a3092045c0af011505c6187830d023d05ae07f80530251059e0fd8058824b01cc543807080bf017c09240cd80be0332064c05f019101c60388dc680e701cc6e3406f80de371a03bc0771b8d05262068dc6823304646e341238246371a01ec03d1b8d00fe01f8dc6808301046e3405380a6371a013c027020d026e306809a828718f43614037884200da04cc09902d900e6348803880d708a403540b5831608ba045c0010a4501ee05a808a805f00bc113404f809e01ea055c0ab03dd005e00b80da8277093c06d4137a09a036a098c23701b504be06090a6803f18bc00f412d8f7617e2095c60d20ad034e07f80d2822f498406d410f958a036a086c0ff1605041e07f848881d703fc243407180a601c2039c05300e501be029806e8197013c2a640c18462036a05dc3a901670cdc080409f8216066a045c01b01660872017c0c1005d01ee29d854502d60312032c0ff24d501168c59233018900d60fb81888057192c309402781fe08b4243400780be03fc467900b008a47f4003815d028607bc01580350402051c032822100f606540c9807d0892009a03ec363044a0d5a03dc03500ca08844678201028e02a402f900b008a47f4003815d005603fc0a181ef011601ec03e8edf0462027203dc05f00f5022e01a80650442233c10081470152017c805804523fa001c0ae802b01fe050c0f7802700f707b409783f8804f001c0a1815d006a15f40138065090208844678201028e02a402f900b008a47f401580ff03de01ec04584df0455022e02f809f0276045c76f407b844a07e455f4065919e00d410081470152017c805804523fa001c0ae802b01fe050c0f78005022215f426d80270032082c2e681931dbe0e340e48bdd03da07e423b403580be233c8058045000e050c01a81dd011203f400281110036016c26884dd09b627dc06c80cd03f2076a01ac05f119e402c02291fd000e057401580ff028607bc05e81d30b2600d40a481f900ca036c3c6823116ea2dfc5b68b7316d61444372871506be240c17740658b26078405e84d501b61e341188b6b03462df201ac59303c2011402f88cf201647f4003815d005603fc0a181ef00f600d406b84d500c601944af83571e7101ee07f8057016e00ec0c681fb061e018c06581ce806b164c0f08403000a1a0c07f805700be233c805804523fa001c0ae802b028607bc00d805b13ee033409b831900ca1c0c3e184cb01b600d476e8039846201ea01ac6830f1a00d4118807b1f1500d61de835b17be2f845e8817d17a500ae07f813920321d9c555876504021be40318051019a00d401d4007919e47f480580ff000e4d3c769802b0a3a043c093801f007202243e780db010e08341de8f38807303fc093801f02720804330875f04361bb4106402b9da603fc8fe8007029607bc2c4934f119e00e41008221028e022c058819306c600ac08340b184360d5c50c8aae8117086c7a28be117be1e4c0954039800e008c07f91fd029607bc022934f0b12143c467900b0112015c3c680b1011614ac04784fb213200e409884bf0176152c39187cb0c1e16840b8805b02e60c6c79c835714320d6c1d1856d118a23c457b8b5c8163402c02f80ff000e4d3c04480871da647f40a581ef0b12008c467802b021a138426a87090a522bac21892f70292041c1ab8231221e3a2a04ec0b10511022e07f808901fa019402d8082803f16842234007a3fa011480588cf041203ac00f81f9095203fc0b380df013a12ec30b805f029204ec0e1808b0dde16d42d0810502660314086812d061a0ecc3878593000e0782096c0ff021a03140cc86ef0b6a168404e84bb00be04ec18c811f0e1a026c3368ef1022e12041ab842b1e7d045e5f68235022e08c464a4117846a1e541188c7a821b076419d81168117017c0e0821f0356042a00fc05f01d604ec07f91fd02ce037c10488cf025a071c0f9895f00a204bc04580191de2082c1b1801f09022fbc69e810c838f017c10480ff23fa059c06f812d008a03ac09d900b119e04dc0e0802b00c6422c05380b70266049c332800509b604420e0c0ff01160064778820b06c6007c2408bef021a08d43c78231192504de8fe8045119e03fc0ec810b03ce080403140eb919e03fc8fe81670386037c104805f01d604b409b81c1005628640e381d903cd071e07f808b0032027c0e3848103b5071e1b1819300fb08c403e41c180be03fc06f812d119e070c8fe81c103e6257c028812f04750706467900b23fa072402280ff00c608040e0413781fe059c06f805f024a071c10f8341047504b602291fd201603fc09c90190ece1d942c982010e121b3c37c84bb00c6139c028812c81d7233c07f91fd02ce070c06f8209008a402c02f81eb03f2185c04e80eb039204dc092821f068212a411dc0ff0456022e2c9820101161f9a115c01907f1072607f80050222164c26d8019028e1d9c1fb413780be052407f81c3026e16d422386ef0382) (ReplayFast.packedGroup 6 0x42c05280730de601b403e80a5007a036c21e80ff00260efc055823118e501ce3c6801d013d012e072833d00bd00f601e8072803b00c4052878d0b2a00740258079801a0094043404b80620e24004801d014a165409f803100fe000407f878d01a60d8c03c8019017611f4090804b17f213aa069c0a5003a1654018807f000203fc3c680870032011405d843b026a0cfc38583350322002c3c386d10b6a422c05b866d002d02ee00080ba804b000407f8019087610f4076401d8012029407f81d9076e036c0d28595000200c43c6837d037a071407989c1001a029c062833b001e007402482830446100c0698f9b08a2030435182b7004a2134712887b087a12d400c81c71ac20e6a069c0a50b2a000407f81bd0f1a0764018837d01e60cec062800d1382036c0d280d30ab63cfc39b80c10d462a0c65c866d0089034e00480a50b2a000407f81c50f1a0764018837d01e60cec188800d1382036c0d280d309ce08648078b6481a71e3425d86d3201e08c41cd40bb831e011205cc3b116fe0ad45ef40b587621eac3c88be081630f1404b400d801225fc0068766813b00240b4404f81b61a7402783c51dd9013e34183e502fe029407f878d17be1e443d48be117aa013c2a2847b014e031400d800f01ba0d0419f809681330ed408e80c4811348a414f80c4810f021c5f08bdf0f262f52043c08718421eb460140878f2a1e84600407f84ea01f2038c119007e01c2036c051067e02440c980d48063029403f8b9d00622e243cf87950f421e6c5cb8b9b17222e644c784df090201b2018c07f173a00c405280ff0f1a04040598339067601b45cc87970f322e5c2408b9080ff029407f878d00fe0216027801880ff00c405280ff0f1a01fc5cb847d010a2e2405d8101067201b2042c009014a01fc5cb847f172210ec3d987ad010901fe00480a5087601fc5c487b10f5602165cc812d173501fe01880a501fe1e340dc80bb02020ce45cc806d0f5e11ec5c8406d968a2d9c5c5806100ed013e07f802f009e1e0408381f10cda151c062405d81fe10ec017804f0ca100c600480a501fe1e3400080db00622e7442f8045003204d40c7843b223a2e6c21183d907162e2419883350f4e01b2018c76900fe165405240238012000404c401797b602143d68bfc8013036c0118f4f002e3d34004805d0112027400b81950c0235ac39a8031010e3d2c79c81df029a3aaa04ec01700fa3832044c6a30011021e00b802300121e340449279014901961c0810a8047029400b807d0046162421c81068047005c0ca85890872008c30680090f1a01740c180e100ca002403f878d00ba03040a3809c80cb00242c48017032a18343c68439030601fc1c4806480ff2e445ce87990f421e4c5cc8b89068a2e6a032c01701da00243c68023021606542c484390c1a036c083818317222e743d085028047005c03f8f4c8013002404381411da5002604380fd00120294032805d01b6005c095810d00461a0c7a68403016a00ce0198dee8013021c06d80171de23eac23a81530b1a03fc0cb81750d06100c03e8008810f021c0524033806604ba043c05d00ca036c05880d31c5a03040af812b18c2387c04383bd16f202e45ec40d3802e01742c48439020e3d343418023080602d406d40b1802e01742c48439020e3d3434180230806036c05880b58226096406940b180ba0194716812b0385023e05980c11685019600b807c801300047b38ec71c5a002474b405d83d2029201bc14901d5005e0dd80b5087e02940c580650d66140427e84ff006e02c47068683020a01740af821b002e036c428897680bb069c0588e0d01b6023c032864b0d06058c0d8823100ba094483a880f100e24947ea82bd078a3d9c74b90b51d8d017673a8ea51e3e3c6c02e8f20820b10fc052818b01623834769815902ea100c00b80b11c1a036c032868301a625da07ec1531da502d60328037087e0414052408f80ca10fc0478575006d02c60528161029610fc07f80ab00ca1acc325802f02ba02d42c4818b01b6055c052900b0462032435980130c96042c07e800f1f9e18e4058809d1dbd030e9b080c300e201dc02088ca838f32942988c50825f04bc71541c391ce38aa0e0c23107390196052843f00c906ee2c480a48357084406640e380b6014c89c8a7106620332040c0ff016e029c01e8fcf0102038c0cf81330439060e00c8663011d04060ec81008167076405940e181220cdc19f841281a7203c405892500ea0304069406f81fe014c053818d02d600f403740d38572258c1418049016d02e619b809080ab01540cf4095a01601f2048c051019901fe052807d1c1a03fc0a080db02ea100c0cb86830b22000475581531e96002473f407d809a0292035c09717021e543cd8b7f16fa04e40c1404d887a03fc035815d009a014c01e80a7031a02540a580e302c2070a026c04d035601ac0b081c080d7013421e806b0382001c0c9406b9e9a10f40ca8d4902b600d403582011e923bf47a586db1ea101ae6a483f302b6013421e808700d60444002814909b6032438b406b8112164c0c58e7f1dfa3b4c05c8f4e809b10f40ce840301a616540d2813d00023d3407f806b1a92233c0ab80ab1e923aac7a58f3900fe13d402680c111121ce47a78415026a08843b38f510ab601f44e08ca280d703840d280c901b6)))) (q (q (ReplayFast.packedGroup 6 0x66a000c0a501fe0044006824d032a00ac02b878d087600bc2d885b300b60c3c0cc81cd005a1c3c01080150002005c0ea81270c5206041054017801a09341ff40158b661e34187870f014a066421d802f002203fc014823f041610b431481268023003412680a501fe00740ca801f00b602a40288015039a004402c40158f1a007c187904b002e00a40528051062e00340ca843b005e006c126801d119e010402380db00be0d842098481016237ea008c0ff087604e400891d10866005200fc009014a00340ca843b01fe04e43c6824d003a009c4c5801f005e005c8e88143004a075c04181d90079009e32980e30075009621d86530c960154302809a803700247a4802501b6005c76980a50e5e03fc2b48b3f086a203427784f5107a08cc0b780a7018a006c0498eaa804b0034052801d002e1cbc07f8053014e05bc06d8ed3004a15a4119883b1162145427780ff00a60634020816b049a065400a819f02cd00960048f48803b003400c8009014a03fc0068195087604e400b824d0f1a3f3c009800f00ca22ac1aa80b720a60d7200cc1311df9005e00680a50f1a005c0aa80a50f1a003400c8121040e002407f8595002e04fc0d280db0002093421d8651033a05e420186350c56049c11c83df0e06102c00e8251007238aa00ec0db00723c7a00cc78d014a003400c859501fe0004044904b082500661c0801780121654000824d01fe261c3b3843b0ca205e409c86350c5621540938239022a06a489c86c4801b02943c68031002e165400c8025003a0dfc006402581fe00941ec80ba803b005c00e8151003200c43c680a501fe076400b8595003a008c07989c106760304212839a8033007400b80a50b2a00c43c6815100f1005e01880a50f1a005c21d802f0032009c31c803c804f00643c680a5002e10ec0178035004e120404340198f1a029400b843b005e007401180db006203fc05980d300d6070200bc009014a00d400e8023006203fc3c680170166472406980a501b61e3400c802f08fa01ca00cc0c10739005e00480310f1a005c1c48766802f029400e803500fa006401880ff00861354270801700f601c200bc035014a1e3400e802300fa010c26d8087005e11f4018809f009e005a017c0ff0109006601a80310f1a0894017801900c6010e05280ff0f1a0f940cd847d010900663c68031003200be1bb810a80330294021843b0f1a089401880ff00320e141f2819b0c9600ba00cc0a5087603fc055809d0012029421d80ff0f1a022c0c3801910aa066a021c0a50876007401180db00621e3403f80070026042c0648231239500d600e8031014a03fc3c68035087a04448ce8043019e035c022864d0c5a0894093805709d2125c25d404580fa00d2021c009014a00d421e81e10f1a03fc8ce8019003a01ec018811100fe25fc08580430336137c26980d8806b0024052803101fe1e3401a80d3008a017426f808701f6122a02ec01d014a03fc01a878d01a6011402e807b00620184075848b0876134c047807180e20362047c0a5003a008c06d80310f1a018c05a80510311018e004922c80c3007405280ff0046036c01a878d01a6011402e80310d0601b404b83c51bf6018404384d3044a007405280ff00f6008c06d80d9001e25dc05b880f05063c4a030c00901f501760048031014a1e342be846f01f6021a022c78d014a03fc01a80d3003a008c018808f008a15f402e91cd013e01b40308063099e028c065406380da03fc08480a90f0a002c07382f5008e018a030c00901b6025c1e2912f17da2d440308b7e808b002407f807b0032011421d80a9013204243c380ed0016051423884d30982122c30d80e70cda05dc0944035814a007401880ff0f1a00d404780b900320114054809902121e1c369814707ca11fc33684eb01de031205cc01d014a00d42be848b01fe02e42a484eb01a2138a05cc1b30406031204fc0ed0061023e07f80890afa0e240064035801200c43c6803500d603ec1b04071808e002a035c37f021500d6052801d004603fc3c6838f0336076401480b3021201ac1ce4023829201c200ec0090046027c018801d014a03fc3c68035011e006402280990f0e1b4c10c814707ca11f423f91a4811f00d404f801d014a03fc3c6819b020202cc19c839d018201de0a4807680d701840474035813e00c401a801d014a03fc3c680d300d602e404384df09b6134c1c180d5031a014c06d806d012e0f1473680bf0f2a2fcc8628b5081ab002405280ff00fe059406f831900a201dc04b80db078a3b4a05fcbbf16a602fc5fa40b9801201ac3c680a501fe00740118031006a01fc022809902e60592035c009067e0c34187878d014a03fc00e80d3013e00c401a807f02ca035404384db01b602d423f806b0c9618b4093811f02660312035c009067e0d0403b80a50f1a03fc06980c100d502d605a80b881ab0cd4385833f061a1e3405280ff003a034c0118031006a01fc00c80450f0e10ec368800b0b6a422c05b866d0ce6035423d8c8c81ab1e340c8801681a70cec0804023806200d403f8022813f00c41c4803480e70304143403d814a00f408340358012007401880a501fe1e340858035001a25fc3b3857d0876022401ec24101d500d600480a501fe1e3401e8073087a00d400c4073801200740b6403d801200740b6878d003a) (ReplayFast.packedGroup 5 0x7400580db077a164c00283b70029009e1c48032802b00b40d681a114f600cc1c480150562009a019c009034e05a40c28f3f0aba3e1a018c0db003a164c1db80308053002c01180db005206ac1db85930fda0074018c02f035e46d427081fc805f2dd415a8bfc805b00b415a82af18dd00b668b82ab193d00ae0638c38805305ac04883b7055a036a013c2a9056631c2006c0091c21002e00e801f001600342c98021034e036c07f80c1003237bc7a680f70d3600cc3568b7b00962d3200cc019167d008621d86b3020d003600e80db077a003200dcf4101b603241f9823117722dda005c01d034e014c010800b010201f2005c01f001610ec00d400b8002064c01080ff00a6029c0c6816b003e00740d383b70b26052424580c3004a009c26784d901e21f3c3e1806700162e445c78b9d171a05f45cd402782d603fc0a4801f003a069c029818d014e00842c9848b0186037c0c980250246169c465825e804b0524245816b00ee232c19f81b509d90086004805302f606da00fc0011ea100760008f511da6069476980a503ea3d3406d92611da6029407f83b71c1a053c21e813d0b2a0784201801d003e072c05380f502aa012404a80250002036c74b8ec71e8a01a4790401f8002053c09e8595000a007c00e816f004a3b1c004800100423e82012c1f500f900860008e971f5a03e48a5401f8c9601f200ec07d0ca201ba00dc6b3006d00664058075021d005e0a480a4802b005424d82b506f500566368c5f055e3192009c0cd0626078a008c313061a0332007c195026d0036009807c8003029407f800d049a00440ca843b00560054029816b031a07ec000807709be062a000c0a5001a00040078015003e05aa00ac0db0f1a02940068195087600bc0088001001e03fc00a80b301a6070200ac0db0f1a02940068195087600bc00880010336021c26d84df019208c404b8b7f0f2a2e02007c01902aa04ec77e4001801a093405280ff0f1a00040078195087600bc0718027014e01440ff8225002a005a007c0a50036007400780b7003f0044006824d014a03fc3c68195087600ac01781710202066a00ec0010022003412680a501fe0654015805900a2009a00dc001001a0934052878d00da08940ff4017802206fc1b14015814a03fc0de80a68003003412680a5002203fc3c68195087600ac2d9802f002e000400780b7014e00ec0b88015037a00a200ac78d0e1e005200bc78d014a00340ca843b005e0044126802b01fe01442db803b00a6024419b819a8003029407f8011001a09340ca802b08761e34000803b133e089400b81d9065e0de407940178f1a029401780158022)) (q (ReplayFast.packedGroup 4 0x438687ed023600741de8005017a004c0138b4f005200b40574029866200d45a340278026002c08d8023017a00bc6208331006a30fa009c01d0016008c05e81af005e0cc45ff8035176500460058001023600742c98b4d035e2ff2000c0090016008c06d83b70b26001407f801d034e00a4018803300261fac0748011019a032402d8317041e0814056852b0002009c154802b035e273467b402b803a069c00480c702d20e2461a4027803a345c0d7802a8003074c00e83b9077a0f0c05e82b3055e009c0d780370002031c6174001855e074c00e83b9077a0f0c05e87e900020b9c0638c368003000442989ff0d221dca01bc0c71879009e0008d1b199234543f4864f0d32343a009c00b006200cc014801d0046036c1de8593000a02f43dd8013006e0acc15780271a32332401a87e91a1d009e0058023017a00740d78027199a30bc01a80cf198500de00580bd004600741de8005006e06bc01380390552347461c8035019e344201cc0bd1a0a30d401a80cf19ad009e53d8026806f35e468b8035055234b43f48cf6806b00040d181d30191004e00580310066008c07f8012806706ac01140318052002c06d83b70b26007401887eb002a0ecc01781af006a028401981fc806b00740d683b70d2900ce0638217021100b61b98026802b) (q (ReplayFast.packedGroup 3 0x38141f98a870452157464d401b8506003a003c019000d003e001800e8033014c001c00300323832001c0030c2201f2001c003002b007c00280210149004e01280a48023064c052400f82d60292004c0a5001206da005d1b50149000600082ba800f040c05340058b260292001c00f014a01347144001814a007c00e800b0046000435686b301b60ef40d3800500063d32002c023087a056c003801a8007002408b8e2b1c4a387c09781450006162c1fd40018b26002c01180bd003a0edc06d800102361c343f68011055e001400a8331002606bc68c80351a1d004e61d8035186d0016005802301b600441598593076e) (ReplayFast.packedGroup 2 0x380db000a203c492801b00060002002c08d0009000e34180030016007a001c003002d001e00a8194800b0064001800502f6001c01f8008800f000c00b800f000604940034005801a0014709400d802a01f2002c01f00060054003800f001a036c7148005034a00440098ea11bfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33511 : (runProg 6 (evenMask 217) (s33511,get4 s33511 0) p33511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h38 h52 h72 h78 h85 h98 h99 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have u35 := (R (R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98) u99 99)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s33511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z4344,Z932,Z932⟩,⟨(R u35 (R Z1791 u33 33) 35),(R (R Z4887 u8 8) u72 72),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u37 Z2703 37),(R (R Z6946 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3649,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1147,Z4524,Z1147,Z1147⟩,⟨Z2054,Z5369,Z2054,Z2054⟩,⟨Z2858,(R (R Z7221 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z590 u44 44),Z3875,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1357 u89 89),Z4668,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2311 101),Z5499,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,(R (R Z7496 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z753,Z4100,Z753,Z753⟩,⟨(R u78 Z1542 78),(R (R Z4798 u8 8) u72 72),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u108 Z2468 108),Z5851,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3257,Z7675,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,Z4390,Z985,Z985⟩,⟨(R u101 Z1892 101),(R (R Z4903 u8 8) u72 72),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2776 u38 38),Z6989,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z343,Z3713,Z343,Z343⟩,⟨Z1199,Z4556,Z1199,Z1199⟩,⟨(R (R Z2138 u34 34) u44 44),Z5400,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u52 Z2876 52),(R (R Z7297 u34 34) u98 98),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z3990 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1397 27),Z4700,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u78 Z2368 78),Z5591,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u121 Z3138 121),(R (R Z7530 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z774,Z4212,Z774,Z774⟩,⟨(R u27 Z1572 27),(R (R Z4819 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2519 121),Z6730,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3274,(R (R Z7758 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z4442,Z1032,Z1032⟩,⟨(R u101 Z1940 101),Z5039,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2801,(R (R Z7058 u34 34) u98 98),Z2801,Z2801⟩⟩,⟨⟨(R Z480 u14 14),Z3757,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1229,Z4588,Z1229,Z1229⟩,⟨(R u108 Z2252 108),Z5417,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z2910 u116 116),(R (R Z7357 u34 34) u98 98),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4022 u8 8) u72 72),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1430 91),Z4732,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z5734,Z2415,Z2415⟩,⟨Z3187,(R (R Z7585 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z809,Z4258,Z809,Z809⟩,⟨Z1622,(R (R Z4838 u8 8) u72 72),Z1622,Z1622⟩,⟨Z2594,Z6795,Z2594,Z2594⟩,Z3294⟩⟩,⟨⟨⟨Z161,Z3575,Z161,Z161⟩,⟨Z1115,Z4482,Z1115,Z1115⟩,⟨(R u101 Z1988 101),Z5314,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2833,Z7174,Z2833,Z2833⟩⟩,⟨⟨(R u91 Z541 91),Z3820,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1321,Z4632,Z1321,Z1321⟩,⟨(R u108 Z2269 108),Z5457,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2950 57),(R (R Z7424 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z717 78),Z4060,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1509,(R (R Z4780 u8 8) u72 72),Z1509,Z1509⟩,⟨Z2444,Z5775,Z2444,Z2444⟩,⟨Z3207,(R (R Z7622 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z907,Z4296,Z907,Z907⟩,⟨Z1649,(R (R Z4858 u8 8) u72 72),Z1649,Z1649⟩,⟨(R u52 Z2655 52),(R (R Z6845 u34 34) u98 98),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),Z4352,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u52 (R u35 Z1828 35) 52),(R (R Z4891 u8 8) u72 72),(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨(R u101 Z2734 101),(R (R Z6959 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3665,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1173,Z4532,Z1173,Z1173⟩,⟨(R Z2061 u72 72),Z5373,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2862,(R (R Z7228 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨(R u108 Z595 108),Z3882,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1372 27),Z4676,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2320 101),Z5506,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u108 Z3090 108),(R (R Z7502 u34 34) u98 98),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z758,Z4108,Z758,Z758⟩,⟨(R u78 Z1546 78),(R (R Z4802 u8 8) u72 72),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u108 Z2472 108),Z5857,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R Z3262 u123 123),(R (R Z7692 u34 34) u98 98),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z1002 52),Z4406,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1896 101),Z4947,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2780,(R (R Z6998 u34 34) u98 98),Z2780,Z2780⟩⟩,⟨⟨(R Z349 u72 72),Z3719,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1203,Z4564,Z1203,Z1203⟩,⟨(R u108 Z2147 108),Z5404,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2888,(R (R Z7321 u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨(R Z640 u14 14),(R (R Z3998 u8 8) u72 72),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u27 Z1401 27),Z4708,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,Z5606,Z2376,Z2376⟩,⟨(R u121 Z3149 121),Z7565,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z783,Z4224,Z783,Z783⟩,⟨(R u91 Z1586 91),(R (R Z4823 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6746,Z2541,Z2541⟩,⟨Z3278,(R (R Z7766 u34 34) u98 98),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z88,Z88⟩,⟨(R Z1040 u116 116),Z4450,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 (R u35 Z1959 35) 37),Z5194,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨Z2805,(R (R Z7101 u21 21) u85 85),Z2805,Z2805⟩⟩,⟨⟨Z488,Z3763,Z488,Z488⟩,⟨Z1236,Z4600,Z1236,Z1236⟩,⟨(R u108 Z2256 108),Z5424,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7386,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4030 u8 8) u72 72),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1483,(R (R Z4740 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2427,Z5741,Z2427,Z2427⟩,⟨Z3194,(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u78 Z819 78),Z4270,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1628,(R (R Z4845 u8 8) u72 72),Z1628,Z1628⟩,⟨(R (R (R Z2641 u99 99) u116 116) u123 123),(R (R Z6810 u21 21) u85 85),(R (R (R Z2641 u99 99) u116 116) u123 123),(R (R (R Z2641 u99 99) u116 116) u123 123)⟩,Z3298⟩⟩,⟨⟨⟨Z165,Z3591,Z165,Z165⟩,⟨Z1135,Z4494,Z1135,Z1135⟩,⟨Z2011,Z5321,Z2011,Z2011⟩,⟨Z2839,Z7186,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z550 91),Z3833,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1329 u25 25),Z4642,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2273 108),Z5463,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2955 57),(R (R Z7447 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z721 78),Z4072,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1518,(R (R Z4785 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2451,Z5782,Z2451,Z2451⟩,⟨Z3211,(R (R Z7630 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z914,Z4306,Z914,Z914⟩,⟨Z1653,(R (R Z4864 u8 8) u72 72),Z1653,Z1653⟩,⟨(R u52 Z2659 52),Z6873,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z967 91),Z4360,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R (R Z4895 u8 8) u72 72),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,(R (R Z6965 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z290 78),Z3689,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1183,Z4540,Z1183,Z1183⟩,⟨(R u57 Z2076 57),Z5378,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u52 Z2866 52),(R (R Z7252 u34 34) u98 98),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z602,Z3890,Z602,Z602⟩,⟨(R u91 Z1381 91),Z4684,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,Z5517,Z2341,Z2341⟩,⟨Z3105,Z7516,Z3105,Z3105⟩⟩,⟨⟨Z763,Z4118,Z763,Z763⟩,⟨(R u27 Z1558 27),(R (R Z4806 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2476,Z5863,Z2476,Z2476⟩,⟨Z3266,(R (R Z7742 u34 34) u98 98),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3443,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z1008 52),Z4416,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1901 101),Z4955,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2786,Z7025,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z411 1),Z3743,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1212,Z4572,Z1212,Z1212⟩,⟨(R Z2168 u98 98),Z5408,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2895,(R (R Z7327 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z647 78),(R (R Z4006 u8 8) u72 72),(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1422 91),Z4716,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z5641,Z2389,Z2389⟩,⟨Z3160,(R (R Z7573 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4238,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1596 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,(R (R Z6754 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3282,Z7810,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3550,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1107,Z4460,Z1107,Z1107⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5207,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨Z2813,(R (R Z7118 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨(R u78 Z498 78),Z3803,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1245,Z4612,Z1245,Z1245⟩,⟨(R u108 Z2260 108),Z5432,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2939 121),(R (R Z7412 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4038 u8 8) u72 72),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z4749 u8 8) u72 72),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2432,Z5749,Z2432,Z2432⟩,⟨Z3198,(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4278,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1640,(R (R Z4850 u8 8) u72 72),Z1640,Z1640⟩,⟨(R (R Z2646 u99 99) u123 123),(R (R Z6817 u21 21) u85 85),(R (R Z2646 u99 99) u123 123),(R (R Z2646 u99 99) u123 123)⟩,Z3302⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3614,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1139,Z4506,Z1139,Z1139⟩,⟨(R (R Z2035 u8 8) u38 38),Z5336,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2849,(R (R Z7202 u21 21) u85 85),Z2849,Z2849⟩⟩,⟨⟨(R u91 Z558 91),Z3860,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1344,Z4652,Z1344,Z1344⟩,⟨(R u37 Z2278 37),Z5479,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2975 121),(R (R Z7452 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z726,Z4082,Z726,Z726⟩,⟨(R u78 Z1534 78),(R (R Z4789 u8 8) u72 72),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2460 u44 44),Z5828,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R Z3234 u59 59),Z7640,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z923,Z4318,Z923,Z923⟩,⟨Z1657,(R (R Z4872 u8 8) u72 72),Z1657,Z1657⟩,⟨(R u52 Z2663 52),Z6918,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3386,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z977 91),Z4370,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z4899 u8 8) u72 72),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2766,(R (R Z6970 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨(R Z321 u8 8),Z3694,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1195 u85 85),Z4548,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2106 121),Z5393,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 Z2871 52),Z7280,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z3982 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4692,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2358,Z5569,Z2358,Z2358⟩,⟨(R u57 Z3123 57),(R (R Z7525 u34 34) u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z770,Z4202,Z770,Z770⟩,⟨(R u27 Z1565 27),(R (R Z4810 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2481,Z5871,Z2481,Z2481⟩,⟨Z3270,(R (R Z7747 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,Z4430,Z1021,Z1021⟩,⟨(R u101 Z1933 101),Z4975,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2794,(R (R Z7043 u34 34) u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z450 65),Z3750,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1224 u8 8),Z4580,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2203 108),Z5413,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2905,(R (R Z7333 u34 34) u98 98),Z2905,Z2905⟩⟩,⟨⟨Z670,(R (R Z4014 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1426 91),Z4724,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z5691,Z2406,Z2406⟩,⟨Z3178,(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),Z3178,Z3178⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4250,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1614,(R (R Z4834 u8 8) u72 72),Z1614,Z1614⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6769 u34 34) u98 98),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,Z4468,Z1111,Z1111⟩,⟨(R u37 Z1973 37),Z5264,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2827,(R (R Z7134 u34 34) u98 98),Z2827,Z2827⟩⟩,⟨⟨Z509,Z3814,Z509,Z509⟩,⟨(R Z1251 u72 72),Z4624,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2265 108),Z5441,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2946,(R (R Z7418 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4046 u8 8) u72 72),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1502,(R (R Z4773 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2437,Z5768,Z2437,Z2437⟩,⟨Z3203,(R (R Z7610 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z898,Z4288,Z898,Z898⟩,⟨Z1644,(R (R Z4854 u8 8) u72 72),Z1644,Z1644⟩,⟨(R u52 Z2651 52),Z6833,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3306⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3620,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1143 u85 85),Z4516,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2045,Z5352,Z2045,Z2045⟩,⟨Z2854,Z7210,Z2854,Z2854⟩⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,⟨Z1353,Z4660,Z1353,Z1353⟩,⟨(R u37 Z2296 37),Z5492,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2979 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z733,Z4092,Z733,Z733⟩,⟨(R u78 Z1538 78),(R (R Z4794 u8 8) u72 72),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2464,Z5847,Z2464,Z2464⟩,⟨Z3245,(R (R Z7649 u34 34) u98 98),Z3245,Z3245⟩⟩,⟨⟨Z927,Z4328,Z927,Z927⟩,⟨(R u35 Z1773 35),(R (R Z4882 u8 8) u72 72),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u52 Z2667 52),Z6931,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z933,Z4346,Z933,Z933⟩,⟨Z1818,(R (R Z4888 u8 8) u72 72),Z1818,Z1818⟩,⟨(R Z2722 u21 21),Z6948,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3651,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,Z4526,Z1148,Z1148⟩,⟨Z2058,Z5370,Z2058,Z2058⟩,⟨Z2859,(R (R Z7224 u21 21) u85 85),Z2859,Z2859⟩⟩,⟨⟨(R Z591 u44 44),Z3879,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1358 u89 89),Z4670,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u101 Z2313 101),Z5501,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3052,(R (R Z7498 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z754,Z4102,Z754,Z754⟩,⟨(R u78 Z1543 78),(R (R Z4799 u8 8) u72 72),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2469,Z5852,Z2469,Z2469⟩,⟨(R Z3258 u123 123),Z7676,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z4394,Z989,Z989⟩,⟨(R u101 Z1893 101),Z4931,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2777 u38 38),(R (R Z6993 u34 34) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z346,Z3715,Z346,Z346⟩,⟨(R Z1200 u85 85),Z4558,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2140 u44 44),Z5401,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u52 Z2877 52),(R (R Z7307 u21 21) u85 85),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z3992 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1398 27),Z4702,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2369,Z5596,Z2369,Z2369⟩,⟨(R u121 Z3142 121),Z7552,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z775,Z4214,Z775,Z775⟩,⟨(R u91 Z1580 91),(R (R Z4820 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z6731,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3275,(R (R Z7760 u34 34) u98 98),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u116 116),Z4444,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1941 101),Z5042,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2802,(R (R Z7072 u34 34) u98 98),Z2802,Z2802⟩⟩,⟨⟨(R Z481 u14 14),Z3758,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1231,Z4590,Z1231,Z1231⟩,⟨(R u108 Z2253 108),Z5418,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z2911 u116 116),(R (R Z7359 u34 34) u98 98),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4024 u8 8) u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1446,(R (R Z4735 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2417,Z5735,Z2417,Z2417⟩,⟨Z3188,(R (R Z7586 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨Z813,Z4262,Z813,Z813⟩,⟨Z1623,(R (R Z4842 u8 8) u72 72),Z1623,Z1623⟩,⟨(R u52 (R u35 Z2597 35) 52),(R (R Z6796 u34 34) u98 98),(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,Z3295⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3578,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1132,Z4484,Z1132,Z1132⟩,⟨(R u101 Z1998 101),Z5315,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2834,(R (R Z7175 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z544 91),Z3823,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1323,Z4634,Z1323,Z1323⟩,⟨(R u108 Z2270 108),Z5460,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2951 57),Z7428,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z718 78),Z4062,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1511,(R (R Z4781 u8 8) u72 72),Z1511,Z1511⟩,⟨Z2445,Z5776,Z2445,Z2445⟩,⟨Z3208,(R (R Z7624 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z909,Z4298,Z909,Z909⟩,⟨Z1650,(R (R Z4861 u8 8) u72 72),Z1650,Z1650⟩,⟨(R u52 Z2656 52),(R (R Z6846 u34 34) u98 98),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3375,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),Z4354,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u52 Z1837 52),(R (R Z4892 u8 8) u72 72),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 Z2738 101),(R (R Z6960 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3666,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1180,Z4534,Z1180,Z1180⟩,⟨(R Z2062 u72 72),Z5375,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2863,(R (R Z7238 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨Z596,Z3883,Z596,Z596⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4678,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z2322 101),Z5507,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u108 Z3094 108),Z7504,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z759,Z4110,Z759,Z759⟩,⟨Z1548,(R (R Z4803 u8 8) u72 72),Z1548,Z1548⟩,⟨(R u108 Z2473 108),Z5860,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R Z3263 u123 123),(R (R Z7695 u34 34) u98 98),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3437,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,Z4408,Z1003,Z1003⟩,⟨(R u101 Z1897 101),Z4948,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2781,(R (R Z6999 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R Z350 u72 72),Z3722,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1206,Z4566,Z1206,Z1206⟩,⟨(R u108 Z2155 108),Z5405,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2889,(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),Z2889,Z2889⟩⟩,⟨⟨(R Z642 u14 14),(R (R Z4000 u8 8) u72 72),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u27 Z1403 27),Z4710,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,Z5610,Z2382,Z2382⟩,⟨(R u121 Z3150 121),(R (R Z7567 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z784,Z4226,Z784,Z784⟩,⟨(R u91 Z1590 91),(R (R Z4825 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,Z6748,Z2548,Z2548⟩,⟨Z3279,(R (R Z7767 u34 34) u98 98),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3539,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u116 116),Z4454,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1960 37),Z5197,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,(R (R Z7104 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z491 78),Z3764,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1238,Z4602,Z1238,Z1238⟩,⟨(R u108 Z2257 108),Z5427,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2931 121),Z7390,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z706 78),(R (R Z4032 u8 8) u72 72),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z4744 u8 8) u72 72),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2429,Z5743,Z2429,Z2429⟩,⟨Z3195,(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z828 u72 72),Z4272,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1629,(R (R Z4846 u8 8) u72 72),Z1629,Z1629⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z6812 u21 21) u85 85),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3299⟩⟩,⟨⟨⟨Z176,Z3596,Z176,Z176⟩,⟨Z1136,Z4498,Z1136,Z1136⟩,⟨(R Z2032 u38 38),Z5322,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2840,Z7188,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z554 91),Z3854,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1330 u25 25),Z4646,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2274 108),Z5466,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2956 57),(R (R Z7448 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z722 78),Z4076,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R Z1526 u14 14),(R (R Z4786 u8 8) u72 72),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2455,Z5783,Z2455,Z2455⟩,⟨Z3219,(R (R Z7631 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z916,Z4308,Z916,Z916⟩,⟨Z1654,(R (R Z4865 u8 8) u72 72),Z1654,Z1654⟩,⟨(R u52 Z2660 52),Z6877,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z4364,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),(R (R Z4896 u8 8) u72 72),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2755,(R (R Z6966 u21 21) u85 85),Z2755,Z2755⟩⟩,⟨⟨(R u78 Z293 78),Z3690,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1184,Z4542,Z1184,Z1184⟩,⟨(R u121 Z2093 121),Z5379,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2868,(R (R Z7254 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨Z603,Z3891,Z603,Z603⟩,⟨(R u91 Z1387 91),Z4686,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2351 u14 14) u38 38),Z5535,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u57 Z3106 57),Z7517,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,Z4120,Z764,Z764⟩,⟨(R u27 Z1559 27),(R (R Z4807 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2478 108),Z5865,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3267,(R (R Z7743 u34 34) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3445,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1010,Z4422,Z1010,Z1010⟩,⟨(R u101 Z1902 101),Z4959,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2788,Z7026,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z434 65),Z3746,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1216,Z4574,Z1216,Z1216⟩,⟨Z2170,Z5409,Z2170,Z2170⟩,⟨Z2899,(R (R Z7329 u21 21) u85 85),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z648 78),(R (R Z4008 u8 8) u72 72),(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1423 91),Z4718,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z5643,Z2392,Z2392⟩,⟨Z3172,(R (R Z7575 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨(R Z800 u14 14),Z4242,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u91 Z1597 91),(R (R Z4831 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,Z6758,Z2585,Z2585⟩,⟨Z3283,Z7835,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,Z4462,Z1108,Z1108⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5224,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨Z2815,(R (R Z7129 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z499,Z3809,Z499,Z499⟩,⟨(R Z1248 u72 72),Z4614,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2261 108),Z5434,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4040 u8 8) u72 72),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z4750 u8 8) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2433,Z5750,Z2433,Z2433⟩,⟨Z3199,(R (R Z7606 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z883,Z4280,Z883,Z883⟩,⟨Z1641,(R (R Z4851 u8 8) u72 72),Z1641,Z1641⟩,⟨(R u52 Z2648 52),(R (R Z6819 u34 34) u98 98),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3303⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3615,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1140,Z4510,Z1140,Z1140⟩,⟨(R (R Z2037 u8 8) u38 38),Z5341,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2850,Z7204,Z2850,Z2850⟩⟩,⟨⟨Z560,Z3861,Z560,Z560⟩,⟨Z1347,Z4654,Z1347,Z1347⟩,⟨(R u37 Z2281 37),Z5488,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2976 121),Z7474,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z728,Z4084,Z728,Z728⟩,⟨Z1535,(R (R Z4790 u8 8) u72 72),Z1535,Z1535⟩,⟨(R Z2461 u44 44),Z5839,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R Z3236 u59 59),(R (R Z7644 u34 34) u98 98),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z924,Z4320,Z924,Z924⟩,⟨Z1658,(R (R Z4874 u8 8) u72 72),Z1658,Z1658⟩,⟨(R u52 Z2664 52),(R (R Z6922 u34 34) u98 98),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),Z4380,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1889 101),(R (R Z4900 u8 8) u72 72),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2768,(R (R Z6972 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R Z322 u8 8),Z3696,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1196 u85 85),Z4550,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2109 121),Z5397,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u52 Z2872 52),Z7281,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z3984 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1394,Z4694,Z1394,Z1394⟩,⟨(R u78 Z2359 78),Z5571,(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R u121 Z3132 121),(R (R Z7526 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,Z4204,Z771,Z771⟩,⟨(R u27 Z1566 27),(R (R Z4811 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2485,Z5872,Z2485,Z2485⟩,⟨Z3271,(R (R Z7754 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3470,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1026,Z4432,Z1026,Z1026⟩,⟨(R u101 Z1934 101),Z4976,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2796,Z7051,Z2796,Z2796⟩⟩,⟨⟨(R Z455 u89 89),Z3752,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1225 u8 8),Z4582,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2222 u99 99) u123 123),Z5414,(R (R Z2222 u99 99) u123 123),(R (R Z2222 u99 99) u123 123)⟩,⟨(R Z2906 u116 116),Z7338,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4016 u8 8) u72 72),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1427 91),Z4726,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2411,Z5710,Z2411,Z2411⟩,⟨Z3180,(R (R Z7580 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u78 Z804 78),Z4252,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1616,(R (R Z4835 u8 8) u72 72),Z1616,Z1616⟩,⟨(R (R Z2591 u98 98) u116 116),Z6773,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,Z4470,Z1112,Z1112⟩,⟨(R u37 Z1974 37),Z5292,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2829,(R (R Z7135 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u27 Z518 27),Z3816,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1252 u72 72),Z4626,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2266 108),Z5443,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2947 57),(R (R Z7420 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4048 u8 8) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1504,(R (R Z4776 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2438,Z5769,Z2438,Z2438⟩,⟨Z3204,(R (R Z7618 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z901,Z4290,Z901,Z901⟩,⟨Z1646,(R (R Z4855 u8 8) u72 72),Z1646,Z1646⟩,⟨(R u52 Z2652 52),(R (R Z6840 u34 34) u98 98),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3307⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3642,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1144 u85 85),Z4518,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2048,Z5363,Z2048,Z2048⟩,⟨Z2855,(R (R Z7215 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨(R Z587 u44 44),Z3868,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1354 u89 89),Z4662,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u101 Z2304 101),Z5493,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4094,Z739,Z739⟩,⟨Z1539,(R (R Z4795 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2465,Z5848,Z2465,Z2465⟩,⟨Z3246,(R (R Z7650 u34 34) u98 98),Z3246,Z3246⟩⟩,⟨⟨Z929,Z4332,Z929,Z929⟩,⟨(R u35 (R Z1786 u33 33) 35),(R (R Z4884 u8 8) u72 72),(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u52 Z2670 52),(R (R Z6933 u21 21) u85 85),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z4348,Z934,Z934⟩,⟨(R u52 (R u35 Z1824 35) 52),(R (R Z4889 u8 8) u72 72),(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,⟨(R u101 Z2729 101),(R (R Z6949 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3661,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1158,Z4528,Z1158,Z1158⟩,⟨(R Z2059 u72 72),Z5371,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u52 Z2860 52),(R (R Z7225 u21 21) u85 85),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z592,Z3880,Z592,Z592⟩,⟨(R u27 Z1363 27),Z4672,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2316 101),Z5503,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u52 Z3070 52),(R (R Z7500 u21 21) u85 85),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z755,Z4104,Z755,Z755⟩,⟨Z1544,(R (R Z4800 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2470,Z5853,Z2470,Z2470⟩,⟨(R Z3259 u123 123),Z7680,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z999 52),Z4396,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1894 101),Z4937,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2778 u38 38),(R (R Z6995 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z347 u72 72),Z3716,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1201,Z4561,Z1201,Z1201⟩,⟨(R (R Z2141 u34 34) u44 44),Z5402,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨(R u52 Z2878 52),(R (R Z7310 u34 34) u98 98),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z612,(R (R Z3994 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1399 27),Z4704,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u78 Z2371 78),Z5601,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u121 Z3143 121),Z7555,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z776,Z4218,Z776,Z776⟩,⟨(R u91 Z1584 91),(R (R Z4821 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),(R (R Z6735 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3276,(R (R Z7761 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u116 116),Z4446,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1957 u98 98),Z5043,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2803,(R (R Z7085 u34 34) u98 98),Z2803,Z2803⟩⟩,⟨⟨Z483,Z3760,Z483,Z483⟩,⟨Z1232,Z4594,Z1232,Z1232⟩,⟨(R u108 Z2254 108),Z5419,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2915 57),(R (R Z7360 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4026 u8 8) u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4736 u8 8) u72 72),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2418,Z5736,Z2418,Z2418⟩,⟨Z3192,(R (R Z7587 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u78 Z815 78),Z4264,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1626,(R (R Z4843 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6800,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3296⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3579,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1133,Z4486,Z1133,Z1133⟩,⟨(R u101 Z1999 101),Z5316,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2836,(R (R Z7178 u34 34) u98 98),Z2836,Z2836⟩⟩,⟨⟨(R u91 Z546 91),Z3824,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1324,Z4636,Z1324,Z1324⟩,⟨(R u108 Z2271 108),Z5461,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2952 57),(R (R Z7434 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z719 78),Z4068,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1513,(R (R Z4783 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2449,Z5779,Z2449,Z2449⟩,⟨Z3209,(R (R Z7625 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨Z910,Z4300,Z910,Z910⟩,⟨Z1651,(R (R Z4862 u8 8) u72 72),Z1651,Z1651⟩,⟨(R u52 Z2657 52),(R (R Z6847 u34 34) u98 98),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z4356,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1862 108),(R (R Z4893 u8 8) u72 72),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u101 Z2740 101),(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3668,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1181,Z4536,Z1181,Z1181⟩,⟨(R Z2063 u72 72),Z5376,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u52 Z2864 52),(R (R Z7249 u34 34) u98 98),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u108 Z598 108),Z3885,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1379 91),Z4680,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,Z5508,Z2325,Z2325⟩,⟨(R u108 Z3097 108),Z7509,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z760,Z4112,Z760,Z760⟩,⟨Z1553,(R (R Z4804 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u108 Z2474 108),Z5861,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3264,(R (R Z7696 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z1004 52),Z4412,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1898 101),Z4951,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2783,(R (R Z7000 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨Z352,Z3724,Z352,Z352⟩,⟨Z1208,Z4568,Z1208,Z1208⟩,⟨(R u108 Z2156 108),Z5406,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2893,(R (R Z7324 u21 21) u85 85),Z2893,Z2893⟩⟩,⟨⟨(R Z643 u14 14),(R (R Z4002 u8 8) u72 72),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u27 Z1404 27),Z4712,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2383,Z5634,Z2383,Z2383⟩,⟨Z3155,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z787,Z4228,Z787,Z787⟩,⟨(R u91 Z1591 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2554 52),Z6750,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3280,(R (R Z7768 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3545,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1095,Z4456,Z1095,Z1095⟩,⟨(R u37 Z1961 37),Z5198,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2808,(R (R Z7108 u34 34) u98 98),Z2808,Z2808⟩⟩,⟨⟨(R u78 Z496 78),Z3783,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1240,Z4606,Z1240,Z1240⟩,⟨(R u108 Z2258 108),Z5428,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2932 121),(R (R Z7398 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z707 78),(R (R Z4034 u8 8) u72 72),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4747 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2430,Z5747,Z2430,Z2430⟩,⟨Z3196,(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z859 65),Z4274,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1631,(R (R Z4847 u8 8) u72 72),Z1631,Z1631⟩,⟨(R (R (R Z2644 u99 99) u116 116) u123 123),(R (R Z6815 u21 21) u85 85),(R (R (R Z2644 u99 99) u116 116) u123 123),(R (R (R Z2644 u99 99) u116 116) u123 123)⟩,Z3300⟩⟩,⟨⟨⟨Z187,Z3604,Z187,Z187⟩,⟨Z1137,Z4502,Z1137,Z1137⟩,⟨(R (R Z2033 u8 8) u38 38),Z5323,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2841,(R (R Z7189 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z555 91),Z3858,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1331 u25 25),Z4648,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2275 108),Z5469,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2973 121),(R (R Z7450 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z723 78),Z4078,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u78 Z1529 78),(R (R Z4787 u8 8) u72 72),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2456 u44 44),Z5785,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R Z3232 u59 59),(R (R Z7632 u21 21) u85 85),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z920,Z4310,Z920,Z920⟩,⟨Z1655,(R (R Z4866 u8 8) u72 72),Z1655,Z1655⟩,⟨(R u52 Z2661 52),(R (R Z6891 u34 34) u98 98),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z4366,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1881 37),(R (R Z4897 u8 8) u72 72),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2762,(R (R Z6968 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨(R Z296 u72 72),Z3691,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1193,Z4544,Z1193,Z1193⟩,⟨(R u121 Z2096 121),Z5381,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2869,(R (R Z7255 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z3974 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1388 91),Z4688,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2353 u14 14) u38 38),Z5567,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u57 Z3112 57),Z7519,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z765,Z4190,Z765,Z765⟩,⟨(R u27 Z1560 27),(R (R Z4808 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2479 108),Z5869,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3268,(R (R Z7745 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3446,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,Z4426,Z1016,Z1016⟩,⟨(R u101 Z1903 101),Z4962,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2790,Z7029,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z437 65),Z3747,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1219,Z4576,Z1219,Z1219⟩,⟨(R (R Z2193 u44 44) u59 59),Z5411,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2900,(R (R Z7330 u21 21) u85 85),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z650 78),(R (R Z4010 u8 8) u72 72),(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u91 Z1424 91),Z4720,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z5656,Z2401,Z2401⟩,⟨Z3173,(R (R Z7576 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4244,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1598 91),(R (R Z4832 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6759,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3284,Z7842,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,Z4464,Z1109,Z1109⟩,⟨(R u37 (R u35 Z1971 35) 37),Z5228,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨Z2821,(R (R Z7131 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z501,Z3810,Z501,Z501⟩,⟨Z1249,Z4618,Z1249,Z1249⟩,⟨(R u108 Z2263 108),Z5436,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2942 121),(R (R Z7415 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z711 78),(R (R Z4042 u8 8) u72 72),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1500,(R (R Z4768 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2434,Z5751,Z2434,Z2434⟩,⟨Z3201,(R (R Z7607 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z894,Z4284,Z894,Z894⟩,⟨Z1642,(R (R Z4852 u8 8) u72 72),Z1642,Z1642⟩,⟨(R u52 Z2649 52),Z6823,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3304⟩⟩,⟨⟨⟨Z191,Z3616,Z191,Z191⟩,⟨Z1141,Z4512,Z1141,Z1141⟩,⟨Z2042,Z5347,Z2042,Z2042⟩,⟨Z2852,(R (R Z7205 u34 34) u98 98),Z2852,Z2852⟩⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,⟨Z1350,Z4656,Z1350,Z1350⟩,⟨(R u37 Z2285 37),Z5489,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),Z7477,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z729,Z4086,Z729,Z729⟩,⟨(R u78 Z1536 78),(R (R Z4792 u8 8) u72 72),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u108 Z2462 108),Z5840,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3237 u59 59),(R (R Z7646 u34 34) u98 98),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z925,Z4324,Z925,Z925⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4875 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2665 52),Z6927,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z4382,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1890 101),(R (R Z4901 u8 8) u72 72),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2771,Z6979,Z2771,Z2771⟩⟩,⟨⟨(R Z323 u8 8),Z3707,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1197 u85 85),Z4552,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2112,Z5398,Z2112,Z2112⟩,⟨Z2874,Z7286,Z2874,Z2874⟩⟩,⟨⟨Z608,(R (R Z3986 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1395 27),Z4696,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u78 Z2365 78),Z5581,(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u121 Z3136 121),(R (R Z7528 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z772,Z4208,Z772,Z772⟩,⟨(R u27 Z1570 27),(R (R Z4812 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),(R (R Z6718 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3272,(R (R Z7756 u34 34) u98 98),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3472,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z4438,Z1027,Z1027⟩,⟨(R u101 Z1935 101),Z4978,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2797,(R (R Z7055 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,⟨(R Z1227 u8 8),Z4584,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2250 108),Z5415,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z2907 u116 116),(R (R Z7343 u34 34) u98 98),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4018 u8 8) u72 72),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1428 91),Z4728,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2412,Z5714,Z2412,Z2412⟩,⟨Z3181,(R (R Z7582 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u78 Z806 78),Z4254,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1620,(R (R Z4836 u8 8) u72 72),Z1620,Z1620⟩,⟨(R Z2592 u98 98),(R (R Z6783 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3292⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3572,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1113,Z4474,Z1113,Z1113⟩,⟨(R u101 Z1986 101),Z5294,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2830,(R (R Z7136 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u27 Z522 27),Z3817,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1253 u72 72),Z4628,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2267 108),Z5450,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2948 57),(R (R Z7421 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z715 78),Z4056,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1505,(R (R Z4777 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2439,Z5770,Z2439,Z2439⟩,⟨Z3205,(R (R Z7620 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z904,Z4292,Z904,Z904⟩,⟨Z1647,(R (R Z4856 u8 8) u72 72),Z1647,Z1647⟩,⟨(R u52 Z2653 52),(R (R Z6842 u34 34) u98 98),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3308⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3644,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1145 u85 85),Z4520,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2049,Z5366,Z2049,Z2049⟩,⟨Z2856,(R (R Z7216 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R Z588 u44 44),Z3873,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1355 u89 89),Z4664,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2307 101),Z5495,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z749,Z4096,Z749,Z749⟩,⟨(R u78 Z1540 78),(R (R Z4796 u8 8) u72 72),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u108 Z2466 108),Z5849,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3247,(R (R Z7651 u34 34) u98 98),Z3247,Z3247⟩⟩,⟨⟨Z930,Z4340,Z930,Z930⟩,⟨(R u35 (R Z1787 u33 33) 35),(R (R Z4885 u8 8) u72 72),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u52 Z2672 52),(R (R Z6936 u34 34) u98 98),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z4350,Z935,Z935⟩,⟨(R u35 Z1825 35),(R (R Z4890 u8 8) u72 72),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u101 Z2732 101),Z6956,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z247,Z3663,Z247,Z247⟩,⟨(R Z1170 u21 21),Z4530,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2060 u72 72),Z5372,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2861,(R (R Z7226 u21 21) u85 85),Z2861,Z2861⟩⟩,⟨⟨Z593,Z3881,Z593,Z593⟩,⟨(R u27 Z1365 27),Z4674,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2317 101),Z5504,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7501,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z757,Z4106,Z757,Z757⟩,⟨(R u78 Z1545 78),(R (R Z4801 u8 8) u72 72),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2471,Z5854,Z2471,Z2471⟩,⟨(R Z3260 u123 123),(R (R Z7691 u34 34) u98 98),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4402,Z1001,Z1001⟩,⟨(R u101 Z1895 101),Z4946,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2779 u38 38),(R (R Z6996 u34 34) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z348 u72 72),Z3718,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1202,Z4562,Z1202,Z1202⟩,⟨(R u108 Z2144 108),Z5403,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2887,(R (R Z7320 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨Z618,(R (R Z3996 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1400 27),Z4706,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u78 Z2374 78),Z5602,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 Z3144 121),Z7556,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,Z4222,Z777,Z777⟩,⟨(R u91 Z1585 91),(R (R Z4822 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R (R Z6738 u34 34) u98 98),Z2537,Z2537⟩,⟨Z3277,(R (R Z7762 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3514,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u116 116),Z4448,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1958,Z5047,Z1958,Z1958⟩,⟨Z2804,(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u78 Z486 78),Z3762,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1234,Z4598,Z1234,Z1234⟩,⟨(R u108 Z2255 108),Z5420,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2924 57),(R (R Z7361 u34 34) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4028 u8 8) u72 72),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1470 u25 25),(R (R Z4738 u8 8) u72 72),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2424,Z5737,Z2424,Z2424⟩,⟨Z3193,(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R u78 Z816 78),Z4266,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1627,(R (R Z4844 u8 8) u72 72),Z1627,Z1627⟩,⟨(R u52 (R u35 Z2604 35) 52),(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3297⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3589,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1134,Z4488,Z1134,Z1134⟩,⟨(R u101 Z2000 101),Z5320,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2837,Z7185,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z548 91),Z3825,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1328 u25 25),Z4640,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u108 Z2272 108),Z5462,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2953 57),(R (R Z7445 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z720 78),Z4070,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1515,(R (R Z4784 u8 8) u72 72),Z1515,Z1515⟩,⟨Z2450,Z5780,Z2450,Z2450⟩,⟨Z3210,(R (R Z7626 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z911,Z4304,Z911,Z911⟩,⟨Z1652,(R (R Z4863 u8 8) u72 72),Z1652,Z1652⟩,⟨(R u52 Z2658 52),Z6872,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z4358,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R Z4894 u8 8) u72 72),(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,⟨(R Z2748 u85 85),(R (R Z6963 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3670,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1182,Z4538,Z1182,Z1182⟩,⟨(R u57 Z2067 57),Z5377,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u52 Z2865 52),(R (R Z7251 u34 34) u98 98),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u108 Z600 108),Z3888,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1380 91),Z4682,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,Z5514,Z2329,Z2329⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7512 u34 34) u98 98),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z761,Z4114,Z761,Z761⟩,⟨(R u27 Z1554 27),(R (R Z4805 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2475,Z5862,Z2475,Z2475⟩,⟨Z3265,Z7721,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨(R u52 Z1005 52),Z4414,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1899 101),Z4952,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2784,Z7022,Z2784,Z2784⟩⟩,⟨⟨Z406,Z3742,Z406,Z406⟩,⟨Z1210,Z4570,Z1210,Z1210⟩,⟨(R u108 Z2159 108),Z5407,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2894,(R (R Z7326 u21 21) u85 85),Z2894,Z2894⟩⟩,⟨⟨(R u78 Z645 78),(R (R Z4004 u8 8) u72 72),(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u91 Z1421 91),Z4714,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z5636,Z2388,Z2388⟩,⟨Z3158,(R (R Z7572 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z796,Z4234,Z796,Z796⟩,⟨(R u91 Z1592 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2566 u34 34),(R (R Z6751 u21 21) u85 85),(R Z2566 u34 34),(R Z2566 u34 34)⟩,⟨Z3281,Z7806,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1106,Z4458,Z1106,Z1106⟩,⟨(R u37 Z1962 37),Z5204,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2811,Z7113,Z2811,Z2811⟩⟩,⟨⟨(R u78 Z497 78),Z3799,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1242,Z4608,Z1242,Z1242⟩,⟨(R u108 Z2259 108),Z5431,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2933 121),(R (R Z7401 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4036 u8 8) u72 72),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1496 u89 89),(R (R Z4748 u8 8) u72 72),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2431,Z5748,Z2431,Z2431⟩,⟨Z3197,(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z866 65),Z4276,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1634,(R (R Z4849 u8 8) u72 72),Z1634,Z1634⟩,⟨(R (R (R Z2645 u99 99) u116 116) u123 123),(R (R Z6816 u21 21) u85 85),(R (R (R Z2645 u99 99) u116 116) u123 123),(R (R (R Z2645 u99 99) u116 116) u123 123)⟩,Z3301⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3613,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1138,Z4504,Z1138,Z1138⟩,⟨(R (R Z2034 u8 8) u38 38),Z5333,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2847,(R (R Z7192 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z557 91),Z3859,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1332 u25 25),Z4650,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2276,Z5474,Z2276,Z2276⟩,⟨(R u121 Z2974 121),(R (R Z7451 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z724,Z4080,Z724,Z724⟩,⟨Z1530,(R (R Z4788 u8 8) u72 72),Z1530,Z1530⟩,⟨(R Z2458 u44 44),Z5786,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3233 u59 59),(R (R Z7633 u34 34) u98 98),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z922,Z4312,Z922,Z922⟩,⟨Z1656,(R (R Z4867 u8 8) u72 72),Z1656,Z1656⟩,⟨(R u52 Z2662 52),(R (R Z6907 u34 34) u98 98),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z4368,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),(R (R Z4898 u8 8) u72 72),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2764,(R (R Z6969 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z300,Z3692,Z300,Z300⟩,⟨Z1194,Z4546,Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z5392,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u52 Z2870 52),(R (R Z7256 u34 34) u98 98),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z605,(R (R Z3976 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1390 91),Z4690,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2354 u14 14) u38 38),Z5568,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7523 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z768,Z4200,Z768,Z768⟩,⟨(R u27 Z1564 27),(R (R Z4809 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2480 108),Z5870,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3269,(R (R Z7746 u34 34) u98 98),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z4428,Z1018,Z1018⟩,⟨(R u101 Z1904 101),Z4966,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2792,Z7036,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z441 65),Z3749,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1223,Z4578,Z1223,Z1223⟩,⟨(R u108 Z2197 108),Z5412,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2901,(R (R Z7331 u21 21) u85 85),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z651 78),(R (R Z4012 u8 8) u72 72),(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u91 Z1425 91),Z4722,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,Z5661,Z2404,Z2404⟩,⟨Z3174,(R (R Z7577 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R Z802 u8 8),Z4246,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,(R (R Z4833 u8 8) u72 72),Z1606,Z1606⟩,⟨(R Z2589 u116 116),Z6767,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3285⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,Z4466,Z1110,Z1110⟩,⟨(R u37 Z1972 37),Z5231,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R (R Z7132 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u78 Z504 78),Z3811,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R Z1250 u72 72),Z4622,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2264 108),Z5439,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7417 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4044 u8 8) u72 72),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1501,(R (R Z4770 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2435,Z5752,Z2435,Z2435⟩,⟨Z3202,(R (R Z7609 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z896,Z4286,Z896,Z896⟩,⟨Z1643,(R (R Z4853 u8 8) u72 72),Z1643,Z1643⟩,⟨(R u52 Z2650 52),(R (R Z6829 u34 34) u98 98),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3305⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3619,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1142 u85 85),Z4514,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2043,Z5348,Z2043,Z2043⟩,⟨Z2853,Z7209,Z2853,Z2853⟩⟩,⟨⟨Z576,Z3864,Z576,Z576⟩,⟨Z1351,Z4658,Z1351,Z1351⟩,⟨(R u37 Z2291 37),Z5490,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2978 121),Z7481,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z732,Z4090,Z732,Z732⟩,⟨Z1537,(R (R Z4793 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2463,Z5843,Z2463,Z2463⟩,⟨Z3240,(R (R Z7647 u34 34) u98 98),Z3240,Z3240⟩⟩,⟨⟨Z926,Z4326,Z926,Z926⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4876 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2666 52),Z6930,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),Z4386,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1891 101),(R (R Z4902 u8 8) u72 72),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2774 u38 38),(R (R Z6982 u34 34) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3708,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1198 u85 85),Z4554,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2117,Z5399,Z2117,Z2117⟩,⟨Z2875,(R (R Z7294 u21 21) u85 85),Z2875,Z2875⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z3988 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1396 27),Z4698,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,Z5587,Z2367,Z2367⟩,⟨(R u121 Z3137 121),(R (R Z7529 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z773,Z4210,Z773,Z773⟩,⟨(R u27 Z1571 27),(R (R Z4815 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),(R (R Z6721 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3273,(R (R Z7757 u34 34) u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3475,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,Z4440,Z1029,Z1029⟩,⟨(R u101 Z1939 101),Z4984,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2800,Z7056,Z2800,Z2800⟩⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,⟨Z1228,Z4586,Z1228,Z1228⟩,⟨(R u108 Z2251 108),Z5416,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z2908 u116 116),(R (R Z7356 u34 34) u98 98),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4020 u8 8) u72 72),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1429 91),Z4730,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,Z5715,Z2414,Z2414⟩,⟨Z3186,(R (R Z7583 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R u78 Z807 78),Z4256,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1621,(R (R Z4837 u8 8) u72 72),Z1621,Z1621⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6793 u21 21) u85 85),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3293⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨Z1114,Z4478,Z1114,Z1114⟩,⟨(R u101 Z1987 101),Z5313,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2831,Z7165,Z2831,Z2831⟩⟩,⟨⟨(R u27 Z531 27),Z3818,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z4630,Z1307,Z1307⟩,⟨(R u108 Z2268 108),Z5452,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2949 57),(R (R Z7422 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z716 78),Z4058,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1507,(R (R Z4778 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2443,Z5774,Z2443,Z2443⟩,⟨Z3206,(R (R Z7621 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z905,Z4294,Z905,Z905⟩,⟨Z1648,(R (R Z4857 u8 8) u72 72),Z1648,Z1648⟩,⟨(R u52 Z2654 52),(R (R Z6843 u34 34) u98 98),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3309⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1146 u85 85),Z4522,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2051,Z5368,Z2051,Z2051⟩,⟨Z2857,(R (R (R (R Z7217 u21 21) u34 34) u85 85) u98 98),Z2857,Z2857⟩⟩,⟨⟨(R Z589 u44 44),Z3874,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1356 u89 89),Z4666,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2310 101),Z5497,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z752,Z4098,Z752,Z752⟩,⟨Z1541,(R (R Z4797 u8 8) u72 72),Z1541,Z1541⟩,⟨(R u108 Z2467 108),Z5850,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3251,Z7665,Z3251,Z3251⟩⟩,⟨⟨Z931,Z4342,Z931,Z931⟩,⟨(R u35 (R Z1788 u33 33) 35),(R (R Z4886 u8 8) u72 72),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨Z2700,Z6944,Z2700,Z2700⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33511 ok33511)
