import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864793389479493690) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 8707655913298387664908) (lf 128104447402149) (lf 128104447402149)) (node (lf 12691900407449987481624) (lf 8560262124484747264048) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3326235)) (node (node (lf 1171593) (lf 12013830180) (lf 1171593) (lf 1171593)) (node (lf 8781442908838841073806) (lf 9445804900524521013262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66527500755045) (lf 8781713156148537688168) (lf 66527500755045) (lf 66527500755045)) (lf 6862891440528599253016)) (node (node (lf 7969714099905612644488) (lf 8117261021547782684680) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416622761) (lf 8781442897289941483546) (lf 12416622761) (lf 12416622761)) (lf 2056371) (lf 1143997876692451352)) (node (node (lf 8191075032088930599054) (lf 5460875833932270125068) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 179227241136199) (lf 7969786163542802956324) (lf 179227241136199) (lf 179227241136199)) (lf 115457138711704186634616894) (lf 8412490009113151242280))) (node (node (node (lf 2483101701) (lf 9372062987713613070400) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 8191246158425383026700) (lf 11745468587) (lf 11745468587)) (node (lf 138553297895580) (lf 17180917820) (lf 138553297895580) (lf 138553297895580)) (lf 3473717)) (node (node (lf 10134659219) (lf 14496489560) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126824) (lf 6493992585651732906004) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1117020816129425576) (lf 756688307798474776)) (node (node (lf 1286173) (lf 7305649318299359805448) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078634) (lf 8117540254620284813338) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16443547829) (lf 6862963500321660567580)) (node (node (lf 10625756950164884652056) (lf 8117234002149041668108) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 127557845958792) (lf 8117540260117842952228) (lf 127557845958792) (lf 127557845958792)) (lf 70927023808577) (lf 7084333445201925619756))) (node (node (node (lf 13355901063) (lf 1117018059967430756) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 9445399576558056931342) (lf 59927477723179) (lf 59927477723179)) (node (lf 53332690051105) (lf 130856380121176) (lf 53332690051105) (lf 53332690051105)) (lf 3490133)) (node (node (lf 117108525670547) (lf 5239505895649074839560) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532083) (lf 108861583835156) (lf 1532083) (lf 1532083)) (lf 15906676909) (lf 783709905562746904)) (node (node (lf 51131384602653) (lf 7969786148149640167432) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311925) (lf 8560054950105794822176) (lf 68723839311925) (lf 68723839311925)) (lf 141303956185305) (lf 9150422815860589019164)) (node (node (lf 8338730055520019054755) (lf 6272613637970259607564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 134705007239381) (lf 127554758180906) (lf 134705007239381) (lf 134705007239381)) (lf 141304358969537) (lf 9150449846254446313516))) (node (node (node (lf 10537246853) (lf 12013633548) (lf 10537246853) (lf 10537246853)) (node (lf 130303739076749) (lf 8781442890692871716878) (lf 130303739076749) (lf 130303739076749)) (node (lf 130307766132901) (lf 140753461313646) (lf 130307766132901) (lf 130307766132901)) (lf 3482023)) (node (node (lf 10268893319) (lf 5903624711100845686792) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 9445804903823055896596) (lf 1515671) (lf 1515671)) (lf 62129856913457) (lf 954846690329395224)) (node (node (lf 1302559) (lf 130851011411976) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 140748226822176) (lf 17114325179) (lf 17114325179)) (lf 70926889492573) (lf 6420241643651337650206)) (node (node (lf 3154452519) (lf 8191093036038052151308) (lf 3154452519) (lf 3154452519)) (node (lf 122609976631447) (lf 8781713122063677227050) (lf 122609976631447) (lf 122609976631447)) (lf 3293453) (lf 1026916379263762478)))) (node (node (node (node (lf 286727) (lf 1135009369001164858) (lf 286727) (lf 286727)) (node (lf 128104447385737) (lf 990868890009960460) (lf 128104447385737) (lf 128104447385737)) (node (lf 16711885015) (lf 8781641067768174051376) (lf 16711885015) (lf 16711885015)) (lf 3326241)) (node (node (lf 1155209) (lf 12013879338) (lf 1155209) (lf 1155209)) (node (lf 1450033) (lf 8191048004439824875540) (lf 1450033) (lf 1450033)) (lf 66527500754985) (lf 702645111196188696)) (node (node (lf 32437673631771) (lf 6051252706886319079432) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 1044919782925107226) (lf 12953526425) (lf 12953526425)) (lf 2007157) (lf 6420178592157042720796)) (node (node (lf 1318945) (lf 7305550241306580729868) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 11006345252) (lf 15503909063) (lf 15503909063)) (lf 140203773386943) (lf 7822284270745919422504))) (node (node (node (lf 11074084997) (lf 1117009263874277460) (lf 11074084997) (lf 11074084997)) (node (lf 11745452195) (lf 8707836057283482812428) (lf 11745452195) (lf 11745452195)) (node (lf 69825498701855) (lf 1071975465952673852) (lf 69825498701855) (lf 69825498701855)) (lf 3359035)) (node (node (lf 14161207443) (lf 16577708126) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 8781388850795878055956) (lf 11879702701) (lf 11879702701)) (lf 1941675) (lf 6862963498122637312024)) (node (node (lf 51129505521691) (lf 9445471630853560107016) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026805) (lf 8707854079378573721626) (lf 35738222026805) (lf 35738222026805)) (lf 974951) (lf 774704905331245084)) (node (node (lf 10805829789) (lf 8781316788803793485836) (lf 10805829789) (lf 10805829789)) (node (lf 14430150867) (lf 96768432144426) (lf 14430150867) (lf 14430150867)) (lf 70926889590897) (lf 810742497369554988))) (node (node (node (lf 9740061028098481635332) (lf 1144052852273938544) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416805) (lf 9445426598155821203470) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332555800609) (lf 129757136912476) (lf 53332555800609) (lf 53332555800609)) (lf 3211615)) (node (node (lf 117108257235077) (lf 6272523563778688778248) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661720085) (lf 127553281785876) (lf 33538661720085) (lf 33538661720085)) (lf 69826572574823) (lf 7822257240352062128152)) (node (node (lf 88521223397525) (lf 8781442887394336833544) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570810925) (lf 8191147090228696973344) (lf 68723570810925) (lf 68723570810925)) (lf 9445854497302812229816) (lf 7896071240443822080028)) (node (node (lf 55528894341157) (lf 7305631306099873546252) (lf 55528894341157) (lf 55528894341157)) (node (lf 990910679573217428) (lf 7969885246033140170794) (lf 990910679573217428) (lf 990910679573217428)) (lf 141304291852480) (lf 9150539918246993887276))) (node (node (node (lf 1215997190170861574) (lf 1062947927746248716) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1433647) (lf 108861181181966) (lf 1433647) (lf 1433647)) (node (lf 1062977070778040484) (lf 8707854103567829532742) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3473785)) (node (node (lf 10671546503) (lf 666607515668217864) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 8117288053041151606810) (lf 1466519) (lf 1466519)) (lf 70926084186161) (lf 9150548914451132366872)) (node (node (lf 52228882915343) (lf 8781541966586139164680) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581121) (lf 8560262115688654241824) (lf 1581121) (lf 1581121)) (lf 114852675792889672658419772) (lf 774706004842872862)) (node (node (lf 15503515811) (lf 7305676342096147333132) (lf 15503515811) (lf 15503515811)) (node (lf 9076798002144061472918) (lf 118759067680816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260687) (lf 1116988373153480750)))) (node (node (node (node (lf 1335429) (lf 105560633245760) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123400) (lf 118756651761676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1117012018962530456) (lf 8781695110963702595632) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3162411)) (node (node (lf 1319049) (lf 16577331248) (lf 1319049) (lf 1319049)) (node (lf 35737416622121) (lf 720657308266528788) (lf 35737416622121) (lf 35737416622121)) (lf 66528037642281) (lf 7084261376612771282968)) (node (node (lf 1270046982634954770) (lf 7969714090555602108424) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 16711622809) (lf 122056126218266) (lf 16711622809) (lf 16711622809)) (lf 16980582645) (lf 711654509474201628)) (node (node (lf 35736342749209) (lf 5682263784414951669772) (lf 35736342749209) (lf 35736342749209)) (node (lf 1908935) (lf 108862657576996) (lf 1908935) (lf 1908935)) (lf 9445881518900173848766) (lf 92366493712424))) (node (node (node (lf 1105927) (lf 136347495825504) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8707863078881247084556) (lf 1417261) (lf 1417261)) (node (lf 140202699579551) (lf 127556637229126) (lf 140202699579551) (lf 140202699579551)) (lf 3547567)) (node (node (lf 46732801155093) (lf 16577790056) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686313) (lf 8707628896098669903892) (lf 11879686313) (lf 11879686313)) (lf 1859755) (lf 8412490000317058220056)) (node (node (lf 33537051025421) (lf 7969759126551875895304) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 8781650062872800903194) (lf 33539064504365) (lf 33539064504365)) (lf 2023655) (lf 783712104586002460)) (node (node (lf 12953329821) (lf 693631312455745548) (lf 12953329821) (lf 12953329821)) (node (lf 1744981) (lf 11408998442) (lf 1744981) (lf 1744981)) (lf 70926889525313) (lf 837764095133827116))) (node (node (node (lf 1188972293469052932) (lf 16577003528) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 33538124849165) (lf 8707583856803861233678) (lf 33538124849165) (lf 33538124849165)) (node (lf 1876195) (lf 129757271130206) (lf 1876195) (lf 1876195)) (lf 3342687)) (node (node (lf 7822122132367603810436) (lf 7305541231908302716936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 8707754996888236507156) (lf 101716973625493) (lf 101716973625493)) (lf 1648386740367253550) (lf 9150422813661565763608)) (node (node (lf 121506572230797) (lf 1044909887320457224) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 1044923081459990560) (lf 8523341883) (lf 8523341883)) (lf 8523833403) (lf 9298023790048298139676)) (node (node (lf 95119098552453) (lf 8707583855704349605900) (lf 95119098552453) (lf 95119098552453)) (node (lf 52232775721031) (lf 8781623050071129653290) (lf 52232775721031) (lf 52232775721031)) (lf 3211529) (lf 7084387489496965791790))) (node (node (node (lf 1215997190170861574) (lf 1112485874916261908) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61026049810447) (lf 127552879132686) (lf 61026049810447) (lf 61026049810447)) (node (lf 61029808136231) (lf 8781641089758406606936) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 18143619751945) (lf 8707529810309797806088) (lf 18143619751945) (lf 18143619751945)) (node (lf 1368215) (lf 7969732114849716273178) (lf 1368215) (lf 1368215)) (lf 2023669) (lf 1134990677303361560)) (node (node (lf 122606352326807) (lf 8781623031379431981064) (lf 122606352326807) (lf 122606352326807)) (node (lf 70922862469153) (lf 8707854082677108604960) (lf 70922862469153) (lf 70922862469153)) (lf 141304224653533) (lf 783713204097630238)) (node (node (lf 1384489) (lf 8707628891700623392780) (lf 1384489) (lf 1384489)) (node (lf 48934106603545) (lf 129754184122416) (lf 48934106603545) (lf 48934106603545)) (lf 3195157) (lf 9297996781644673400884)))) (node (node (node (node (lf 89070240841860) (lf 1116998268758130752) (lf 89070240841860) (lf 89070240841860)) (node (lf 1342097980676988962) (lf 129751768203276) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 16913244372) (lf 14898937916) (lf 16913244372) (lf 16913244372)) (lf 3211569)) (node (node (lf 1204243) (lf 13289021510) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 8560009907512451268628) (lf 62125695672361) (lf 62125695672361)) (lf 15638257833) (lf 7084306412609045069848)) (node (node (lf 86871888846994) (lf 6272631650169745866760) (lf 86871888846994) (lf 86871888846994)) (node (lf 34638576050203) (lf 140747824168986) (lf 34638576050203) (lf 34638576050203)) (lf 16980549861) (lf 7084306414808068325404)) (node (node (lf 53328528777241) (lf 666609714691473420) (lf 53328528777241) (lf 53328528777241)) (node (lf 1908953) (lf 127554355527716) (lf 1908953) (lf 1908953)) (lf 70927023841377) (lf 1035920280788975656))) (node (node (node (lf 9597689991) (lf 1144050653250650208) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 6272559595874242691086) (lf 59926672416811) (lf 59926672416811)) (node (lf 139652943757470) (lf 120960775323736) (lf 139652943757470) (lf 139652943757470)) (lf 3293511)) (node (node (lf 83418980840616371656237060) (lf 16577839214) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 434227) (lf 8560081965106489327636) (lf 434227) (lf 434227)) (lf 68727060930661) (lf 7084333434206809341976)) (node (node (lf 33537319477269) (lf 8781415865796572561416) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 90170691190816) (lf 68723570860077) (lf 68723570860077)) (lf 113643749955258445950943288) (lf 810733702350274588)) (node (node (lf 11208532131) (lf 8559982881516640485388) (lf 11208532131) (lf 11208532131)) (node (lf 12544308438262711230484) (lf 108863060230186) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 70926620958785) (lf 7822284272944942678060))) (node (node (node (lf 1384585) (lf 806232303625043980) (lf 1384585) (lf 1384585)) (node (lf 97318390292645) (lf 7969759129850410778638) (lf 97318390292645) (lf 97318390292645)) (node (lf 1876069) (lf 130857453863016) (lf 1876069) (lf 1876069)) (lf 3178861)) (node (node (lf 7822230220957885309060) (lf 5460875831733246869512) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123072213014) (lf 8781641052375011262484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 139654017630382) (lf 9150449835259330035736)) (node (node (lf 720662262378037388) (lf 120955406614536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575583) (lf 122056528871456) (lf 12953575583) (lf 12953575583)) (lf 2089211) (lf 6420223629252828135454)) (node (node (lf 8412490009117514285188) (lf 738667308729532428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119311441748119) (lf 8707863095373921501226) (lf 119311441748119) (lf 119311441748119)) (lf 3178765) (lf 8412580084404233699374))) (node (node (node (lf 95668115988614) (lf 16577151002) (lf 95668115988614) (lf 95668115988614)) (node (lf 96218744414351) (lf 8707754993589701623822) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076870068535266164902) (lf 8707908158857985982556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 6198808653873847435288)) (node (node (lf 48930482233353) (lf 6493947543058389352456) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120639541) (lf 8781415875692177211418) (lf 8120639541) (lf 8120639541)) (lf 2007219) (lf 9150611964845915668504)) (node (node (lf 122608365592731) (lf 8781650052977196253192) (lf 122608365592731) (lf 122608365592731)) (node (lf 1153027620231053472) (lf 93469494558756) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1139548161054703836) (lf 6641602578033813061672)) (node (node (lf 57727649128457) (lf 7305703363693911605260) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526963769429) (lf 8117459201921619902512) (lf 66526963769429) (lf 66526963769429)) (lf 3195163) (lf 954862083492184116))))) (node (node (node (node (node (lf 155653) (lf 864793390553235514) (lf 155653) (lf 155653)) (node (lf 101716705222821) (lf 9395732492) (lf 101716705222821) (lf 101716705222821)) (node (lf 14564384981) (lf 8707836077074692112432) (lf 14564384981) (lf 14564384981)) (lf 3178785)) (node (node (lf 1319055) (lf 11006828580) (lf 1319055) (lf 1319055)) (node (lf 8781505959783715651726) (lf 5903651739295679725588) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 57731273498665) (lf 7084252369413516525592)) (node (node (lf 7969822190145161576584) (lf 8707556831907562078216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 10335256602) (lf 12416622745) (lf 12416622745)) (lf 1859795) (lf 9372080980121890029592)) (node (node (lf 8191210140627843104918) (lf 5682236762817187397644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 179226167271430) (lf 8191147092427720228900) (lf 179226167271430) (lf 179226167271430)) (lf 141304358887647) (lf 774711502401011752))) (node (node (node (lf 1409392645) (lf 963886874932985940) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 8707754992490189996044) (lf 102815948431523) (lf 102815948431523)) (node (lf 1826911) (lf 972886377069330492) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 10403094675) (lf 16577658968) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 90169885884436) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1958125) (lf 9150341748868272947224)) (node (node (lf 18143888236565) (lf 7969732104954111623176) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078618) (lf 8191327230915257237530) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16443416757) (lf 7084324429206577840156)) (node (node (lf 10625756967207516225564) (lf 8191020978444014092300) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 893021) (lf 8707836070477622345764) (lf 893021) (lf 893021)) (lf 70927023743073) (lf 783720899605282860))) (node (node (node (lf 13356032135) (lf 1117019159479058534) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 84671925010446) (lf 59926403964941) (lf 59926403964941)) (node (lf 70925010329689) (lf 140751984918616) (lf 70925010329689) (lf 70925010329689)) (lf 3539287)) (node (node (lf 86321931657349) (lf 5460866824533992112136) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466531) (lf 118757188632596) (lf 1466531) (lf 1466531)) (lf 16980484269) (lf 810731502253277208)) (node (node (lf 33537050976269) (lf 8191147077034557440008) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 96767761055776) (lf 35738221912093) (lf 35738221912093)) (lf 141303956185273) (lf 9297996768450533867548)) (node (node (lf 1351717) (lf 6493974566855176880140) (lf 1351717) (lf 1351717)) (node (lf 121510599237781) (lf 129753781469226) (lf 121510599237781) (lf 121510599237781)) (lf 141304224751809) (lf 9298023798844391161900))) (node (node (node (lf 11611119757) (lf 16577036300) (lf 11611119757) (lf 11611119757)) (node (lf 792728653582860428) (lf 9529950222) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 134705812644005) (lf 8117540278809540624454) (lf 134705812644005) (lf 134705812644005)) (lf 3252619)) (node (node (lf 14429659287) (lf 6051198663690790535176) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 720660606801412122) (lf 2023609) (lf 2023609)) (lf 70926084202545) (lf 954846691403137048)) (node (node (lf 18144022454287) (lf 140746616209416) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819226783) (lf 8707755003485306273824) (lf 12819226783) (lf 12819226783)) (lf 70926889492541) (lf 7084324430306089467934)) (node (node (lf 11745435815) (lf 8707601870102859120652) (lf 11745435815) (lf 11745435815)) (node (lf 122609976533143) (lf 11811651632) (lf 122609976533143) (lf 122609976533143)) (lf 3162383) (lf 1035923578652721198)))) (node (node (node (node (lf 286739) (lf 954868680561950784) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 1044912086343712780) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14564384921) (lf 8560289146082511536176) (lf 14564384921) (lf 14564384921)) (lf 3195173)) (node (node (lf 11879587981) (lf 972875937211940906) (lf 11879587981) (lf 11879587981)) (node (lf 26941189365801) (lf 8707556838504631844884) (lf 26941189365801) (lf 26941189365801)) (lf 66528037642341) (lf 702645112269930520)) (node (node (lf 10404224882845128286226) (lf 6493974564656153624584) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711688377) (lf 1071941381091983386) (lf 16711688377) (lf 16711688377)) (lf 8121131093) (lf 6641539521041959993372)) (node (node (lf 18144022470681) (lf 7969633027961332547596) (lf 18144022470681) (lf 18144022470681)) (node (lf 14430036103) (lf 972867685371576356) (lf 14430036103) (lf 14430036103)) (lf 9445881521099734106334) (lf 864783493874843688))) (node (node (node (lf 10000375941) (lf 117655261151318) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 8781623033578455236620) (lf 12550791339) (lf 12550791339)) (node (lf 69825364418591) (lf 118760544075846) (lf 69825364418591) (lf 69825364418591)) (lf 3178813)) (node (node (lf 14161240211) (lf 15570108467) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 6494019607249497178132) (lf 106114751783081) (lf 106114751783081)) (lf 1958115) (lf 7084324427007554584600)) (node (node (lf 15944730714125) (lf 765686707470549000) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026797) (lf 8781641055673546145818) (lf 35738222026797) (lf 35738222026797)) (lf 974935) (lf 6641611578635998052380)) (node (node (lf 106113677910173) (lf 9445399575458545303564) (lf 106113677910173) (lf 106113677910173)) (node (lf 14295916691) (lf 7969786166841337839658) (lf 14295916691) (lf 14295916691)) (lf 70926889590881) (lf 9297969755648862617644))) (node (node (node (lf 1188963496369373188) (lf 806221308240166920) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538393350157) (lf 87970459942926) (lf 33538393350157) (lf 33538393350157)) (node (lf 70925010313249) (lf 130856648556636) (lf 70925010313249) (lf 70925010313249)) (lf 3244383)) (node (node (lf 117108525670533) (lf 6493884492663606050824) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593337380) (lf 129752305074196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 69826572574767) (lf 7896044216647034552344)) (node (node (lf 121506840682651) (lf 9127297032) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714830349899919622172) (lf 8560081971703559094304) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 9187586568371679461560) (lf 864776896805077020)) (node (node (lf 88255274378863047984037892) (lf 7969714092754625363980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1098997070630109332) (lf 8781541985277836836906) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 141304157634752) (lf 1026915279752134700))) (node (node (node (lf 148436083138566) (lf 1071955127001006092) (lf 148436083138566) (lf 148436083138566)) (node (lf 26941189349391) (lf 118756785979406) (lf 26941189349391) (lf 26941189349391)) (node (lf 1099008066820260004) (lf 8781713137456840015942) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3187075)) (node (node (lf 14429708439) (lf 81372987424776) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 8560009910810986151962) (lf 1564839) (lf 1564839)) (lf 70926084153393) (lf 1026904284635856920)) (node (node (lf 88521357615255) (lf 8117540244724680163336) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221944865) (lf 8707836068278599090208) (lf 35738221944865) (lf 35738221944865)) (lf 141304224768221) (lf 7084333437505344225310)) (node (node (lf 11745419399) (lf 7969759128750899150860) (lf 11745419399) (lf 11745419399)) (node (lf 1777753) (lf 120958090969136) (lf 1777753) (lf 1777753)) (lf 3293455) (lf 7084387492795500675124)))) (node (node (node (node (lf 1204359) (lf 1116998268757999680) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034107016) (lf 120955675049996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1810525) (lf 13288128572) (lf 1810525) (lf 1810525)) (lf 3195179)) (node (node (lf 1450121) (lf 1112511165563125808) (lf 1450121) (lf 1450121)) (node (lf 62125695688745) (lf 87970862596116) (lf 62125695688745) (lf 62125695688745)) (lf 13282160193960349040680) (lf 711652310450946072)) (node (node (lf 1270046982769172498) (lf 8117288043145546956808) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1531963) (lf 127553684439066) (lf 1531963) (lf 1531963)) (lf 16712114405) (lf 9297870667660967264284)) (node (node (lf 53328528793625) (lf 5903624713299868942348) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630345) (lf 118758262374436) (lf 1630345) (lf 1630345)) (lf 9408965512754617893054) (lf 8486529186987256873000))) (node (node (node (lf 1006706695) (lf 138546787516512) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 8781650055176219508748) (lf 26941055131685) (lf 26941055131685)) (node (lf 17047478486) (lf 129755660517446) (lf 17047478486) (lf 17047478486)) (lf 3162439)) (node (node (lf 83417800140907063963435012) (lf 15839158380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460909) (lf 9445498659048394145812) (lf 12953460909) (lf 12953460909)) (lf 2056363) (lf 774702706307989528)) (node (node (lf 51129237069837) (lf 8191120055436793167880) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 9445777885523826507802) (lf 33539064504349) (lf 33539064504349)) (lf 2023639) (lf 6862999529118679597084)) (node (node (lf 12953329817) (lf 84671790792716) (lf 12953329817) (lf 12953329817)) (node (lf 51133264076821) (lf 972870983906459690) (lf 51133264076821) (lf 51133264076821)) (lf 70926889394241) (lf 837764096207568940))) (node (node (node (lf 1122439) (lf 972875934930239496) (lf 1122439) (lf 1122439)) (node (lf 59927477723173) (lf 90169483231246) (lf 59927477723173) (lf 59927477723173)) (node (lf 1892579) (lf 130856782774366) (lf 1892579) (lf 1892579)) (lf 3514795)) (node (node (lf 7822230220957885309074) (lf 7969624018563054534664) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319140) (lf 8560262109091584475156) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 13503584177088541540398) (lf 7822284261949826400280)) (node (node (lf 121506840682645) (lf 1071931485487333384) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228243487) (lf 108862389141536) (lf 4228243487) (lf 4228243487)) (lf 17114833147) (lf 85769423945756)) (node (node (lf 99517413499013) (lf 8781370831999322030092) (lf 99517413499013) (lf 99517413499013)) (node (lf 103367511432038939215151126) (lf 9445705836725881471018) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913) (lf 837765195719196718))) (node (node (node (lf 10671480967) (lf 12013699092) (lf 10671480967) (lf 10671480967)) (node (lf 61026049777679) (lf 129751902421006) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076870068535266394310) (lf 8707908156658962727000) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359103)) (node (node (lf 48930482233365) (lf 8781316786604770230280) (lf 48930482233365) (lf 48930482233365)) (node (lf 2023575) (lf 8781388854094412939290) (lf 2023575) (lf 2023575)) (lf 2056437) (lf 1143997876692320280)) (node (node (lf 87421577519247) (lf 8707854069482969071624) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744817) (lf 8560289137286418513952) (lf 141300197744817) (lf 141300197744817)) (lf 139104664527069) (lf 864777996316704798)) (node (node (lf 26940786647049) (lf 9445498654650347634700) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526963769431) (lf 130853695766576) (lf 66526963769431) (lf 66526963769431)) (lf 3227925) (lf 864790090944610356)))) (node (node (node (node (lf 1089541) (lf 1135012667536048192) (lf 1089541) (lf 1089541)) (node (lf 1342104577880981547) (lf 130851279847436) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14832795804) (lf 15570108476) (lf 14832795804) (lf 14832795804)) (lf 3244337)) (node (node (lf 1812111379) (lf 16577511494) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 8707583860102396117012) (lf 62126769446957) (lf 62126769446957)) (lf 16712016101) (lf 7895963151853741735960)) (node (node (lf 102265185861787) (lf 6493992579054663139336) (lf 102265185861787) (lf 102265185861787)) (node (lf 94905178124558541550665754) (lf 7969885237237047148570) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980549845) (lf 756690506821730332)) (node (node (lf 53330676293661) (lf 81373255860236) (lf 53330676293661) (lf 53330676293661)) (node (lf 1777801) (lf 129753378816036) (lf 1777801) (lf 1777801)) (lf 70927023841345) (lf 9150620980841263448104))) (node (node (node (lf 10134610055) (lf 1144052852273938528) (lf 10134610055) (lf 10134610055)) (node (lf 33538124898341) (lf 81373390077966) (lf 33538124898341) (lf 33538124898341)) (node (lf 139652943757470) (lf 122060286967896) (lf 139652943757470) (lf 139652943757470)) (lf 3342663)) (node (node (lf 86321931657363) (lf 17181335680) (lf 86321931657363) (lf 86321931657363)) (node (lf 483379) (lf 8707655917696434176020) (lf 483379) (lf 483379)) (lf 68727060930605) (lf 7822203197156533583896)) (node (node (lf 51129505521685) (lf 9445498652451324379144) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860061) (lf 8781388857392947822624) (lf 68723570860061) (lf 68723570860061)) (lf 113643491687329514818043960) (lf 7084387479601361141788)) (node (node (lf 11476967587) (lf 8707556834106585333772) (lf 11476967587) (lf 11476967587)) (node (lf 121510599237843) (lf 118758665027626) (lf 121510599237843) (lf 121510599237843)) (lf 70926084087873) (lf 7896071249239915102252))) (node (node (node (lf 1155085) (lf 806237801183264780) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8560054940210190172174) (lf 95119232770189) (lf 95119232770189)) (node (lf 59930430971941) (lf 140753058660456) (lf 59930430971941) (lf 59930430971941)) (lf 3195245)) (node (node (lf 2080579607) (lf 639585917903945736) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 8560289130689348747284) (lf 1515699) (lf 1515699)) (lf 62129856946281) (lf 9298023787849274884120)) (node (node (lf 8117288054694580748428) (lf 122054918258696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114341567) (lf 127554087092256) (lf 17114341567) (lf 17114341567)) (lf 17114816699) (lf 7084306415907579953182)) (node (node (lf 8412526037914533249156) (lf 90169349013516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 122610110881991) (lf 8781650071668893925418) (lf 122610110881991) (lf 122610110881991)) (lf 3195149) (lf 864786793483468846))) (node (node (node (lf 10805698701) (lf 12013797408) (lf 10805698701) (lf 10805698701)) (node (lf 105015105904783) (lf 8191327224318187470862) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076870067985174806694) (lf 8781713149551467921500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 6346382606463792283672)) (node (node (lf 101715631349909) (lf 693629113432489992) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825541145) (lf 9445498662346929029146) (lf 3825541145) (lf 3825541145)) (lf 2056439) (lf 1035911484695953432)) (node (node (lf 122606218043535) (lf 9445732839631948070920) (lf 122606218043535) (lf 122606218043535)) (node (lf 9445602264933327044768) (lf 7969759141945038684196) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1153060609204256988) (lf 7084324435803647606824)) (node (node (lf 89464347826477860678582308) (lf 7969786150348663422988) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 53332287332377) (lf 8191246178216592326704) (lf 53332287332377) (lf 53332287332377)) (lf 3244315) (lf 1116991671688233012))))) (node (node (node (node (node (lf 286725) (lf 9298023806540972556346) (lf 286725) (lf 286725)) (node (lf 128104984289445) (lf 891789696731414540) (lf 128104984289445) (lf 128104984289445)) (node (lf 136903762043093) (lf 8781623053369664536624) (lf 136903762043093) (lf 136903762043093)) (lf 3211553)) (node (node (lf 1450127) (lf 16577232932) (lf 1450127) (lf 1450127)) (node (lf 8781505959783715618958) (lf 84672327663636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 66528037642343) (lf 7822122132363240767512)) (node (node (lf 7969822190145161560200) (lf 8781343808202534502408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 972862187813437466) (lf 16711622837) (lf 16711622837)) (lf 1728691) (lf 6198817663272125448220)) (node (node (lf 8191210140627843104910) (lf 639588116927201292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179227241013254) (lf 8707655926492527198244) (lf 179227241013254) (lf 179227241013254)) (lf 141304358887615) (lf 9150359772062875484200))) (node (node (node (lf 2483134469) (lf 9150548947436481200212) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 8117540246923703418892) (lf 11611234467) (lf 11611234467)) (node (lf 69825498701911) (lf 990910671452045372) (lf 69825498701911) (lf 69825498701911)) (lf 3359031)) (node (node (lf 14161191059) (lf 14765416540) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678120) (lf 7969732111551181389844) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1941731) (lf 6420241640352802766872)) (node (node (lf 18143888236557) (lf 8707601867903835865096) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126002723126591642) (lf 8560262112390119358490) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 991351) (lf 7895981168451274506268)) (node (node (lf 10625756967207516225560) (lf 8559955859918876213260) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 761869) (lf 8781623046772594769956) (lf 761869) (lf 761869)) (lf 70927023743041) (lf 6862999537914772619308))) (node (node (node (lf 7305658333200028598407) (lf 1135043453861691504) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538393350181) (lf 7969687072256372719630) (lf 33538393350181) (lf 33538393350181)) (node (lf 53332690018337) (lf 122060555403356) (lf 53332690018337) (lf 53332690018337)) (lf 3277145)) (node (node (lf 99516339658901) (lf 5682227753418909384712) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466515) (lf 120956211920916) (lf 1466515) (lf 1466515)) (lf 138554371768492) (lf 810731503327019032)) (node (node (lf 51129237020685) (lf 8560081958509419560968) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311917) (lf 7305703374689027883040) (lf 68723839311917) (lf 68723839311917)) (lf 9445854497302812360920) (lf 9371783744745506291740)) (node (node (lf 29140078370853) (lf 720652910220017676) (lf 29140078370853) (lf 29140078370853)) (node (lf 134705007206549) (lf 130853293113386) (lf 134705007206549) (lf 134705007206549)) (lf 141304291885304) (lf 9371810775139363586092))) (node (node (node (lf 94568470126724) (lf 1044933529236733964) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062946280693907596) (lf 972855590743670798) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 134706081079461) (lf 8707836089169320017990) (lf 134706081079461) (lf 134706081079461)) (lf 3375481)) (node (node (lf 10671546515) (lf 6272559592575707807752) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 87971265249306) (lf 1564851) (lf 1564851)) (lf 70926084186217) (lf 9150539907251877609496)) (node (node (lf 52229017165851) (lf 8560181037701221892104) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325167) (lf 8117540257918819696672) (lf 17114325167) (lf 17114325167)) (lf 70926889361469) (lf 7895981169550786134046)) (node (node (lf 15503532199) (lf 6494019602851450667020) (lf 15503532199) (lf 15503532199)) (node (lf 9076798002144061571222) (lf 1062946276330930224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211535) (lf 95665028595758)))) (node (node (node (node (lf 1106053) (lf 9150539929242110165056) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 1062926485121630220) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16711885013) (lf 8781650074967428808752) (lf 16711885013) (lf 16711885013)) (lf 3375401)) (node (node (lf 1319053) (lf 1071955129014272042) (lf 1319053) (lf 1319053)) (node (lf 35737416622125) (lf 8781343814799604269076) (lf 35737416622125) (lf 35737416622125)) (lf 62129454227497) (lf 9150287705672744402968)) (node (node (lf 1270031589472165906) (lf 720650711196762120) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12416524441) (lf 118757591285786) (lf 12416524441) (lf 12416524441)) (lf 8121131061) (lf 7084261378811794538524)) (node (node (lf 35736342749213) (lf 8190993956846249820172) (lf 35736342749213) (lf 35736342749213)) (node (lf 126458200121478) (lf 1062939679261163556) (lf 126458200121478) (lf 126458200121478)) (lf 9445881521099734106302) (lf 9150449844055423057960))) (node (node (node (lf 11074117765) (lf 1117010363385905238) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 8781641047976964751372) (lf 12550758563) (lf 12550758563)) (node (lf 1576312652513853470) (lf 120959567364166) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 3309885)) (node (node (lf 7748434236364146507923) (lf 15570722920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 93468420816916) (lf 11879702697) (lf 11879702697)) (lf 2056431) (lf 7822194189957278826520)) (node (node (lf 33537051025429) (lf 93467615510536) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026781) (lf 8560289133987883630618) (lf 35738222026781) (lf 35738222026781)) (lf 2040055) (lf 6862972507520915324956)) (node (node (lf 10805829785) (lf 5903651734897633214476) (lf 10805829785) (lf 10805829785)) (node (lf 14430134419) (lf 8560081977201117233194) (lf 14430134419) (lf 14430134419)) (lf 70926889590849) (lf 7084387488397454164012))) (node (node (node (lf 1188972292462395396) (lf 135798813327368) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59927477755949) (lf 7969714093854136991758) (lf 59927477755949) (lf 59927477755949)) (node (lf 70925010280481) (lf 140752253354076) (lf 70925010280481) (lf 70925010280481)) (lf 3277151)) (node (node (lf 117110136348821) (lf 630578718649188360) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337364) (lf 130851816718356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1648386740367253606) (lf 837753100017549336)) (node (node (lf 86322065875085) (lf 972852292208787464) (lf 86322065875085) (lf 86322065875085)) (node (lf 95509714830349899516968988) (lf 10737909792) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 9445854497302006923448) (lf 864776897878818844)) (node (node (lf 95119098552483) (lf 8117288045344570212364) (lf 95119098552483) (lf 95119098552483)) (node (lf 1098999269854716052) (lf 8117540263416377835562) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3318163) (lf 94565516967980))) (node (node (node (lf 148437156880390) (lf 12013649934) (lf 148437156880390) (lf 148437156880390)) (node (lf 61026184060971) (lf 120955809267726) (lf 61026184060971) (lf 61026184060971)) (node (lf 1099008067021611172) (lf 8191345279398627213400) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3219847)) (node (node (lf 14429642887) (lf 7969660047360073564168) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 8707583863400931000346) (lf 1564823) (lf 1564823)) (lf 958547) (lf 83570400690200)) (node (node (lf 105014166282395) (lf 8560262102494514708488) (lf 105014166282395) (lf 105014166282395)) (node (lf 70922862567473) (lf 8781623044573571514400) (lf 70922862567473) (lf 70922862567473)) (lf 139105067180253) (lf 7822203200455068467230)) (node (node (lf 15503581351) (lf 8191120057635816423436) (lf 15503581351) (lf 15503581351)) (node (lf 53332287348821) (lf 122057602613296) (lf 53332287348821) (lf 53332287348821)) (lf 3326223) (lf 837768493180338228)))) (node (node (node (node (lf 1335431) (lf 1135012667535917120) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 122055186694156) (lf 1400875) (lf 1400875)) (node (lf 12839492374438441811996) (lf 14496235580) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3309867)) (node (node (lf 1450145) (lf 1466428) (lf 1450145) (lf 1450145)) (node (lf 62126769446959) (lf 7305631310497920057364) (lf 62126769446959) (lf 62126769446959)) (lf 15638257893) (lf 6346436649659320827928)) (node (node (lf 87421711769747) (lf 8560009900915381501960) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638710399003) (lf 129752707727386) (lf 34638710399003) (lf 34638710399003)) (lf 16712114389) (lf 6346436651858344083484)) (node (node (lf 53330676293663) (lf 6272559594774731063308) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638143175) (lf 120957285662756) (lf 15638143175) (lf 15638143175)) (lf 2105473) (lf 1026913081534218280))) (node (node (node (lf 4764803079) (lf 139646433362016) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350187) (lf 8781695091172493295628) (lf 33538393350187) (lf 33538393350187)) (node (lf 14967029918) (lf 130855172161606) (lf 14967029918) (lf 14967029918)) (lf 3227975)) (node (node (lf 83418980732527781374738436) (lf 16577822828) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460905) (lf 96766955749396) (lf 12953460905) (lf 12953460905)) (lf 1126030764565872810) (lf 9150359763266782461976)) (node (node (lf 51131384569883) (lf 8560054936911655288840) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 8781713113267584204826) (lf 68723570860085) (lf 68723570860085)) (lf 70926621024345) (lf 7084360458003596869660)) (node (node (lf 1335331) (lf 7969687071156861091852) (lf 1335331) (lf 1335331)) (node (lf 12544308438262711230546) (lf 1044928579018129450) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 70926621089889) (lf 9150422824656682041388))) (node (node (node (lf 11342651529) (lf 806222408020246540) (lf 11342651529) (lf 11342651529)) (node (lf 59926403915789) (lf 765690006005432334) (lf 59926403915789) (lf 59926403915789)) (node (lf 15504007331) (lf 140752387571806) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 7822230218758660702340) (lf 8190984947447971807240) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 8781623037976501747732) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 17114718439) (lf 864774697781821464)) (node (node (lf 121506840682637) (lf 108860778528776) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575611) (lf 118757993938976) (lf 12953575611) (lf 12953575611)) (lf 2072827) (lf 1116978477548699676)) (node (node (lf 6641602578041397330052) (lf 9445453618654073847820) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 122610110882003) (lf 8707854088174666743850) (lf 122610110882003) (lf 122610110882003)) (lf 3260681) (lf 7822284274044454305838))) (node (node (node (lf 11745222791) (lf 1112485875318915098) (lf 11745222791) (lf 11745222791)) (node (lf 105015240155307) (lf 130851414065166) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076870068535266394278) (lf 8781713147352444665944) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)) (node (node (lf 48929945329673) (lf 6051225685288554807304) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361316282518) (lf 93468823470106) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 2007267) (lf 8486529178191163850776)) (node (node (lf 105014032031887) (lf 8781641045777941495816) (lf 105014032031887) (lf 105014032031887)) (node (lf 869299194036617376) (lf 9445777888822361391136) (lf 869299194036617376) (lf 869299194036617376)) (lf 1153060609606975724) (lf 864777997390446622)) (node (node (lf 57727649128485) (lf 792710504258076684) (lf 57727649128485) (lf 57727649128485)) (node (lf 53332287348761) (lf 140749300564016) (lf 53332287348761) (lf 53332287348761)) (lf 3277077) (lf 864790092018352180)))) (node (node (node (node (lf 872488965) (lf 1144019866925006912) (lf 872488965) (lf 872488965)) (node (lf 1342104577746755618) (lf 140746884644876) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 16913244316) (lf 15838576700) (lf 16913244316) (lf 16913244316)) (lf 3309873)) (node (node (lf 1812127763) (lf 14496235571) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446953) (lf 8781370836397368541204) (lf 62126769446953) (lf 62126769446953)) (lf 136904835899561) (lf 756688306724732952)) (node (node (lf 102265051635858) (lf 738665109706276872) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015911211163) (lf 8707755000186771390490) (lf 105015911211163) (lf 105015911211163)) (lf 16980549813) (lf 6420241642551826022428)) (node (node (lf 53330676293657) (lf 7305577262904345001996) (lf 53330676293657) (lf 53330676293657)) (node (lf 1908873) (lf 130852890460196) (lf 1908873) (lf 1908873)) (lf 70927023808625) (lf 1116985074618597416))) (node (node (node (lf 11208351879) (lf 1035953266137808996) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 7969660050658608447502) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332690051161) (lf 127557845188696) (lf 53332690051161) (lf 53332690051161)) (lf 3391829)) (node (node (lf 117108257235091) (lf 17181892736) (lf 117108257235091) (lf 117108257235091)) (node (lf 417811) (lf 9932603412) (lf 417811) (lf 417811)) (lf 13429788193594314358828) (lf 783709904489005080)) (node (node (lf 33537319477261) (lf 96766150443016) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977645) (lf 93469226123296) (lf 35738221977645) (lf 35738221977645)) (lf 141303956283625) (lf 837755299040804892)) (node (node (lf 15235063971) (lf 8781343810401557757964) (lf 15235063971) (lf 15235063971)) (node (lf 119311307530389) (lf 120957688315946) (lf 119311307530389) (lf 119311307530389)) (lf 141304359002361) (lf 864785692898099244))) (node (node (node (lf 3020136461) (lf 1112482575844458508) (lf 3020136461) (lf 3020136461)) (node (lf 130303739125901) (lf 96766553096206) (lf 130303739125901) (lf 130303739125901)) (node (lf 13134604255219359170596) (lf 130857722298476) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3285391)) (node (node (lf 10268893331) (lf 78074452492296) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 8781650059574266019860) (lf 1564857) (lf 1564857)) (lf 62129856946225) (lf 9371810764144247308312)) (node (node (lf 990879889489084556) (lf 127552476479496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325103) (lf 129753110380576) (lf 12819325103) (lf 12819325103)) (lf 2056379) (lf 756691605259616286)) (node (node (lf 8412526040113556504708) (lf 7305649320498383061004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 122610110881943) (lf 8781695107665167712298) (lf 122610110881943) (lf 122610110881943)) (lf 3244301) (lf 9150449847353957941294))) (node (node (node (lf 11879440525) (lf 16577200160) (lf 11879440525) (lf 11879440525)) (node (lf 7010555477762724118670) (lf 8707854072781503954958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1908841) (lf 9445777922907221852254) (lf 1908841) (lf 1908841)) (lf 6420169582758764707864)) (node (node (lf 119309428007061) (lf 84671522357256) (lf 119309428007061) (lf 119309428007061)) (node (lf 8120639513) (lf 96767358402586) (lf 8120639513) (lf 8120639513)) (lf 2023635) (lf 9150620972045170425880)) (node (node (lf 122608365592719) (lf 8707908112678497615880) (lf 122608365592719) (lf 122608365592719)) (node (lf 1153027619828400288) (lf 792723698397610020) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 2089087) (lf 7822194198753371848744)) (node (node (lf 97318121824421) (lf 8191147079233580695564) (lf 97318121824421) (lf 97318121824421)) (node (lf 66526426865689) (lf 8707755012281399296048) (lf 66526426865689) (lf 66526426865689)) (lf 3277083) (lf 1135006070466150452))))) (node (node (node (node (node (lf 155655) (lf 1135009369001033786) (lf 155655) (lf 155655)) (node (lf 128105521160357) (lf 972854491232043020) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311441764505) (lf 8560280138883256778800) (lf 119311441764505) (lf 119311441764505)) (lf 3277089)) (node (node (lf 11879424137) (lf 98417699684394) (lf 11879424137) (lf 11879424137)) (node (lf 8781505959233624260750) (lf 8117261028144852451348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 62129454243881) (lf 7895909108658213191704)) (node (node (lf 1269787) (lf 9445426594857286320136) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 990876586591354906) (lf 12953526441) (lf 12953526441)) (lf 9224480056518695862450) (lf 6346391615862070296604)) (node (node (lf 8191210140627843072142) (lf 78074720927756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468229559387742214) (lf 8781442902787499622436) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 141304358756543) (lf 783718700582027304))) (node (node (node (lf 10000343173) (lf 116555749523540) (lf 10000343173) (lf 10000343173)) (node (lf 12550774955) (lf 8560262104693537964044) (lf 12550774955) (lf 12550774955)) (node (lf 53332690001951) (lf 1044953867785797692) (lf 53332690001951) (lf 53332690001951)) (lf 3522871)) (node (node (lf 10403111059) (lf 14899634270) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661736) (lf 8707601874500905631764) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 2056429) (lf 6641602569237720039448)) (node (node (lf 33537319477275) (lf 8781388844198808289288) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227823600260169882) (lf 8781623041275036631066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1040503) (lf 774704904257503260)) (node (node (lf 10625756967207516209176) (lf 8707529812508821061644) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 892941) (lf 792726996932493354) (lf 892941) (lf 892941)) (lf 70927023611969) (lf 7084360466799689891884))) (node (node (node (lf 1122313) (lf 1144050653250650224) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 8781343811501069385742) (lf 26941055082509) (lf 26941055082509)) (node (lf 70925010329633) (lf 127558113624156) (lf 70925010329633) (lf 70925010329633)) (lf 3195229)) (node (node (lf 117108525703317) (lf 5903588682303826657288) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 122055723565076) (lf 1482805) (lf 1482805)) (lf 1957999) (lf 7084387477402337886232)) (node (node (lf 51131384569869) (lf 8707655911099364409352) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 7969786161343779700768) (lf 33538661785629) (lf 33538661785629)) (lf 9445854497302812360888) (lf 7822284264148849655836)) (node (node (lf 55528894308389) (lf 87970325725196) (lf 55528894308389) (lf 55528894308389)) (node (lf 1098999269854716114) (lf 140748897910826) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 141304291885248) (lf 954857685445673004))) (node (node (node (lf 1171471) (lf 1112516660705427468) (lf 1171471) (lf 1171471)) (node (lf 1062946280693858444) (lf 1071934784022216718) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1099008067021611234) (lf 9445705852119044259910) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3408249)) (node (node (lf 14429642899) (lf 6493920521460625080328) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 7969714100451206758426) (lf 1466535) (lf 1466535)) (lf 62129722695729) (lf 963853889584152600)) (node (node (lf 52229017165839) (lf 8707754990291166740488) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325151) (lf 8191327234213792120864) (lf 17114325151) (lf 17114325151)) (lf 68726792364093) (lf 774706003769131038)) (node (node (lf 11745419427) (lf 93467883945996) (lf 11745419427) (lf 11745419427)) (node (lf 9076770979996205891734) (lf 108863462883376) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303) (lf 1116988373153349678)))) (node (node (node (node (lf 1204357) (lf 1026926274868412480) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 108861046964236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 136903762026649) (lf 8707908134668730171440) (lf 136903762026649) (lf 136903762026649)) (lf 3457321)) (node (node (lf 1450125) (lf 12013928496) (lf 1450125) (lf 1450125)) (node (lf 62125695688749) (lf 6272613642368306118676) (lf 62125695688749) (lf 62125695688749)) (lf 66527500738601) (lf 6346391613663047041048)) (node (node (lf 1270046982769180699) (lf 87970057289736) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16711622825) (lf 120956614574106) (lf 16711622825) (lf 16711622825)) (lf 7852564565) (lf 7822131141761518780444)) (node (node (lf 53328528793629) (lf 8559928838321111941132) (lf 53328528793629) (lf 53328528793629)) (node (lf 1777863) (lf 1071946878650122276) (lf 1777863) (lf 1777863)) (lf 9445881521099733975230) (lf 9371810772940340330536))) (node (node (node (lf 11074183301) (lf 126451354222688) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654370) (lf 8560289126291302236172) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1576329145255452702) (lf 122059079008326) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 3350935)) (node (node (lf 1220629) (lf 15570231400) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 7969759133148945661972) (lf 12953460911) (lf 12953460911)) (lf 1958059) (lf 774702705234247704)) (node (node (lf 51129237069845) (lf 7305676339897124077576) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311931) (lf 8707863086577828479002) (lf 68723839311931) (lf 68723839311931)) (lf 2089207) (lf 7084333436405832597532)) (node (node (lf 10805813401) (lf 6493947545257412608012) (lf 10805813401) (lf 10805813401)) (node (lf 117661972979858) (lf 8707655929791062081578) (lf 117661972979858) (lf 117661972979858)) (lf 70926889525345) (lf 7822257251347178405932))) (node (node (node (lf 1188972293469052934) (lf 12013600776) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59926672416781) (lf 8560009904213916385294) (lf 59926672416781) (lf 59926672416781)) (node (lf 6913040483) (lf 127558247841886) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 76974940848136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568007182266614972436) (lf 140747421515796) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1648379043718676526) (lf 837753101091291160)) (node (node (lf 121506572230805) (lf 990866690986704904) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 990879885126238240) (lf 4228341791) (lf 4228341791)) (lf 8389615675) (lf 9150449837458353291292)) (node (node (lf 99517413499043) (lf 8560009903114404757516) (lf 99517413499043) (lf 99517413499043)) (node (lf 1761367) (lf 8560262121186212380714) (lf 1761367) (lf 1761367)) (lf 3178761) (lf 1116987273641721900))) (node (node (node (lf 148437157003279) (lf 16577052686) (lf 148437157003279) (lf 148437157003279)) (node (lf 61026184060943) (lf 122055320911886) (lf 61026184060943) (lf 61026184060943)) (node (lf 61029942616135) (lf 8707854113463434182744) (lf 61029942616135) (lf 61029942616135)) (lf 3375485)) (node (node (lf 1253401) (lf 8559955857719852957704) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 90170288537626) (lf 2023615) (lf 2023615)) (lf 811091) (lf 1116976278525444120)) (node (node (lf 122606352326811) (lf 8707836055084459556872) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862567457) (lf 9445705831228323332128) (lf 70922862567457) (lf 70922862567457)) (lf 141304224719069) (lf 783713203023888414)) (node (node (lf 8486285992611741450374) (lf 8560054939110678544396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 66526426882133) (lf 127555160834096) (lf 66526426882133) (lf 66526426882133)) (lf 3178773) (lf 837768494254080052)))) (node (node (node (node (lf 1335443) (lf 1144019866924875840) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833058) (lf 127552744914956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 139103053717661) (lf 14764703804) (lf 139103053717661) (lf 139103053717661)) (lf 3178801)) (node (node (lf 792721504878035080) (lf 2023484) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 35737416605737) (lf 8117288049742616723476) (lf 35737416605737) (lf 35737416605737)) (lf 16712016103) (lf 6420223625954293252120)) (node (node (lf 102815008792731) (lf 9445453616455050592264) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064422427) (lf 130852219371546) (lf 33539064422427) (lf 33539064422427)) (lf 16712114357) (lf 6420223628153316507676)) (node (node (lf 35736342732825) (lf 6493920523659648335884) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564253833) (lf 122056797306916) (lf 14564253833) (lf 14564253833)) (lf 70927023841393) (lf 9150611973642008690728))) (node (node (node (lf 4764852231) (lf 1135043453861691488) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131661) (lf 9445777877827245113356) (lf 26941055131661) (lf 26941055131661)) (node (lf 17047478430) (lf 140750776959046) (lf 17047478430) (lf 17047478430)) (lf 3260743)) (node (node (lf 83418980840616371656237074) (lf 15973376110) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 864788446912544936) (lf 7969786154746709934100) (lf 864788446912544936) (lf 864788446912544936)) (lf 1941613) (lf 9297933715856727310360)) (node (node (lf 18143888187405) (lf 8707628889501600137224) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 9445804907121590779930) (lf 33539064438813) (lf 33539064438813)) (lf 113643749955258445950943320) (lf 810733701276532764)) (node (node (lf 2885984291) (lf 8117261023746805940236) (lf 2885984291) (lf 2885984291)) (node (lf 12544200349672429731860) (lf 1071950177185005610) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 70926621089857) (lf 9297996777246626889772))) (node (node (node (lf 1253513) (lf 806229005090111500) (lf 1253513) (lf 1253513)) (node (lf 59927477723149) (lf 93468018163726) (lf 59927477723149) (lf 59927477723149)) (node (lf 1859747) (lf 129757942218856) (lf 1859747) (lf 1859747)) (lf 3309929)) (node (node (lf 7822230220957683957892) (lf 8559919828922833928200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 9445705824631253565460) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 17114718383) (lf 864774698855563288)) (node (node (lf 121506572181645) (lf 118756383326216) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 120957017227296) (lf 12953575599) (lf 12953575599)) (lf 16980598971) (lf 6346436652957855711262)) (node (node (lf 8412526040113757855906) (lf 6493992581253686394892) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119311441748167) (lf 8560289142783976652842) (lf 119311441748167) (lf 119311441748167)) (lf 3293449) (lf 864786792409727022))) (node (node (node (lf 11745353871) (lf 12013748250) (lf 11745353871) (lf 11745353871)) (node (lf 131404458762415) (lf 140747018862606) (lf 131404458762415) (lf 131404458762415)) (node (lf 9076843046387410583718) (lf 9445804941206451241048) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 5829873772398985314328)) (node (node (lf 31338296188937) (lf 6272586614173472079880) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639449) (lf 7969759136447480545306) (lf 3825639449) (lf 3825639449)) (lf 2007251) (lf 1026904285441196056)) (node (node (lf 122606218076303) (lf 9445723832432693313544) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620231119024) (lf 6494019616045590200356) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1153060609606910172) (lf 86868935573534)) (node (node (lf 57727112224777) (lf 96766418878476) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526426882073) (lf 7969885249331675054128) (lf 66526426882073) (lf 66526426882073)) (lf 3162395) (lf 9298023803242437673012)))) (node (node (node (node (lf 1409359877) (lf 9298276011418640646208) (lf 1409359877) (lf 1409359877)) (node (lf 1342104577880973346) (lf 7969885229540465754124) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 138553297895580) (lf 15972810812) (lf 138553297895580) (lf 138553297895580)) (lf 3391797)) (node (node (lf 5570256915) (lf 14496981080) (lf 5570256915) (lf 5570256915)) (node (lf 11215908654132681343016) (lf 9445453623052120358932) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 16712016041) (lf 8486258962213521129496)) (node (node (lf 102265185853586) (lf 90169080578056) (lf 102265185853586) (lf 102265185853586)) (node (lf 855786745484361882) (lf 9445624763136495632410) (lf 855786745484361882) (lf 855786745484361882)) (lf 16443547861) (lf 6641602571436743295004)) (node (node (lf 10625612834976808796184) (lf 7969660049559096819724) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15638143113) (lf 140748495257636) (lf 15638143113) (lf 15638143113)) (lf 70927023808609) (lf 6862972516317008347180))) (node (node (node (lf 13355835527) (lf 9150621013826612281444) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898317) (lf 8707529813608332689422) (lf 33538124898317) (lf 33538124898317)) (node (lf 70925010329693) (lf 129756868477016) (lf 70925010329693) (lf 70925010329693)) (lf 3473749)) (node (node (lf 99516339626131) (lf 1112519964743286878) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482931) (lf 972858889278554132) (lf 1482931) (lf 1482931)) (lf 16980484325) (lf 8412499007516312977432)) (node (node (lf 51129505521677) (lf 7305703361494888349704) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221977629) (lf 7969759139746015428640) (lf 35738221977629) (lf 35738221977629)) (lf 141303956283577) (lf 837755300114546716)) (node (node (lf 11476983971) (lf 6051252709085342334988) (lf 11476983971) (lf 11476983971)) (node (lf 121510330785941) (lf 122057199960106) (lf 121510330785941) (lf 121510330785941)) (lf 141304359002305) (lf 864785693971841068))) (node (node (node (lf 1206988891270258692) (lf 98415686418444) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130304007577765) (lf 7969786151448175050766) (lf 130304007577765) (lf 130304007577765)) (node (lf 130307497681061) (lf 140753327095916) (lf 130307497681061) (lf 130307497681061)) (lf 3309935)) (node (node (lf 10671562903) (lf 5682263782215928414216) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 8707908119275567382548) (lf 1515687) (lf 1515687)) (lf 70926084202601) (lf 7896161310237346398232)) (node (node (lf 990879889489035404) (lf 129751499767816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325087) (lf 130852622024736) (lf 12819325087) (lf 12819325087)) (lf 2072701) (lf 756691606333358110)) (node (node (lf 8412526040113757855876) (lf 7969732107153134878732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 122609976631495) (lf 9445777894319919530026) (lf 122609976631495) (lf 122609976631495)) (lf 3260685) (lf 954858784957300782))) (node (node (node (lf 1171597) (lf 11006271524) (lf 1171597) (lf 1171597)) (node (lf 8781505959783715651750) (lf 8781695092272004923406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62129454243941) (lf 8781713150650979549278) (lf 62129454243941) (lf 62129454243941)) (lf 6641530511643681980440)) (node (node (lf 6789122479188201341064) (lf 7969687068957837836296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526453) (lf 7969786158045244817434) (lf 12953526453) (lf 12953526453)) (lf 2056403) (lf 1116976278525575192)) (node (node (lf 7010483411371519295630) (lf 8781695088973470040072) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 96768029491236) (lf 1630279) (lf 1630279)) (lf 70927023726687) (lf 774711501327269928)) (node (node (lf 92919941079177) (lf 8560081960708442816524) (lf 92919941079177) (lf 92919941079177)) (node (lf 66526963769369) (lf 8117540266714912718896) (lf 66526963769369) (lf 66526963769369)) (lf 3293467) (lf 1135006070466281524))))))
set_option maxRecDepth 524288 in
private def p23199 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ae281846a9ab7173c3198382993309ac64c86549ab300cc64d4d1382923402670c27104312a5e0dc801881f700bc07d46df81360442336c46f070919ae26786638cbe18e2330c03300d5197601f80788cab09ac10d465382d23354003806a85f7007417d4581858219aa29dc12b152d14e61ff86de87a714ac1e945258a4a14e2293c5250a750b2e293858085730ae416542cf85720b3a317c2c11a25180631786008bdb18bc2f6460b8cda182a320c6530c81193e33086548c5b193c31646458cba191231ac6630c6932b62968ce0879b14b41e6458f875a163a141c52f05051b9e29686e6990714b4656454d8a5a15320f2c53103c9162e297858a864f0b04193432585820c922c9c52f0b251636297858c86430b04190454b8a5a152a2a3c52d0a8d151629685448b2314bc2c840ad858a02b22a4c52d0a910b5615f82d488ef14c423b448d8a62123223dc53108f511ce2988472893b14c464144758a6211d223cc53108f1070616181c087cb14cc1f243e98a660fa2236c49d08d9193632e864c8447005c111811c81f70bd407d82d1019d355e2bf88468cbf193c32f4cfb8afe1342306c02f03b10bee67d804b05f618326aac01f01ea012a6a9c5190ae934ce01a8cfa8c6303e422481a683bf00d46a441d783be00440eb462782e60bd22ffc6150bfd0b6616c86310c4d15e62e385790b9117e633685f88c0f34cc3034b4f802e0352583c30706e92b8e1df8506941314442ba49c583be349413249b195c627144d8812914112b8e5718125027e2c1a571cb4f02662b8a6a8c1f9009d353e2e885db8cda176a6a6c01d19fd158660b856118411e76160879c9a9709ec17a466b883a106c2ab851b0cd5350e1ac8d43030d0c8e160835f0645352607c804a935b26b409e8127028226da4d6cd49028e04d44d64d49939a04c457443e78a660ea420183e69a8f0b041914d45889620526a1c2e106e93376219836319b9350629983e69a7f341c0cf4d3d86d60a8a69dc36d069534e61d485069a6f0f0c20d4cff83f2325a3a8ccff0ea1035e015814d0146035a69ac01503b11d261fb87488cd70efc33583209a6719742ea4d3181f2013a2f8c44501f206822e9c66d0be1014633185d3009f0144000804e9a5f1e6c1848d2d85da0dd2695c2a71a53174c331861a99a314cc6684d27886614cc07583e68be7198c2f94d258376076a691c4b30cd712c428345f78bee19ac30146098c5e1822690c4ad0956141a68fc36b0345347613287229a37026c0594cbf997e10da68cc1530835345e2c484368af314442bc4d15805a096c0324d138aae0c82688c44501f2069a687c1bb03a9343618483749a170b4406a4d09805a06ec12d81d49a0f197430346118c2219ac30b46478cda191a682c5410b91340e28d85749a03028c08c4cff80c61f0a21dc5330a5e10ea67ec5330a5e10ca67dc01d009933e604c80d08bfb19742fe4cf78b0610da67ac2c50586006230ec64f0c3933ce007806499e30c34081458f81ce0f9218fc52f0b1d0b4e16082d505a60c7c01781cf19df028c00c430f861e0842676c2bf018a0c0c16a4ceb80d633a602585e38bc619ac2e74ce786b60dda672c5dd19c70134339c6630ba519963328672981f0e9c607465b8cda196a649c52d192533861888c9299bf0d642e34cdd81d605fa66dc39b012d0c6e15d831a99b30b8416e817e99af14b4187854699ab05a40864cd383620de232cc6330cb10f3624f83cc99a303ac1d483e6999f00dc1c2806b199b18d433185e68ceb01ac003810c8c5319d43144ccb86c609f2664ca93133604945424cc7935233160928a8c859b187c1664cb38a5a0c3c6594cc387b610d2660c30d00aa03fa312c3bb0a0d18360fd82d90c4a1832166c2b9059919c629785530b1518f6338863c8ccb19d4332460f8cc2183a65dc51d19750b5e15f82d6997f154c2ba4cbd8c1e19843344cbb857e0bfc16a461f8c3e199a65cc3c3083106161e180d6830306041768184996f04bc4d64cb58a5a145c18285468c3f19c430f4cb38a22151a541c13f150532c62a98506952f04cc0928a96974f0afc169478d84ae2e9a3c4c3a712bd0a0e2a9858c85030a0417582828d6b1ad41fc86ac8dcb06e40f745f58cba17d22bdc3a9079515de2bd84f30aed144e1608557064911b629685130dc911a628d857886fb1e343c483f90f15041623484f508d9040608282e102010de61be82dd06f132be40b88350b6e20e232bc51f08cd17362e686568a9b0c2c2a646e98a5a0f36187854c87930f2427b83cc8427160c21941e583ca11e2106c20d05be084a372c30f0a950fbe1f786e50dd20fb437746e7862215321f7c6df0dce0fbc37046df87e60fe436f4cad8a261512655c5db0cda1862654c66b0c21329e0b18ca5806e01aa651c02103ee013230ac5cd0c29328664282188c2719b43094c9f806601b264ec037193709bc0364c9980da32166428612992f00d40264c9584da0862649c5110a9118ce33586328c4b19d43124c918c2219ac2ec4c8f806e01b2646c5d9191719ac2f14c898cd617da643c5f9190b19b42f248438176030c00c479d86c2156c191479b861206cc081448d83da11ea241c483108612343cd448388fe120c3ce4c8383ca11d2406c06304cd074636c880d07f6204a0e6c1cd03a2006229bc5250a6d) (q (ReplayFast.packedGroup 6 0x1ac42b78e3f0c1e14240e284f316ba078415786eb04a22a9c0eb8205056a2b7c409880f09162042375c121134e054403e8e6b151628fc0b186611b6a068a157c157029e07ec5cd8251047627c437581c9055e38dc11741c98fe6072440746eb802e004406a41fb805e2d3c0ee41e185121ef43d487cf0f8e1f2c15782b505ee0ff43d1877f038f078424781c703f632f4293460f86de2d720e2c6eb0dde1b0c0e286d50b6e1bb20e2c2f919a6398415782b505121abc35e869d038a0784247860e9c7f38fc0a78aca81c32e1407081bb03b934961328d2504cd38fe0778c1d024239b40ac80c316ba28641b781a70c0a176c71f837917e2092c3de805f04ca099c00e8d2500aa257a736c157159538fe60e812116ba2c541b781a701260214301895f1c7e29ca735c157010e23c2358c51b0835183e0fd860f059d016602c86b104ca075a734c2c90cfd399e60e8b5d02722b2a732c0e31a81398e17682dd0205362601a8d889b8700346e14e6185660de2190c35f0641397601780d51ac3005c0ed4baf879e3922506c5730ade317a38fc1690cc10f960a1825100bd0d1e5298a7308b629c21a1c0c9017a006219fc3eb07ca0fba19bc343068e0cdc3f54333867e0cb438f83290e450cb619f832d06661e9a3d2c0331ac201320c2c2bf058a061219fc7210f4a0cfc3d640e1847e092c0708bae93eb397450649e581c227d412089e48f572e14500478d8f1a1f0c3d583290f6d1e363c687ad066a1e9a3c6c32f06821e92070c2430f19037607080dd003133a60198ce900d9397e0fa87949cbb093c5c24e5b88b6285a329cc891916194a5f2c5db00bd2e36019803711a12df6073801884a7094c4fa425584ae09545be4b85971a2f941288b84971b092c1238b8c941b19bc50689d9848a278a358c02900b23492337c24f049209344ec44b98d6e1acc25c86b08a4b143429246298c5219ba4ebc0330099094e12989d699ab0e9c430482d874e266a412c3a71365208e1518e1d191d14e66cc83f1990e33521f7c3ef0a72208c1fa83f11051208e41283fb105914e61fe853907ee208a72cc3a71165395e1d38c3e814300bc06980d1057e028272ac3a718ad394e0b084348aaf00dc1c241178aae045a728c11d1c660462727c57f085d39360a581189c970f44724c0370705391e0b784349943328408c4e45806a0e0a721c0f10246026c05a8e418bde38fe6458dee9c7b00340098151023a0464032841d06be089c3174e3b8b22162c16e84f30a91079e00c8cf503ce0bd2203c3a9080e350200ac00d002a077271cc26d043538de1aa8d469c6b06a40c144fd89e213f41e545fd8a3a33b208bc1170645173601b85fc8927124c2e686388c4310d421983670b19183e30786209bfb37f46804e3386be18ba718c14b083538be2b885ca9c5b00ac0ab80649c57007c6d14e29829a34026b0cd610b9d05260a4816f1a01389e29684a09b2313142aa8d909c4b15c420e4e238a0612d2710c16119ed387e2b884189c3b322c30b4e1b8c3a0a9a70cc26b191632a464d80091c1901a611c80330caa09ac30a85eb00d1326611c8c989c2f05dc68040a181420bd205fc019017e077270ac1571a6d384e17881869c2317b46d64deb81f237aa707c26f00dd383611c82188a4b0be42924e0b84e2323a704c163006e026c2fe4e078bca17e40864e0588a60e32700ce010169380e20e841b0a3615542834e01800e012a6ffc09b1a15156e2ad83610b1937f61af811c9bf7058433046078c0e0682038c27100e137e60b384411b7137de01a801f0cda35a46d14df5899e37ce32f85ea9be3007c0198da30b9e322c6d84def82c619826f6cdb500dd37ae0198dba9bd3106c325c3c10776364a324c12502ca10b4324864b0bf218d408680070705379e1d785069bcb0c0c16a4de386ba0c826f0c3bf1b25352e13c8d4a9bbf0fc40d04ddd82f605f417a4ddb875a35026ecc2910efd375e0a78dd5814604726e9c1df006a0f446ad4dd1823a373e2ae83209b9b0f841d74dcb814a0f7c1d74dc985ba060a685c165021903f607e8d0a8c4f00ec01e82f482eb05d43134dc786c2156c19045f782c604342fb81a09b8b058c2fec5fd0219370e00a81da9b8300746a781de9b7f09c46c68dbd990a01ba6ddc167088a36e66d68db7834236d668385e89b67010c17a4db182c601aa6d7c09b016936b60b3806a9b570f541d74da9837609640ec4da783ee325a6d2c0f90066012a6d1c0f1009536860f1827e9b3f09ac0364d9d84c200b403245f58bea177a6cdc517060a15226ccc16900dd365e067852301a136562ab8322870311bc1c04d93894e364625285069aaf14d46ab4d8f813604ac66a4d8d847a33826c5c61d054136261e8838299c306dc6704d879ab236162f180489b0702941d74d81802e0762306c60d05a903666668c8e81a7036400780d29aff05a40354c91804a06dc02f8c91192935961358d6f0bca176c3098d6500bd35f62ec805e9af70c0429182d49af3164c2e34d77991a017a6bac5cb0b92154c2c94d73835201e26b8c3610ab6164a6b7c26b191d35b61388c9e9ad70ea41f24637885a193431b4d698c66173a6b3c3ab0159359600282189ac7039407480189ac3322c03545fd8bfa17a40354d5f81360432650c16d023a18bc20e4071994201c26aec1b70431) (ReplayFast.packedGroup 6 0x3a9618b810e9d470dac74c4ea184da3a1274fc2311c593a761ea82129d3715bc20c4e9984da08d41514dd5829a375274bc2ed05e209fa74ac5830b913a4e15f82c303b53a4617581829d1f0c4c10f428d852e0a343c34d3d849a34f2746c0eb1ad53a1611a8e849d17005c0ea46e5824e347a317c3c30c5d05d60ba80770dc93a260a8841e9d0f04e40d34e8586d60c5c1518e110c2d1f461b583170fa13a0e1ac837495d304f40d14a8788962a0e1b781a28a7700e401f83a0828b14ec5418137028a2ba2541c53b15062a1a6c0c00f1b013a0607d811d0156364a73fc15f1c4e057273ec17700f2004c08f4e7b8a6214cc01f838c9c87051c0a28a9082db059408740fb858a0b0408e404382da010c07d44018a6a1002713c0a3023d371629980eb05e936f62988e26993304a46e245f7825217da19bc2711b790cb619b832c992300dc64c4637846e324215cc2f905710d46094863685ef007417b4255803e390a116c24f04a907fe22b822c805300a40ff42cb86a20b2a73cc17d06ca01e2203c0e3080d163e299858e8c1b18340eb4e7782961072290c357050910fe26e84ce845b157411684b4857b10fc72742bb8a42119a088c2bd05760442059c0f1016534060a78d009ceb001c30285d3016939ce22283d1085939c607981a09cdf09740324e6d806636b25d3c35f1ba118be71681570056028c71480d7023a034420f851d06be18bc181825b174d37fe0918dfe9cd703c4733c1231b5d151628a85449b730b1c09080b2952f07cc0198021136326c402646b182ce110435849b18b9e322c6cf461f82ce36e21aec35d0c5d0ae615c861f0a49010e0218a9687bb0f7421a49ad935a26c213ec35d04f90ae628682b89cbb14745d34e538b860c2c6494e3f8a22151271bc12902d53846654821a9b7b36f4670455182623052165c55105952c8e0b38b229bdb148c2bd4db3874a30e26d1c5171b45369e18282d49b470c142a54d65862e30525b3c3050a2e2e9a53dc131027a2b9a526cb67149a059453d4b6782d2058c5b34d5f846e35921f3c0ed07160f9a673c5bd1925170618585c119cd32ae1518cab00bd356e044895e9a6b3274669c037199a19b2358c6b1085932f62f68650969f01bc56fce1d05452a9e60e824b14312a2e0a88064941b06dc64a49f1880a15ea4f1c80f143120a607a804e813b027406d810c904f00fc00c480f874a3122406cb5d024a2c52405cd5904de1fe23d4c12d02c60dac07887a88ff709ac6cf87f99c3a0a823e5c57f09a11ea60cf87559b6a1982335c46f04da19aa3a9c30703c608423a3c1231abd1346268806c8e6f0f6c21946ef863a08ba375c0370cd91b4e5e18a19047e307231cc00d1a6913462f5865f09a1133623782b30c72197c266466b8cd60aca361c63b0bda01b2358c6510bda01aa320c3a5143118de0b1810e8c4736b4223857f02ce183e2f4864d085d13b601a8c971ad219b20b5c1631bda068a053c0a702d6046222fc1411a3d07fe0ff81b903a90ee6232845f0a0d0ede0b387a4870b392c01b8e110c750d3601a83d10c6e0e0a17bc13d00bd0b3e3198c8b006e392403583cf1ca50ace01a8384855f0dc422681a683c306ec11741d188c213120e3c3df035f02ac1d740e1877213b41db4041808236ca058c0b11032168c41040b18b3e16d440e408b82a2106a043c177023d016602c80e10ae6021c00f8c3f012a02145ae8a730066368c2e78c8b0c6619846d6816118a210d41c783cf070630ca043c09312bd01f606f843480b315cc60e805907d603840578a0d0a3a15cc28d85190a2202c41578a190116021c03e8e6716ba04044af8a7301e637c43448151162902c60a180b1038e0acc15a81d7055e02bc0e882c9173502c60a183eb015e0dbc15781d1035e20a43aa80b105621bba0d7c5b7104e0ff43768753035e2d720e8c3eb0ff21cdc3fd83fd05621b0a0e3c3eb015e071c158874703c21d2a0e3c1d1038e1fcc40580b10da90ac602b81af02010abe226809516b9016607082af00460162157c6b10a3215cc0708c1d141a14742b78cd3055e28645f88155005a018c1b68b5d03ba11340dd87bd046a2f0a157cc1d055e05540318b5d17e22e6c22682c9048a1ea2157ca0113c6099c1b682c9048a1e9a02cc5190ae60384506851d055e257c60e814300b6157c5f8836d0496017c2f0862d069a0b2402c8b9a855f15cc5f880e101ea15cc60e81430496017c2ee86731aaa013c01a81f9038b30cc1c88c5681c315cc28d81c501c10aa6098865283c30fe43a741c59a322b2a070c5730d6203847368a1881c3144428c851b0ae6147450686b1038a30745ae844d15960dbc0a78c3f162a0e3c619839b12be007401a80e101de10441e7839918ae356c6998da703e239745cd40e18736257c00e812103c2174407085db005e017c1288b9a83c330cc4af801d039300d402540e18ba217542ed8d0700be067c0708163010a29ca070c23101c1071e1ff83f90da507162b98c1d0a2215bc28c851b0ae6147450686b11c7e142420981c50c1e071c1bc87f31026202c17b83fd03c20b3c0e181c9101a1ef20f0c5090c4619041dc41c78a22146428d85730a3a2834358856f1c7e183c28481c50512078473082b105521fcc409880b101e1e2c3eb82f707fa071a0f0c5110a32146c2b9851d141a))) (q (ReplayFast.packedGroup 6 0x1e4e3c98b09027a2baa3c9c131024a2d422b2c52d0a5e17122b0c5650ac230722b2c5650ac631223a2c23f04ae2f0a3a0c11f02b11cf64dd812713a10906501824113cd123e39e87410b3e1d12241c48f090621043c9883e9e430e246a04e75874e2852553caa7049a093c5014e7182c6194c7904dbb82ce36ec73a8e709ed300cc3584e499c920f3c1094f35859e173a758c3a71839374e1e18d188c8f059c70744158cae140c1e541a7834e18143238414964715642c54ae78ae21082526ca4d15ce2c8c522441f8616107a41ec2710cc51ff660d8bc1062e2c4a3ccc7fd065220523cbcae5062e2cf23c9c4870f2d123e3c9848f0f2a12043cc448f891e122441e479389221214245879284170bac16e820a9b1f09ac6cf82331e6919ae270866a82f305347148dd502f234546e74cd3803a374a643cd8f190e1c7a41dc0371b751fc61d986e08fd7334c6534629813604b405a4569878210622a7c3ab02390c6e2a785690c520c6a2d2c2bf06020bd2292c5a510750d261a483390fd514360788eb0859b14341668524867b0cac1a2833d0fe13d9e0f981f9173106ae0d58e82941b08cc5064dfd814637f27b2c25f03a1376e0738dda9c03007c70040bf805e02fa6facd5904de37d27b1c5e703f201427b0c0f11e8d3d7e0bc831d1c4d3d760008d9e9eb700840f9804c839709240e54f2989c23ca27acc37118413d5e0fc87a49a27007468947478e8e179269fcd3f0bd13d567aa8c5718be13ac5f84f559eaa2fbc2728bf49eab13a42738c5a9ea7333472446638dd6198c2674f5186ca16325c2ce5b13b508b61168b849e9f284c1d9899a9e9b283c01b89869e97116c5bf47f98ff201b27a4c26b110e367a738c4451ce137e609d8df89e8f059c0534d69806a36246b48d549e8b0f0c7a1c14f08353d061b58b4e9cff39fc08d44559c5a055c22a4e4d8c3a0a8a025c5d9191635640254d6789ba2d3a41cc4dd1a7920860b78e4c8e7714542a544058426160c1ea8eab08091cce0bb843688ab130c20e43c7803a017a0f4c1e908aa11da199c50509f20f1a196c333065a1cec399832b0e691cee19e83310e75045608a88211026169441c48218b4616ec41047cf8f8216ec3e741158b6e16d42ce881681cb0e9460b40c181ca04540608d6699a3084c6688cf69e7f04c4125805e8be300cc0b18c990006029a1d6c1650be102b61d680e701593cf628a85489e7712a42518bc49e730b0c1608259045d3cd66428d5c83ab0b9c16d81d51e6a11841084f3784be081423081d69e6b0b0c15f82611b3a01840ee49b1806626c20edc2c3057e00bc0ed41d585860afc016826103a9209e16182c5104d03ee0a580fa9e6707d41504f29992a09b4308c6110541215642a81631e513cc62c985c4910f387414f485b90b608dc125888690b70b9c17282db05d2216c11a885e8e13018c38441939e62064c0c5874a9e631b540c786829e5f387469e47ef86820cbc3f74f2d85820b1408f4f2b8206033a794c16105820b1408f88569e4f05847134f2582a203ea6c8cd910ae61312791c13d024a2c0a303c607009d3c8630181a09c4713fc7114f1f88a611d278ec13b14253b661eb8ed89e37193c22e4f198146057278bc0211a913b660558ed89e2b05dc03c4f1387aa1882788c177086936ae0558daa9e1f37dc4cd464b8ae2192c20c4f0d8ae21312785c0350cd93c2617b8d4f1c553c1e0bb81189e0b05dc7134f03804207dc2764f0187462d5a249c00b043d0ace23784db03ee116c24982b29dff0e9c77ec3a314253bee1d388ce9df30e8c61c4ef787462b1277ac3a317293bce28e82d69de30e8c4ac47478bf21d1a777c3a718653bb61d38c5c9dd70e8c62e4ee98c9a39ca773c5351061180630086509dcb0e9c5084ee3874e285a770c4ff0ae92de67708251047e2de2770cb89047a2ec2267c46f09b6133a293c2410a4d21762ff810a90b7217442d82f49dbf282c09389ce9da30f0c70f472589ea12d2213c7270e0e109c39248e191d23b444704edd877e02940684edb806638aa021c15300853b661dd83ae9daf080c0fe82f48ddf09d43774ed586420462769c0ab079507ae0f381eb05e93b46474814312190a1e15b82df050d0f661ec83ae9d9f058c75243fd87fa0fec3e7428785ba0a1a5d3c0a31bae053c5d38d0083db07b42504ecb831e06640534e4f82d2393a75ec2c51d7923a609b813d11d1107e64985490a2a107a719cd011bae38cc7654d1381f2029a675c1210239161631985d88a4f0c5c10e800b02150d4e02083e30719036e1fe8526814f00cc675406b85a20102021c0a702a600bc68980a30085012e01985d90bba322c339806b00da036c02542fb8bce18d4725427784ee161426c427384b20ada06dc0db06a609cc17d4ecd883218961e086249d97053c20f4ddf87da377a764c3131bad384618b8e10861f078c1874ec7829e385a762c14b023503f601780fc9d8707e42764ec1837a006275fc44706e2069275ec2bf01a911e60f684789d770c5c71c4eb985a2034a75bc5bf05053ad629684109a37049c07882c91a353abe0b28eae9d6705846804e9989ba3a62758c13901693abe093819e9d5b0ea46a04e8781e63a1a753c35b0b210ef61de8ea69d5715bc690455d8aba0c92202c419080a1712754c127062e05b2753c0a51b55) (q (ReplayFast.packedGroup 6 0x3fae0b081631a022c527f4c14318392ede1258237176d268e4618d8913453f9e70f8de1878a37827f2c2cf0b9e33fa7a9c4a913cd35860078d60887333dc1098161079e3d4c652414b829610e25cbcaa315de05245cb4eb393363acc4d9452b8a560e1a6b1cd63030d3f8e1648143016d39362e78d5499e7054420e84c319e63942410c5eb04d6393221cc82102de046c6ed8dc708713f86055811e9fbf37dc62e4747994e058c3a34d8b9b16175a2bcc4ad0af13f760938163194e0c5c7b84eb982c60c5c093810e9cdf055c0158e6f1259028675c80a09d1f1584626428b85161f5a318c14106d618c20dac1b51d1d3f6e078899e9fb326bc68089969faf03c451e4fd599fa055c7c1841a9fa715c42b2864a9d0f0dac743436f9a722fd41b78be29eb30bcc177817f087515a62b985689e5f184c1a44d8f806e363a764c14d1c1b028c6e8cdfd1ba1371621b8dc50865381e64e826f1e5d365e1368e0c9a730dac7ac4ce185261e82583cca702c636d454348fb828204a447d4a2586260c5c6eb8ae490bb097c2308f651b0239423bac3491c723b24572477184763382089c26b022515ae668841a842f10742b586250835044e18b81691b3217942fc86130226002c10b421d90ba08723b5c12d1c0d1d7e6ee86268dbf08e45ae45ff8dbe17fc1a4461184da07cc1198610837b07640eb81bd0a46141a3acce6b1619147e5ff808f1449064e0c9875b0ed60a4c3ba419383261d6414a875e83270a4414e87708323064c0ca8191031a1a22169c51f1a71088e0ab8e2d01d3028c0158dd5023237f40c38b0701be358c0748d97019e088c1694df597d22fac1d98ab4817313746fa40b78172000c05b4fd184b2075a7e7c4a30ab50ad62de828284170ad41054fcd8ab20c7a7e5c4b119fa380a7e4c3a717e12e0e7b38c0b03f207dc5c14fc7811a2d52672c01d19ca0f1a7e2c235183935c61d38a0e823b35c408e4fc381122842358c3d10d610c3e156830e8d6300dc3584fc185be0dd2511c3a5144534b61708d2c951304e40938a889f7f049c5464c91862e324275ac5331d693ef61268b5c93b30b8c17783748f57307411689d90f553c4e17082f104213aee25482808a1b078c2904377803e143207dc2e901f50d2611a8eba868b0d6c1bb42fd868a0d2206dc2fd01b53ade1ad8eb680970074025417580e605d21a9c4ff1e2503ee17083528167007c059404381f6010a68dc0211a352a1e0a08a86821304245724fbb82d22b927dccfb90256280c09689b29f732af4542813113353ede77b8aca8e8b199c369cbf1178608dc50c424387462fc2120c6d30482090c3a28bb09f6b0d5c13f4fb3874a27da7bfc3670505154e2a98fb31efe09c45d44fb394ae09b452e4fb19f622f8c1b88b4c9f630db41b78b429c3b38741524faf9abe2f027d6c9f7074a2faa7d5cc59178209c45384fa9862e2c5a7d3c13316053e961d28bbc9f470e945ab4fa1849a3082293c5f90c26149a7cfc5db05ed33a600e8ce89f3b0bdc6a78d329f3707e464d4f99874e287228cc51908cd074e6a58626839f073c0e980189dc313dc7704f9788c2285a7cac3df0869347e6da8d1e819b1064066841c9f270e946254f91874a25627c7c3a5119d1f261d2899a8d6b02544fb455397e63dfc53a44779842092c5fa445388a611da29bc4a904c5015602a8cf08a17154c28885bd0ae906ce0d98d0c87f71ad41fd83ff0f91105628f841481b7142c06d41ad861a037c0d68536808301041c64f8d80661fea7abc01f1ead189e31380789f170e8c4b74f898212063c5724f878746318a664ccc90256271c09189b29d07336474141e983d200627c2ccd90a953e0e1df83c51a413e0604489c69eff09ac1378bc49efb0e8c61645ad906220cc2d68810825704ac0a18b029ef719cc4144b0785c20b740c342f999a21062166c2f90599082e1058b069ef3147416a4f7783e6008464d4f758bc63562681c5551a053dce17582dd04213dae2238e4e9b4f09240f98da69c87053472143f187e21c7a76fc1e31ed60842703c71f02d2026c70349d79dbe275a7b8c5e51edf17e40874f6d84962d32405c4e103f2202a7b5c2dd05093c761308e2c9dbf178c03646118c22283264dc03313ae178c64d4da789ba202a5bec3650aa60a0c25185748a2b10342a2440f8a2a0c44207854886ef16fc1bb45178a2e369a076c0ed16f927c628a89f09c7308d471c4e43805639ba66ac095111d17de04d85f6996f07dc1db4c8590c20e9445247558eaa0682043c2c1058a021a2bcc5830af1075604481d4961336346428d6c95db00747614aeb83f21fe24f2ccd510d127361b682a2936f09bc3fc49a1811e284a334cacb143204dc5ae466793ca199611c824f13cd193e03280968c7b04fc4e38f1d133511760a2845d136e268409189cc89df322c2f7445d88ba32dc4c9445d827604a44c8413f827e2b1409b8b56827f04fc72143b58cd2199c327863d08ba13bc1da459f874e28ba165c50b059514de02a810285970fe42cf85370cca0b2a39ec73d183904d65758c1d028204d45764aeb983a2dc40938b2893a327444dd8b57024e2c3a4e8cc17160604a45a649bb828204d457249b984d63a12420c35903051e6e02b879a901b04f40988ae4837f06fc117473d901a1cf241fc25903c11e4e3c98edf1371) (ReplayFast.packedGroup 6 0x283c6b48a14931f138c67d4915943a26944fb47758eea2d5c3ba808d14251dd64c789c71f022d0452789150eea293c48a803316d22a640478d551eea2d2a5a0cf81138e2d04716808f149608c45a1880b121d2d060478a4b1686243c4dd8a928eeb38b40478b4b1ab23ddc2f28b990c26096c5a8877516812b662588ad8931f02344c78a170d6a261c13784e10122054c467880b1ab207e42f5861d054a2a9c7128a1d134b0db4501498f812a0244702898f13fe269451388d70e7f00cc39f8d589c0b261c4cd89f71376233a6f6c443026715fc09943fb88860fea0e5c9b7054200240e586189aaf137c6ab4de98ab60c8c21b4de79efe10ca3cbc437086605c47568d411dc21062145c28b0f2d37661b888209b9b12a42a94db997762fa460a8e8516191d862548b3c8e131c243b0437389522eea15bc37304ea0ada6dbc1b71685182e7558f830831072e30581ca8cdf015c342427788a609da129c66f04a536c61348d989b4734f470c861697c3054420e43c187823a6a2e3ce770b8d06de0fa81b684f705f413d865c91b7236c13789528f2f2f843d142338f2e2d320dbc1b704663ca25f0cdd90f7926ee0fc89ba97bb09bc1358be0908f211c137826b17b936662c184d90712084a54ecd9901f203d454e4d9995aa03c45b64d8b94da2ef46228c1702262c3a6b1c3170f3d337e5728349169926ee00f8c9a929f0c5c10ec1631ede179410e8db092273d641098cf70b060f8c1ef817f1d56337a10ec009000e0872480c5e50bf2184c249c493021523ee47d894f1226049c48048fb937623ec4864d61826223f269dc5711e1a159420c84511fd92ca65ea83171651347e6f48155008134260ab8d1499e712bc3a24cd786f20dbc36b4cc39a2a36e46844395982209c45d64041872a0102367c04311f91b1636286d706521b3a65ec4ad095618940454737824e058c6d885270bc90e560a88ed907b638f467e8e051c0501061ed8f5919861cdc1ca8cd906ce01040bf82f11e3d32c60b18db71bdd32be010801f154532ae07c8fd69907049c6f54b478a3615ea56ccda90576343a1fec0f107f92a0e1788e9094ff05bc762458f9f76198208cc58f0231296e1d388f0945b29cc6ce8a5293e709c47a9472f8f42018c397412d82821104096460189ba381a1aac35506b2389a096c1671a3e191a086c12d02d2026c72786010219226e12582371761211e52d826d14fd20de1d48418881b103470f46d38032140c0e046658cca1b4a1fdc3fb1b311c6e1258023028632aa2e3c5c70b961e746d1871a906b3a746904147828e305c0988b0e828f051c7d348338fe63cc2418cb47128203c455b482981e220a2415c24d04722ec2414c0f91585207e60981431581204e0a8808b083a15bc7698e50901339ec44d4807824a20345814805938e20345a648039a0200bc0a78dfd1ac51ffe27382a68dcb049c37247f7824e1114372c6750dc9011617482e7008a33d23fac2810fc914e609185388fe7172c1ad85c48f1b139c3c641cb83ea116c0e547ef9d0e008c5f286048f9b07e47bd83c68f8f07e46c588288f1b116c72f473f8bc635522fac1391cd1165e1df8e028a8f093460c453783f23e32292c537098904ce2ca88351d4e19c42a385a8825f165c2928814825704ac09989a8825704ac516812f137916460b38e6d1b6a2a0a215c37906de20421fec5f51fc50fee65e8e4e867b0fec1fe4115906a1ddc215882a8163045419e80b10b72169c42340b181620cf22c5c5110e7d04ce56c81331519151e2c8858b05ba13cc2a346e9849a34ea2d8c1291e55168664186e88b2f16c42cb452f8a5e1682286c4a919e50b4e29982d285570aac286434585fe0d121dac50f076915862ca856088a70bac229428d81523732103cd9b1926081c0eb428b851a0a2c3c5474f9d82379a3a6c419019a37b2374ccb50dd2075a1fec6af07fa1f1a3a4c74914de2d640b18b108e933eec5258165148501f61f1807c852f20443e682970f2116b62d785ac8e7f32d466b81d68e7320d4419859b10211cc60078e8a8e2b1c54394829d0e451c6e3c688030fea0cd440d47178e9a1cfc19487388b6f1a0c3a4874e8b5b16d42dd881e852316b43a6871b05221cc22d6c5ad052a0a4c38c45ad8e2e0a7439745a98b5a16a441b85b7102916a62d885af0b52204a2cbc5970b5e205a3f6cd61023d1e665fa8c2108ee08d44f94341865e1e64403432f865e0d0419a8800865f1fb419787f28f1b1fbc3ff83291011168628d8cb0867b045465788310b42204217ec33d0f1a0bf43fb833110090cf61b4833d0f19400e01989d6a00303d40534113846a044a7ffc0f1006637e27fec02b029a01927fdc14317c93dee7bd85dc8ca704a40b184410ca519d630286030bf2322c33a46538ca6180c3724ff9804e33ba7fbc3a5141d3fd622480f30bed2ba61b58ae89fe73054586831717753dc6128824717c52a0e2238a829e57058c7b88ca69dab0b1415f82e905b63caa055c4ff0a9e02ac76a4fbb82ce3eea6bfc0371afd10b665e842c9dd304c46af4d9f82ce3ba42f4444b86e2112c0d14d7f85f635fa6bbc023026e35dc6d64cb7804232da410c8211b3d3fc66a783c69fdf121c2ab4f19831e06343c540a1805e035478c80a084af095c1278be29fdb129c31249cd8496273269dc5631a75)))) (q (q (ReplayFast.packedGroup 6 0xd1e044808f068e1dc44b68c01184e35641b585e50bd617e430e8795164a054468a8d9d179e3a646394795984e1ea475c8ad31a122f3a3b8c95d17de306c6ac80f906d617ac30e84151626054468a8d9d17823a6462b441586d6058c0938414868f023c044834712ae2fa460a8d5903f209bc270836b1c390d1e047834702a234546ce84c70502154c3ca8ba70ee11e5627089811296257c6d1892c8ee306240808be3127a2ad441481390cf90d1e04783471b3a04840ab85bd130223f44a588eb02c60dac0798414868f023c1a38e2d0462096c26385530bae13844c088fd12963a1449645d797c62bf44a78ba8868f023c1a385bd8b7a2ad21a3c26f09c2260447e894b068e257a2dec93d08db37c457e44159a7e383a1a3c24d02c63d02153c4451ce10146047805114e229ac044820d14a6297427081f5082a38b411881b711ba03e402785d70c3a0a9c1b5834704ba29521a3c105068e1e5220ac18902021a84200c0f901e62362028c08f011201445cc840112da300401981f31b4e00846ac8c730bca179c3098673141a01245e780f104ba38b4569440197de260c4ae405180a210045c98be903ea06dc4ab8bbb006600846ac825d0bce38b43398829009110065c98be9039630fa028c415080211b402884d1836e124e254892c88db24f407c8021014e058c2868afc882b100420a81cb00a2257a20ac401020a083449e8bf103ee136c22d879488032dfc48f805181f23d9c0288d58856f09bc0f98d5906d609144434045942618a43b88045130d0a1e22684df1dcd09d612f857109523c3423284a7106611b42a5830b050d0116022898b095209d446989eb006609c403685e50bce17e430986731db6267c60a8ba7136a058c18b8127092509d625488cf006627cc4f3806d0bca179c30986731b4a3b6c002899b043e2e9c5018317136509ce2de88c4808b01144c341fd889a1002022c98b0312011404b40718afa058421b4045942201144c58189098e07f408b8071142a26cc6f581ff824e280a08bc033107e322c7368a1480e3200c0ff8dd6808b01141c8804510c2131c0fe8273022e00cc50b8a1913ce136c13884d100da15f42f384370ce605846a48005048201c2139c98b008a07f401984c7107e322c330806d02c221541348271086e10d41f183df13ce080e67e825903c2348c2ad83610ade3b5c20c874d082a3f420fec98b119d045e0178cfd04b212cc4c284b1040607f424e811704ea3d7c0f081eb86461e7421b411781f60bd2022c1891316025c5088045141e03b61c28a14808b09cc4c58b8d0312131c06e8045141e0b3c2e788cf1a92279c00282711c1617943098241043103765c68991107d01160dd825919fa08140178da91a1e03b40228463019a0b4415b8d2301ba0efc052828d1dba07ac08b483f8b9e233c715899a84e7262c1d040dd81ba040a08bc4b319fa20fc08b84371aa6161c75b8ed704e503b60dd84b30c4203b46a08ead09ee15d420c4995812627da267c26f193a37cc26742bb8376343c15d81d8930b096456c47718c52262c4c38985132a277c3b889970722289a4cbc8d3004207dc01984a913d609c44eb477193be287c25489eb1c1617943098771182926564678985006612a44ed80211b4a173c645898d80da09c44f3494f824e253a4c2c987132a2612380cb230e012616508898d130a233c07c80211e8e28524c2c98513b926364c689958722284446789db004203e40828189014e05840b18a191cb6285c4d984db1a02040437b498d94222e344ed898d13230b3c507498d8b9e3c5c467498b81260e744c48986839707d42708249039600044db498993120e4c50741cb83ea09bc2708249039526264fb8d35142d26161c289e0930700cc6ac80f9004207cc6c245e38bc6077a480c317120201ba4c0cd5901f23d8a028c0510bcd23363758ccd1c1518a60b8862916ad1dd67bb89588c53023450981718eea05c41c886289197106c681841c91832d84271826f121e2d845a68d591f623ef456f4629938e18a44608a4a9193106c20e851b0af62312460cb55118223241118ae511962d6417d8b5291972d146bf8b48919311545a18b53149e2d72460c08910972d0c549873f121d18a604789c682e302340b842a386da138c1514171930e1dd43148091109605c404a80af142a23041c88a0f05f62842460c9fb11820e444fc48c19b1235fc31d8fd90bda37ea0b8c7750c52054c2638d19083a0efc4608e25072223146a082ed02e20a0c21b48c59bce10d2460c09513ee23144608a0e918b0e443ba48c1949e2862425c8d3012a232c5a0884b02a6052468c88c5077e3f2c4648a99193a17943098349119918a60488991131626044608629131a35a44c146298c52260e1c889888c5303d400f80351aaa17442e785d30c6639141e784351c8e06a44c1841b076218a44c24991812a233c4c88a11072226546ac873f0bce267431a89a2932b27e44cb8d6913f9264604a899113f626541c88a1e932b35642f386350bca184c5278e4514520f3c2548e47140e27ac1a489b4932302544d384a90722052c5a58d590e7e17944cc89951e5e26424d3c09507222d2c39f899d149e269a5a5c03313f2265c1678e4c9683235417d8a998722234217dc2fb1939293e26e826f006e327426885e70afa18d45d78432934b) (q (ReplayFast.packedGroup 6 0x12a4496814b1ac2357a139c0670d6a0e9447880670d6a220c13782890122131c3c480331ab2179c31a83a7189222cc1c8873f19d230cc56583830eea054c1e783f507ee0a0420e843304e61f9a478c0670d6a0e9447880670d6a220c4918d59003a3e6c2f28c470bb6184c2548c1b17823cfc71c8b13062629fa491c8f100ce1ad4441826f01222574428884f12b213844a584a9125a1c6c4758de11a311c6e125802302861c6c02f836d0bb2258c70885711cee23f2478c0670d6a220c048878911df00747cd8e549107335403386b50122220a472c0951f9120f65f88ba917ce20f45f7442b831210aa074c14d01d1238e7928cbc91bf04c475243e58dce0f92469c28913e91996144866481f70bb407d474f99ea1d3a0dece930379081e1038e3e91070e942638095127a2fac4418ab50292054c3ba8afd083a0a042a98ba9074e2fc4712856d17c637a418b81310e59220e263824711a6154a43fcc471a6a30b2417cc571a6a30ca3bac153066d1ad61f580450d6a02444678d590e7e17944cd8613029226cc1d18a190952279c1a48a028e6b00747cd45f587d60fbc6ed80d483bb19c420c41d983b235ec0ee417189a205c47d185f48c6f0b3c5a945f5938e13460b884d10bea0e9404886368beb276c04885f488f320bc23c87e48c6f1dd45ca45f59eee233a268c09502e23eb217dc3a314010ade1d283a71891091e07a8ce883970fac02283a3143105c615b81cb048e05c417d8047012d0bee15b81cb048e0e744874171848e0fac20981710c6e024c487824788fa02bc1f5841302e2025412384d107220bec7bb8b0911b10bee00e8b7f110621fc5c882fb00962e5c79f8b8889a30fac2098171012a091c2fa83eb082605c47bb8fc8866f106c1df8fca848f024419b891f02a602441c8893d12aa38944b184e3048e09bc411836d12950cde048878883970fac209817103960cdc5ad84d1003a1cd45a144d185922ce42688b430e1334d41c98b52866f0fac2098171066e148c59c8b090ec1148e049890e83970fac2098171012a072c00e85230e122c2439a88d989522ea2384c01d0e6a2dfa291c5f51f92091c6d3880b18ad072e0e585230122134649e84d112b9148e048891e8397148c048893d0e12072c4af45238122148a42ac01d014d14760b08d011f750f9665a854501a50ade28e8855056e23ac5518f7715690ade1f5841302e2215415b80f507ca2c244198ba911a70e9c2548bf087cb1cfc5bf42b787d6104c0b888550a3a0adc48f893d07ca221e1c8895487cb32742f285db07ca252a42ac51d012a0fac2098171121e18de59c8b090b8f2cf425482c88a3b0e7415bc3eb082605c428e82b70b8e2e6431b8ab91eee23ba31bc63701ea2c244198bad095203d44198c0e8c6f25144a883a712fa050c31b879d895224d22e3c2b70a3a0fac20981710b8e1e74475801d0e6a2a8458484a915551e7652d801d0e6a0e9c55d47359ece326a2e3c51d056e0fac20981710e6a171c01980f51376355467485d104e2176c3ce83e517c51e762548b768b8f0fac20981710a3a0adc39a85c712963dc41f285e10c3a24f413784e11e65171e48d890904de138448e871b06d20db449485710b8d1cd639a89bb1f911cd60118523074e251c13784e103ea091c15086191fd22f9215bc2b70e5f025454942b7856e02545ad42b78a3a0adc1f5841302e21cac0198ca30ba2176c1f2809516991cae04a890e87cb00941f24709874e25f22fac3a71735148e1d389248a3b024c28e809116b62d0c0db81cb167a12a45ae45219ff6179228ec09116710cde1f5841302e20b261d38b5c856f025459c40b38c5201140c48401011202cc0a88709011e2e4c0a884c70a3a0adc13782c903e6356441985eb01e2187455f829f86d6091414f42c9856e06244a682c911d90ade0c4810110622adc2fa8c14816702240598b9302163ddc19b410b811e2fa2059c0b3011e042c4768abf056e2ada085c10b0a4203c44194521821609bc263894d11fe0dac1228163068e2d3c14084dd095225ba085c94115fe30547208d1a81672bc4552892302c637bc078809b024617942f485d30bf2341c059810b033e0ca45c542c982720b241b587350a421caa200c629008a0624044852302a21004384c2230b0337546fe8cfd0b011006047818902021c2420080f910661cbc55a4401811e1c240c4810102a21474475840112951cbe0a8851d08022f8a384c91f16fe1cfc55145218a420d5e1ab8fc08a4702242918709004203e4419872f011e2bf2397c0f902c6029a384c0890e12148c397833784de38b411888fd1296058c1b58337169e39bc26e895e8e5f023c49e4523811e247c07c85228e13023c384872f01f21e74419c021006607cc6c3479d88da2ad2397c94b0e5e03cc49e8795882a23f2397c8e711be09140b1872f066e12a447247098e12148e5bf8b89082a2bba28ec2d70a3a148c7444771827237aa397c36b04de058c20a8b4f01f203cc26e88f08e1303e407988e2880303cc2fa43478312058c09387091d061cba028c051068e29ac1a38a71068e023c0448a5d09c210046ce815109521e52200ca5d09c2100453984e1098e1dc45d3879594c6295c7508a428ee328ec2a988dd10561f1a200c1891a2a055c200877114e6093453147719a2a096c0ab81010d65) (ReplayFast.packedGroup 6 0x55c7168d1504622e9c64a83f7082a2ec212cc23d00da35642f386731b4a00142f48d070bd618742f286130e7e09bc10180f9008e010c1f584490be218c412c8101159613743764259983a0fdc6cb814d04d108f612c806d8406013c01283eb00ce08f45f584010a460fac11e804f00ce00945f58401040600cc2638ab508da35540a885cf1a2a322c2a9806c8a47055c7168d1504622e9c2eb423d847a080a268cffd02ae305c20a8b0e88cb3ff458143fb9ab217a468380f91066013c0358b950c622e221fbcb0310722c52139cc491072305a134cd151761096607c8833009e2e6c0358ef4847b009407c804700860fac209844904b22bf45f181410eaa05847148101079237d43704203808e052e0128043016f019c04b406b87d6019c2098400809f011c012804300ce016c04b402580860fac049823d020209cc23e820300d6009402780b700ce23ac0798269125a09c41d3895f04be052c1fb89630b4214d426f86fe87ef097c475813700463c3470f84650af610d40b0806f0bca176c02f823f1295052e12f84c707d609d459185a1029508f6101809300d6013c05b823d125a252c5d383b9847e0a8e4a788fc84e7080c03580250126013c05b84c704d225741c88955125a00dc1c28e0b074e256c2f3895f0c6a097c2308f6507063c341e788c484d3024c035804f047b12a43c44203809e024c7c8806b809e02dc07c806b014f09c4674406b80d602dc07c804f003a029c0b18af50406013c05b80f900d608f400e80a702c236942e786331e163d1c0128f2d074e2efc21d8437086a2ee45e183df0ab2097c1dc8d90847b03e400e8bc11b4a3d1c2e78bbf059e0e445dc420380d63e94027406b809e0fdc012804f016e03e41518ce904d212a400e8da50b9e18cc7858f39014e058411e806b0376016c02184c707d634041d38273186610dc21a83e307be080a1fbc3a707f50a8e035804f074e0fda035c0b701f2013c254806b074e2c540b1885480d7009411e84a9009e06ec00e80b700b6010c03582730722369479a8c3284e7019c4018c510cd237aa012c04f016e0a8c0128b7904e62c246b68b891f3e1792139c01d04e62ec21fdc0b701f2013c00e80a702c612a458a43f78952315a163cdeb189d0a8e0278025016e01ac254801d17363074128827385ee0fdc2ee423d895201ac407804e840b112412c4025804a08120dac44907d60f2408088eb01e61fc2012c04f016e009425481b4843f04dc7044205809e024c7c840258126247c49680251b7e363411e816102c6185447e85e11a0223a402f41cb81260e820dac04f01261e2205bc04f036a072c02180b709522cf46b682710bca184c5a6823f04360e945128b568397013c0da80b7008612a459e804304e2091c54941b58086148a0a3c0d90dd502de0278043059101ae1d3804f811e051c13980f9039600cc021806707d60114209844904b226cc15189db04be27cc03685e50ba6184c027820508c23cdc2548639058e280c42e89e7016e050405f81b507f5013e0e58861028e019c1f5804504e6218c07c844904b226cc15189db006627cc03685e70c6a19cc2f28613142e36946aa804f1e1600144cd81f1141e028c03589e7043e0c4c67583fb81f23c9c3aa42a3828e09cc15181ca87ef19cc6d240b79e9e266c31e80b6854700840198da50b9e322c254898c84e7023c02189c68397023c0e54259825232c20e5c067039501ae01782590376343c67786ef00d5051e049808f119d010e02183a5028d052e4ae89631aae256a0a3c14b012a09cc0468147095227dc6ac89e70bce18d46c48a0f140608d44058391142d051e0468147142909ce0468091119d010e0c4806707d618a40a584c7012209cc1fb80951b9a010c1518959193e179c31a8d890ee90a8e033814b098e37340a983911c4a0fec2688c9f0bd6179c30e86351b12304c61b824b054513464a5895512c6092c1b684e310450fee49e8be7193e33346c4404387d60624033862901220fdc04a827300861ad45f54043898e019c0a5818900b613446e681530d9e007464f85e70c6a362438d8f9b116230c4712804318b60fec589471b82a6131c033814b031213446e6889117ce38940218bf507f62bf2367c153098e019c0a5818900b613446e6885112ba24f47128d3512c625541fd86ce87ef09cc048818900ce0fac314814b028e131c622895b02a6389462a809517da37346ac84e30bd618744e68c1884e702440c4806707d618a413980950e360fda3bac39118591c6e033814b098e37341c8871b0a42327c2f285e70bb618d46c4881f18261cd612583c68a4323ac4aa894b0046327412585208e3724f455a8d6917cd0fde2638067029606241f58629012202546e683f70d6a12a438d801d1f36091c564471b925a23ac4ae84e10e36252a35ac9590e6a311a1fbc93d048e2ad2139c091028e256c56380950e7e2fb20a5c08d0295076e126880a829702440a3814b1432257c628809517e223bc6ac85e70c6a36241c88c3282970e8c0a54171898e37b20a5c18900ce0fac1d38628828f02340a34149874618a20a3c0670d6a0e94478827307220624033817108c21ad4441809107d60fdc6ac801d19361cfc2f281f10bb636f425483eb11360f1c0a3814b02922b120a3c121028e3ee420d81db1bc10fde4ac89551296))) (q (ReplayFast.packedGroup 6 0x86400580f3076604ec0d3800103ce0fac1e48089095e04045e1868500c63f1435642198002079c62441a78002079c4f140018002079c079800b07d60f24163808902020864224813b07661a1403186e30d5a0a6c25d81a6843303cc4ac801f043230b40ef85cf191612bc6b78bbc8433256410c844d0722313462384e703f21b8c6cc86a107f20c3c37f42198dda0e442738c468003079c10c8c490002314211ecd5f17b108660f3800b071608f4079846d188a112409d83b304323062236c0011bd604e460b438b81120b1e0f38efe84fb332c13e811e84870e9c23641e780160fac12181e709a212bc4af8bc31be22a5c58a81b51735079e12183eb0202134416384af01e6002c036838b0722079c291c0670b7a0a2411c826b0a9a148a2dec4d719ba10da291c41b0a8e334421a843319b2162426b837b0d7a19f40cd86b8871703cc12184d107d60404163806d095e002c03081e795ea37c4496406199fa04041448067047209ac29180ad0a8e153426b843700c20e8466c80eb06c60e2c0f3454d80c61a922a3c41b168e1072291c21308663d5426b86c0858f002c0798067058e06043a484e50cee04e40918b0289cb018c13b85470d1d0b1e25782c7072213945df892d1ad22ee2272c4e50272252c60c8d691825139607984e5003e37ac61785e31add13964ad883b12a90b1e257815101e60b1c5df8bc1088a139c37642c781e609ac1638139183608e427387c712950b1e34584e7058e2572268c24303f911b64f4838513d9090e0448243001612bc50c866917860e4c6af8c32882b349c21b424381120e740058243072635c425782890e8a00dc21c8f55074e279c6ec8a1c84870e4c6b883851ce908661b58567034d07f6005804f851202da005c02500162fcc121800b009e07f410c841500da16f220ac88f1fa901b625783eb02a201b210cc04f048608640338223001607f45f1893d17da320c57e4277888a059c3494219801607f45f1893d17da1dc455a41fd8112013e005804f13ed002e047800b009e071e0128a1a829f053c20a4117842633dc075817f122609da005c08f0126013c50c800b0486013c4678033095e279c5d389b301bb1cdc501400b809e286402783eb0202090c00580dc81db03cc07c88c281bb233c4cd8df11365002e06e8a0f072203b42578cfd10c2233c4cd89e7142e280c120803301f23b6c41f85d10baa32a42e9864500160ec40e384191d56287422684e50dd9002e07c837703fa002c50e8db1043103b608b88ce81bb0dfc06e80ec848711b45f5824308db023c236804f143111b602783a3134111960a68415895e3832027c3a717e2024c027440182c6344a027c04f02c60e9c689895e84b308fc1e3404f856e0e9c02d8025116622d462e8b1512be00742578da50ba2176c027866904820f1a027cf831e85010e1f58a9d01e623ca012c043004a013c12c890f073a1c245ad43fb96ba2d4c2678b5a84d302244874203874a271a0dac1511a2a01b640988ca80d7055c68a80a31ca22f82012c04f07d6019c035802500b6080c036826901e606d420984011b3a02240a88795129506d6021804f00d6009404481b512b1080e0128089009e0094036820307d6019c028895f129618044434269811223aa101c06d004a01ac02780430406022407983eb0792257c080895909ba0ecc371423d92b200044ad420380d63eda036c203004b009402184c700ce09a4036826f07f603cc04b84a905020e741c9823d1862138402b86c0847b09a403383eb0086009411e804500da0fec09b8097073a12a469a8fae87f701b4035804f11d60e745648d3507262b0211ec26900d6009426383eb00ce104c22483c9047a09bc1fd83b309520a043ef43fb80d61f22000c3b3027603cc6fc800101e636ea0dbc14d0146390c6e8414b92ca24840db892e80d7052c02d806b009e0fac033841501120fec4ac441580d6052c12c826f009e1124044894b09520dac71b8ec911f9052e035825904de009426383eb00ce1054022846509520a040a5887f08da134469a8bc11abe04f460d44d199fa22647f38c3107d630dc1b8844d0a6a1f5c2a687e688db0964232846d1a6a32746cf8c4e88db096420a814b00ce0fac022846d185d052e1c9814a88db11140b386470bd2341c3268ae91ce6304a232c39d02951056012841508ca0e944c44465873a1052216c167085a191a20ac04f1f1d0fee78e840080d7013c1348d5b04d2096402783a300d6022426e826f12b2252c0ab8d3d1a2a185c70c892c80d70e8c134805b009e01ac17dc08912b109a612c804f07d609a417d895f073a0e4c41742fb80ce0e9c02242698746190212cc06d0407013c0128147811224f2036c025009e131c033806d127a37341ce8bef028e080a11ec0251f6501b601283eb00ce01b47e4804484070e4c5f3406d804a0e9417d404f808e0094021806d1096080c021806d004a2d0c6ac85e50c26013c4e3823d1b3a053466f8760847b010c036802516863ddc59c4203808601b4027806707d618a41d18b5c80db03e4101806d1ab21cfc2f48d07047a09646ce826104d213445628151157a1054542426981f217c43188465157909661fd806c847b01b46ac85e70ce6369400285eb0c3a1794309873f04de080c07c823d04b209a456584dd1a7a2af2134c26f04e6) (q (ReplayFast.packedGroup 6 0x2c08c802507d6014c0448101009e08f413e8acc809f0094005800100a60464044804307d604040338e2505f20604027867701ae113434940538016000401283eb00a60be40f4811907d60004005805305f21174012812b020208f611e8acc82570fac000800b0232014c17c802500ce2b34079812b012630242fb8b00847b03cc11e42f99c4a2322029c1190016000401280670302013c17c8e25004a013c0298c6106761134388433b8052331217cc3eb08ba0f24387816b15990b1e03387488143064433b80a10e190a9e11a8f488233046400081b70232002c000802507d6019c153810100860b1c1e484a9011e0a04566855302d61aea163c0010a1a0462153c0890231061e17482e5030e3cb208cc00b004a0b1c000811909522e9a13bc4a91bc238ca08cc0250016046400081c712c22b3479d8c1f0066069611f8f088233002c17c81190002002c01283eb09522e9c1ce839303962b34012813917e6286c5e28d5f1869046600583fe80af023c5f5400b89460006012800100163bac153400b80ae00040058289004a0fac19d8119034a0ffc1b582770056055c7168ed504620cdc0338281162e154c1a3432f8512019c140836b120a24e4135834684ef000408c83ff004a09dc09c8fbe84ef002c000833b02320ffc1b58025008609dc1978a8d02c634fc6f7432f8016000419d811907fe009413b87a9162d09de0128960834b046419d80570002002c144802507d6019c0c0804f06aa0dac13b8157065e03e40d2838b16610cbe0128905070a25e213bc3550016000408c832f004a013c03381810676015c1f580430202139413b8a890ced046619d80570002002c01283eb02a2046420e88cb08d2010c08083ff06d613443418139159913462df8547086511a60a8858087ff009460f41198676015c000800b051200941f580670446010c080835506d6046409c8add034a23ca08cc15107d61a0c6a1811917c21a243438e5307eb0fcc3464355804a000460f433b8112015a0d2c0f9088a059c7368db503490cbe0128c1d166a0e1463f4053804a014c4d4430f804a3bb450d42f9804a0b1e7c981c6854f0094625427d8276048c595423d87d60f240b5868482570a24095815b012e0fac1e4816b0cdd07a62248c4a82d70ecc62540d795c2048c59b40a181de067410c40578002009462e83a70002071a029c025005203cc4de82a71465013e0b18167166100a609b812313790006005828900ce0004027802900a612ec14483790b0627641aa8d0d06ea0b7c17f830b0b8a015c256846880af0a2406b80a111a6099c19e4053829e12ea014c00b000205ac03383eb0512013c02380530052119402b84ad0aee34e407c827d089a10ac11e81e884fb002c000816b00ce0fac144804f008e014c014846500ae12b42bb8d3901f2308411e8449189908f640a86d51cc6351c400832f067603143a541e989d23072029c053012d05ae027800100160a24033802908ca12ec0148089009e0004232800b05120fac0298d3900ae23ec163874b00c61ef42158963051e13a40b5890280af055c4654053805615e40ab8ed51fa900a60058067047a002c1448067012e013c000800b0512019c01483790b060e7402981e9095e0d547fc805709560dd416f81c083d33a0c21b4057804e028c2578ff903d210dc0dc8ccb09b100a617c804f0002002c14483eb00ce15e469c802911a6099c02b87c1061e2d9c01380a3073a1b9c2a280d4805315e4014815d135a12bc104c2890cca3472014c28907d6028c257866504ca015c3e085a11b36082401487bf0ef609f4670405780ae1aac1ff87bc85f3013c000800b05120fac033814f073a12bc332826509760be469c83f489770de4236ce8319ed0fd625783eb00ce1ef422685bd0f4209ac5e382f985f233dc74a856f1f090c3e0ae89ad0e450b1e226844912ed08f614481fd8726025a027c00b047a30640fe804f008e0004144806718a20fd418784af058d0c3e015830e87eb013c11e8c51001630640fe800100ce0fd4257839104850fd6015804705120c3a1c5c1270e1a34bc33b42c796222efc6488c2e84872c446278bbf09ce26e211ec04f01f2002c22281671cda179c2f486730c6a341c6c481a506d635446098391183507f6027804703f9013e027808912b6013c044895f02ce111402780890002002c033894b07461b944ac822311f9013e11e800b009e002c144826711a60e2c1c98c510002019c1638c49029e0604121438b9dfe002c144826711a60004033814f030239d4121c44502ce1d9a11ec2431ab6090c11e895e858f1ac4511423d895e0e4c60e800b0512199413282c71892050451186b1047a28c2163c001174e019c0c0800b183a0dac14483eb058e058c3b180571a5a1a3c3b383e907ea1d92121c001005e002c144806704860224257830f071608e4151438b91ee24cc495838582c61fda151c2a312950c3e0a680e90c9d090e005804f061e0e4c2578242861f3bfc000814f073a019c0c0800b051208541328239104a058c3b4876709ce11142cf42c7965e0e1458e42198d261dcc0cb871083cf08e43fd400180022b2c77b80011596079c268800b07d612bc5568089020223ac07c806d00c20e4429141e789a200040058ac7088a059c04488eb01f239b42f48d07034a069e1b58abc8003) (ReplayFast.packedGroup 6 0x2f8c044893d00661cdc2578ba880cb0094033802b029a03a4032440181ba0ffe0338cda81bb023c4e38a19095e279c1ff89b30126233c01980dc87ff00940478a19029e3bf21f2c163087219d45438bf487b711b42bc438b8aee0de45fa836f1a890e16135890086ab011c1e181571c5a36745738e61041a0dbc1aa8b830e323c643ad435582ce1c347658772840b0e945624187871e2d4a012c4a3004904661c7895480a711043074025800200940298c3f159608141878119030e28640008c3f059e173c04a839917e2353462b4119800230fc0c38a19116a22cc6288c87162a046440741878002061c61f430f871e30ca102c0531596000461f8025011a061e5ae818718a20e3c13e8c32830f007c7b0405380a620b4012805300022b0c0478ab507322b240fc84e70066061a029c3a70002014c10282f9811a2842102c053011a0094029809513ee0e642578a170cce279c05bc4e70a6d014e01280b7008e0004187805316aa04045f4882905f230f40fc84e7095e08145dd42f980022fa45aa82f9188613a466b42f980020e4421c8c2a80a70c3c01280b705f20e3c0298f0104fa3df2029c39919fa12bc47183551be22d6c5a1805316790d565898afd15ea07e42738204861f0004187833b811e2842187c08f05f302dc01289c7071e283c13ec2cf0b9e3b6a05bc0b7105a02dc1878ac9004a00cc0478ab503f2139c0c3c1e7095e2ab205bc001016e0cec05b8187011a39d20c3c3a7016e023477f80b7004a02344318861023226cc3b58a02816f009400f800105f20e9c012830f06aa02dc5f68c4f03f2139c102827c816f00941aa80b7030e007c1c24187804a0c3c00f81871ec205ac5ad4187803e019c0c38cbd1ec221f205bc047016d0d561aa808f14290e167b08f0086ab007c0478f61138d0c3e000830f07322b0a187c001061e0e6419dc08d1dc90cbe6228e6d16ad0c3e012801f00020e6417ccb551ec230ea06bccfd07b6238c06b425581e2059c7368db51d7d046673b8e310aaa0952012c11912be3bc408c895f1df60464000895711d600944aa884f10a232f447e87470553023448742558956189208cc00102320e6c61f41c781223e0208cc3a700020e6c7e14025804a0e4c3c4406d8002395a012c02500020e3c4ab402580020e3c7e1400b92ae00060e3800b05f2095408c8001004a019c6258dcd17e601b4254815305022f141878e25162e0aa41c88c351dd2307a154cc6107d60aa462c406d80da007408c8025159a307c12581430f9a017c62c85d90722322c6478c34861f054c0518ca085f304640008025011a286a154c3e509d614d43f441c7800202341d28119038d01b608c802500da258212ac255061e0466251811884d324ec483811312f5091e58c8bc7048e308208cc11904ab0234000423d862e08f431586e8848f159c18b87b700c61d0a11ec26b1c21081611c8f8c8233081411e880f00da08f44af800b17e222cc102800104aa0fac03384af0e8a2f0c135826905520e442558c330f2e357c12381211596046420d42a980662fc462b8f5515d509a61348cf7035215aa134c4af19fa33dc1098d9903520f7c665854705ce182a12ac20504aa002c13483a718a109f62578bbe84d30e9c5f88c331c9618ec2f684af1ade2f0a12ac2050002024404a8391047a257c5f88c5703f20074801826b095e2f0a11ec3a7040b28640058205047a283c0338f4d13ee12bc4f38745087228742748915104108f677f8a15141e392c31d85ed047a0e7446789a50e3e3acc330423d80020fac04883a0840b002c4fb8a19000202444678391142e07e427384af13ce1d147c641e9841a1e3208cc3bf0a5e107207dc4f708d501b6048800080170254000c0250002002c5af4053806607e413584e70dbe0a8430b861b191619cc7ae804c8017128c0008b5d00163c02021c91701ea2a7a005c02500022d7c00583eb0086014c030c15700563f540448ed480a7010c00584af09460004029808f00c20e445a1806d15ca03ec54d8a95151e324454840fb806600046aa86370b9d01b61f5800b0086128c029800102a206d42a38caf086a05848008a9280c3000454983eb0016010c2518053011e00040238b4300da12bc07a8b5d00c22cf206bccfd086610d42c484d501f605fa021c0d7001600040338b5916b60464111839100862b9208cc0530002035c5ad8b59152635a41c88b5281af002c000806700a6035c08c81571c5a088c11884a30066019c5a181f90e922d7427387a50ff200841358b391a2a2cf208cc0d700a6000408c416b80ce1d245498f57168504662578a9316862cf400f81f91361035e047800a80a7002c000826880170094000800b16bd013e1548d7c808735fc5a9400b8946000416489c70003002c08c80530002013c0128961189603e410240018086000422a81190016014c0128b17143610044b040538112009400580010232024c2548a1b17e6201c5e28d5f072630d2021c1190016035c0218025009e2b34012816b1fea09544ba404f804a2c5a021c00b004a2b3401281190016014c06b804f000212a4047827d07d6040402181e900ce08f41d8825484fb25244a98939046a0cba11ec2811c3e0de41b785530d7107a6033828116022be4585826b025708d42a640d78112014e08c8159009d00a60148cc6809f))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad42008b9f1102192a200c3c3005e12a475e8d3b178d0ce66098b531d5212a45dc42c7812a090c19c85d91916198408382c686733064098801d074e017c628823f09522efa198c1070486029c033809503022b1c083805b02b2029c55e871f0bca17e40b4801d0262013c087833906620cac389870b19761c321edcf0b070f0e3c616437384a204c41e342438486046402542438f120dcc2f285f90486012c4ad8387121e3e447a288fd12963aa4249438792b60dcc2f386350bd6197c025820b012a24f41cc826f006e0dfc263895d08de13841c384d3084a11e21b9c037041632744ad893d1b5a1caa121c0a711d5012e005806d0416090c23e83bb0002228444e83db17d20dcc2548c15012a2eec200823f00960bda1edcd590bca184c00084a9177608dc1d2865518720c4c6eb8c1506922c32121c20b000230f41218be908aa202a121c20b00660f6c254824287b7000410583731726131c03382751b650dce0008b0906e50eee053821f80022b0a105c001004a3104012820b074e10e2105c0e9004a0e941058c4b18a62f147a28b170e3e05a42f285f911be307a105c0a7159903a60128960814f082c053800112ae0094000806d18820dcc074827107b5029e1c980a6833b1f8435f819d0fb1082e1c780a681d3029c1058001071e2d52053c0e9014e0eea074c0a70416087c5ad80e9119a029c10585c6843f029c1058399043d10061cc8b548777082c1c2c02516bd087e0008b5481d3029c1058b52814f03a401280a7043e0e140498960870b00941c288b70002310401b813701e209f46298d770c3e0e9c118844718ba34ec630421f81d2024c053821f006e0004200895711fa21444278f9108ba256c1dd83ff0f110eee1dd8daa88bb213c00089571aee188c1d3823112c634ec4af444b8732311a200c0a71bee008c0008edb1ec2173c1678c4f073230ea053c02501d230d4049895501e210040538bb888030e9c2548c3281d30094200844b000203a461581370046000464e85e50bb6017c22ac24b1829112e2008137186a357c1d38bc5087312a462e440180022fa4074c20b01d10ffe2b48d9287cb14a429543db81e233a21c5c46f199d0e160128f9286772fbc7858be685f333f445f42a390160e6460d4253800230fa123cbab0952300a105c20b048e00041d38c57073230fa105c2470416094c1d389bb0543009462e425391ca091e129824707320e3c04a80250416019c15089bb17ce1bac31d85ed1b9a327a150c20b115e22ac5f78f770096306c0a1873484a702541238399071e00941058023186a31645f98cff0b9e322c6b78f3a848f000412380251881091e2548247072202540008bbb17d230ac6af81431829091e1058001012a30f44dd8be8848700045dd8c3d1876310c13884df0f95082e048820a847b00046204223804a254a105c0af000200944ab8961012a24f41c7852083cf13843c8400984960bda002c1f900120014794400984da13840fc82a11e52186c0048ce2829b19cc2f98e0080cb00046368e6d16c9014e0b380531cd9016612687fe804b128c02c8001187e3b9402c8001011e02245f489570066009461e84e703f2079c2578bba804b0e44257814d004a019402c800118562c345dd809517d215446af40258002009402c814f1b660536032800100b20be2032c065029903760008db280cb0e9c1058059000201942518b6a80cb019406e8059004a0184111823d095e0164000824318c62c6c5e48c2302c604a41c2424380b20004121824702c6329c09485b10cea112c2f3863504a60c5c21c8bd284a73924610424780b20004586424380022c845e68fdd184908f6047805900022fdc28f8aff02520f9460a422384160164012800109461194514420b80b200045aa8067004a016403280dd08ca018404784b7000212ec2bc8f87000230e45868c15160e310a032c065029b016400084a3187d045e0008a1080cb0374032805900023be402c80250002019c0ab8223011206045268b5518762fa45868957022e2eec68a8c1517260dac09381f30e1a082c38241178002044c60a40dd80020164508406580020cec02cc38f0946019472c802500b201946e980dc80b3016403280e980b60ffa02cc09500ca0adc0748399004a019c0a7811700ca00941e18419095a15d41d3805881d3019415b8065004a019c049814f0e923bbc02d8ca50bca12bc2ed8241074e257c39e83c681bb203c1d3806480d3094c3d5406580d2019404684a3143101a60128065011a374c77e40658946009406e80650802119470a8069095e2d0c5ae8b4d049a2744572806707b62cf411e8b6080d3037420080890732009470a846500d22fc458a895f1892315c1c78163025207e461985cd016f000c3d2406980ca03742008069095e009470a806708ca274441583db0aba15dc1bc836f0ea23a3c2b0824680d303740328401004a38545f18beb0ace0e2c1c7843917cd019606e840100ca01a45ac8b4315ca2d3408984af167901a603380650e920094015806918a22fc458a8c1d0112049c33a865306d6257c7578c4907e203bc1e1815719f101a603280e900d212bc03383a31b1501a603280e900ce1d240128e2d0732022411884af00d2090c60c406980d224b45d88bc11cda0dac27381f91c3617aa034c2a300d202dc3fe40e995fa) (q (ReplayFast.packedGroup 6 0x58c11d827d030d058e0128acc816f00cc0c38163016e326211dc025030e2b347ff8c52841704a41c78025186904ee3108559086504ae01282a312c104a60278259011e061c09d812900020e8c151812b180625046f785e50bf2305476784a9175504ae09d818702c604a409580011c1e17942fc820b04763b3c197818704760dac12c813b041609bc08384c700ce091475d83468477000409582a3129a3ddc5c5420b85460e8c000896f0672307209dc20b00020cac57f826b04b206dc195820b030e062400082a3128220c40c3800104160cac55b813b02562e0413584c7031209640338047020212a41408bab04e219f42a6823b182909ae1d182528417082c095826b0672000460e8da717150ce66ac85eb0c3a09bc0c3812b00020e8c5d1833183e60a7a135c20b000209aa105c20b04b2000419884a9011224c2198c20b066209bc0c382590002356441981f30bd603c430e829f160a000455f8e4317650cc60958001065f12a45bd420b825600041058d590bca184c5068b9284d70a8c7c5420b84b200040448956825700040958b0d04b2023c0008be90746000461f820b030e09ac0b18e0f0bca17e41a880011ac909ae12c80250256023c0008067180a2c9c614832f04c2129c254832505022f4411a826b1ac50cbe0008025074631d2163c4ff0ab21052095c3a304b2023c0c381890002019c0128c15009e2fa461f826f1b3a06dc254808915862eec140810112ae03c40954187830e09640008fc6830f09640468187058d0cae0478258830f0a8c487839916b60e146ac85e70c6a3c2c0c342c784b2023c5a142b789c61842156c8c116850a8e04482598746045a123ca1b08de285a08bc1170096286206ec04b07320e6c1c780dd145d090e025838f141e233c6ac85e70c6a3c2c107423d809627da10dc04b1435045e0258117004a286a0fdc0251455045e02580011422045c0258399071e283c02588cd142d05a6025838f02d207ec73685e70c6a086c7858a0e8437012c107c399142d081602589c683f7012c04a89c682d3012c04988ce822f12a402589e6821f012c08b40dd80962e3446a8a210d863c2a06cc0d91e15029e0588a1c80bb09ac64785e70c6a00dc11a836b1e923fbc411404b874a017410d80dd014e05a41cc810f0096374c5de8c47046e202a02ec0dd014e0e9402580951ba62faa025c24301ba029c102805d00960e6408784c700ce3d641c7823d19720f0c76883bd094e188425f84c3094a0ffc205840908e60afc16d82e7115a120c0fd820e847b03741c7821b0732043c5de823d188d090e10d80dd014e0e640878f45177a311c1c7823d919a30b210dc4a90409029e10280dd0732043c053838f15822b2446684a9155905a6053805d11d601747c880dd040a01742548dd31e8a24b44a583b9121d037606e820500ba012c08780a7000212a467e816911da214c498827704e2253447f8d61047e0c5c708821b0bb218542f5823d012a0874488423d80ba00044a08f5d00bd05a602e804b19fa081425484b7014e000400e81690bca176c11e8243155e091c445827717663cfc57b4243847a05a42f28613040a12a4087800107762e9c5868c1506922fa211ec1690bca176c10280a70002025411e8ac3095230545d38a7b04b108f6102820b895200045dd416980ba012c67e8205095212dc08780a7000235b46ac8aaf048e222c13b809502d1081600083a7187e0adc053810f074e2b2c1028b5d07320e3c7f58e55071630ca102cdd3159505a60008af71bde2cfa087c025074e013c053805d00960e9456683bd117222dc62e83ff18950176049805c80db019c423839480bb0e6c027800117d20244000806d16aa01741ce8c3c80bb0004451889f014e2b0c13784e109520e9461c82771b71013e012823c80970e9c025816900ba013c0878b1482d305a402ec05d009e090c02580a7074a03bc1028b1110ee21e4587809516062b9440685910c962c62102c0a70096013c02e83a501de090c1028ac7158a2af439780a710e639b409e85e50b22176c56782f7046234ea102c0a70096013c02e83a501de090c7a2809516ae0cbc2f285db182e0bdc11f84a91f4903be57e8ab51e8a2faa02ec20b0096090c02782ad01de3d146ac85e50bb600741d2805d00be092c60b405d874a082c0258243009e0ab40778f4500ba202c22540ef8416012c121804f01de0a8c6ac85eb0cbe17942ed826f014e081455e824b078e0484712898f159d08160538204855b2c0c125880b07322c4a151c3a7162a0e9c0878169874e029c565410f9e8a203a077c04b009e043c1d280ee821f029c56340ef96223d14622404f8486007410580ef1832013c6ac8c8d1e7d013e077804f17d903be0278243003a1c7c2f285db074e03bc60e8f3f17e103be105804b0486013c38f85e50bf2176c0b480ef021e12a444d410f803a3cfc15140ef97c6237c46c404f84860b1c025833101de3ac400e871f0bca176c2fc816902620e9c1b988df009e043c5cd8bc304620c4c01781e107320ab44c240ef84860b1c38f85e70c6a17942fc83a500960cc41058095071e0ce478580ef16ae305c75484a9177903be077816d87322d6a077c71f0bd2193468385e50bf2176c09283c71ed608c407788951a763082077c125078e08c40b683c306e63aa41958eaf01de) (ReplayFast.packedGroup 6 0x12a4140806d01520de454584bf026a09a2054cfd306f22f8c4a888db18422434275836f0fb501b6130808f03aa04a4253808d1fa60de4012839900da308444b84a5025901b6253808f005a09840448129011a36747168a8b095207547e9837901fe12943128419011e0754094802d04c202240128399011a36747168a8b00ce12a47e9837901fe12943128141050215cc283806d0a2e379416a841105be0b741808cd907aa11d42c68193097e02c47dd848318f901b604781d5025200b41308089011a36747168a8b09523f4c1bc80ff094a18942b98507015201b425f80f6815302a41ec406d84c2023c0ea81291fa600942c6802d011a38b4545839902820de403384a9050205fc21b806d19661d240c9406d825210dc04682611b3a0224716802d1516023c01284a903aa3f4c1bc80ff073212942b985070c4a0c940a0816307ae02c425f81d703e201b457d8b1f166e19ac599406d86f201b40b5803306de37c41538ab280db019c140806d16ea1f445ef4163875e1044660873081ff14cc17982e305de13c427d852d05aa03fc1938411082e0bf20a0cfd306f2019c5f1814110e221d47ac876b1125050625284a71fa62fd4096c625025a106409ac6251fa615cc2c5850701620d4c0ee412d897e1062094c08f006e2fac044803712b2046401b8d590bce18d41ed8037089504660128115806e312a06dc0db006e000461c40db9b3a0224130808d005a023c01b804b00ce38b454584a30952040414081190c52045423e846103a23c3420b820706f20dbc0338037009618a400080db15fe25046f88ab681b7019c01b804b0c52000413787d50fba1ae40ce83b501b504660008b6d12e230a456a8b270f52301208ac0370096019c028c0510c51044602280370002019c088811518de31940468b6b004a31d41c88050822b01140478bf1004a0454022802d011e019c60e811904b604a45458399037612c415d8edf1ee608bc2598d46825300dc088838f18d104660128115006e04644b98bd518f608d4405839918f1046608c811102520e3c58e4129808a04440468129004a04540a8862f17c2022c72883b101320e3c4b38ad118d60ddc2778d5882530e3c5b14119820e011401b811917aa2ca4046823516e204d410e4119804a2f7408a8045011e02340838067004a0a045ae836b02323a7c1a34119820e019c1b58347046a24dc3d48ab0822b0224022411182220114047802517e234d462e411198ae04361cc8252808b012c0228a18813f17ac32f84e304de33ea022c03700960004033809f008a07ea04fc0370096284c1cd809f0096233a06ec0250435027e012804b1436012c04f84a901ba0e644328fd300963e5c262825f0219037604f84a90ae203741cc810d8066012c4ff89ef146e282c271836d046a208206ec5710ada15cc012804b013e12a44308399094a025443389ef146e282c3128507139e09c420d835301ba04842c840f787323dcc0eb409f8952012c04f89e6816f0e3c507409f80960e3c4668a0e813b012c4ed8b9b013a023404f409d8946027204fc037172a023c044802500ce385425482810a1a027c5c38b3b124e2aa45c787a915e5027e033809f12362474484891911ea09bc1b58235068d027e5bf8b3915462e243d48aee813b00dc025800100ce2e840598ba480a7111c086403784b2023c094839904b2022408a80b7023234d44ae8119030e045405b812d1a6a32742f38673006e09647158053036e2b22029c119022a02dc0968d3509522c4c09682590232061c08a80b71a6a3ddc5cc8d9d024232742f380370c6a155c238838307ca17942fc80530002326408885b10be2027404f80f707a6190c16c831506322ed208cc12902320e3c6184119823204a41c78c12823309640948089022a02dc0a086171916356408c4141830e04541b582590252022405b84e1025a09bc75182a503f20e3c254892e825b045409483a3073202dc0968d590bce18d40a08f0b18ad05061878128825b356c12c4115825204541c78be6822b0e8c5f88129073202dc5f788cd11b101be26d84cc80a702dc0c3816700a601bc2f4864d088210bc2be8d070bce18d4096817917ea09640448129022a05045f14115871e11040d183690b92150419d893c80a704b412c808903ca014c1d184a9128d014e0c3812d03ca110405b818904b2019c0298f690afa132c1e783a3022a058c7218bf082c704b412c808902c5045621181810229079605b8271025a2ea20bcc12d030e059c05b82bd0ca218245438be2825b061c0b380b71c1e04b42f4864d057a30840c38441016e059c70785e90c9a10bc1378129004a019c0bc828104161f941b4857d053a13241c785c90f0e1f8c2a081e48417061c0c4842300ce059c05b826f088200940bc82810ede350c3eb4179816e061c0b3812d04de1104211818904b2019c0bc876f1a860e8c3eb8c1d04ba1f9414d87a282f3061c22080b702ce383c2f4864d085e15f421683cf025a108c012818904b2019c0bc83a3183a097408a876705360a643b982ab0eb905e61b18e130509058e0c3893d1ffe2ad205bc0b7004a0964095c08f17e502de05b812b030e0094629844102ce39b42f48d0708be307a05bc163041604ac0128259048a07e405b8b1702f23f940108b9c848b04a4012823b873231620b1c20b0256))) (q (ReplayFast.packedGroup 6 0x40058033003e356407885e50bd6179c2e9861d0ce634f402481f1036a0194582809b1985019603380370096013c314806d051209bc01684dd000236e202ec10f009e019c01b804b0c5201b4137802d09ba0a24059800102ae34545d38db8808b0094000809f1882011404e805d1c5a08c404680670a3a027c045803700960004314810d1829017604f809d011a01740458423005a009401b800118e22d9403284dd04de17ac30e8d3d1849027e0128037013e312c045805d1ab217ac30e802d04de027c04e808d096e00dc1398b56813f011404e808d00ba022c14480af084600b401280370002019c0ab8e2d07863d1428e82310b1e060421085e50abe196c04f84dd04de369c05c880b097a113c05482810eda03842878f1b0c7d02a6022809d011a01740458157005a027c6d3802b030a0a2468a84b102c6221410b409f808a0274046805d01163d142c785e70ce600cc012809f1eb62e7204fc09d008a055c7a28d150116009458b8c1f02262f1204ec10f00ba022c023824301b9022e036808b01ba05a411e808b80da017402280af005a009401b808d011e015c0ab8e2d0786147411884210cc2157c2f2865b168603bc5f9839917c62fbc4a784db175212f412d8f4a80db043c000810a80bb01b402e808f028d01b602e804b119e012c4ca405d80ba043c044800b00bb012c02e88cf004a012c50d809107260e7c08b405d811a01747dd803705f60114036808d1c5a0224118890f021a252a036c0250112258202ec045006e3d1417d4045805a000404e8089011e027c0228957127a252c1c789550c020aa2022c09d0152027c02e808f02a200b425b800101d22fa41c78be7008a2fbc1598b7f1a2a20f2022c09d01520174047804501d22f8c0008be901160ec40a8806d084600940468b431cda04e42f281150ba60da41bb8d0501320472074c09f00da007c04e808d1ec200b425b80370096019c314838f07320fea04fc09d011e0224036802517e6258460f80f706d604e408a405d813a022404e808d00ba2b9404f88fd005a009425b8e6d0bd6187458b826f07ed027e02e813515f9017609a805d127a01b404e805d011a03a4137809f121d03a6074805d80da026c04e83f10ed6048c0468b4c808b04d408c809d005a12dc0a083790296108c016802506de01145fa8be30afe158c22388170ce22052022c167005a01740228fa082c72e7c59c804516fd052e04482ac80bb34e402e4141813a022408c806d004a2d7c5f9896104aa318208cc08d013902a604e8119006e02a209ac08f013904b6012803700960004033862918e1046604e808f023200dc5f54119823200b426e864704de17ac30e8d3d006e305a08ac16701e234fc736410d86d6017204ec10f0732027402589f7021a045406e811784de00b402581171392198c4e74117805a1374137804b0c8e17ac30e865f1a7a10fc505846f14090456012804b1436012c086809d13ee024408b812d005a012c26788d7022a02e2096c04b141d045e1cc810e822b009402582468223283c1cc8246821b0e3c087409f813614e204ec095021e0e6403680dd071e024c025809d11ae231c46881670715027600f8f61040901b6025899b00da023c55a406d80da0234549406d834e012c4cd808f011a2ad40168025159a2af4549824d02ce0176016826f1acd00b60128117011e027c0c4809d00da019c086805d111e14340168f590c960442016c10d071e0e6408b806d013a143402e8089011e027c08a802d128a23e43f5893e805b019c08b806d013a143404f8189030204341cc805d011e00b40108355025a2ae47b08c0a825b00b40108115021a0e3c02e8117011e027c0fb8f03076e2fea08ac10d0732017401281170112023c04f802d1292304465b8c0c82233d641a983fe80bb04340888115004a045c044809f00da0e641c7897f12d2088c02e84a9127104a62b88378822b04440868399071e04a408b808900da00b40e181151a6a12a40a54129822e022401681c3042a363c0a54115822e02243ce806c822300b408a8f770221045654b802c822300b40f9802100660434012809f013a01b408b80671eb60edc2e782f902222f6c4468d1f059e2f2a088c4a900d9043601281170112023c04e806d005a070c01b804b0002019c0598c0512e22a5c2548bd0813f044408b802d021a045404f808f1b6d045608b808d022200b408b8b5b0722023c5a98d8f1685044608b806d011a1d82086c117004a03de0468b5e813b027407b803712b103fe044896a81ef009407b811480af00dc02b40f781ee045c016803707320e3c7bb808f180e3c0c5fc40f7822e00b401b80011eee036e0478bfe815302345ab409d8112045a036c253071e01b46ad811680db0094036802d013a2ff463581f304de35642f5861d013e2d8c14f8c1c813b01b404e8bf0813f023408b409d821a0a8401680211d86315a036c08f022d014e01b804b1425011604f8646805b0274022808f005a044404682611b3a075404480db025238b454584a91fa60de4253806d015212940298ecc815303fc4264053825215cc0368261011e07542538fd300ce00940168e2d09520a041cc8a8b0112023428380a906a603dc4738943121625245fa805311f103de012812904c2023c0ea8fd3094e15cc283835300ce02340448399005a) (q (ReplayFast.packedGroup 6 0x37a40b78436821b020c054409b94fe025404184c70502071c08c8bf5062e04c4136809b021a1cb20e3c23f14fe131c0e381d1062e04c405681b1083a130c39040ad815a1ec43d685bb0f6502b653f84a702760254041828100b6098c26084c3083210741f381a90752054c21b80ad0b1a07340e782ed05ba0d047568f211e7a16b41c884831f561f4a0e8c08301ed04360a9810c838f131c67e81c38ad205b41a98d92836b06d41d384a9036f020c01b41b58106069e04680dc8347020c012419d80d604b20c9cee1106d022e045827e830f0c1c2d282fc830b14140b68d4082ff06241b583790d31035e06b8a9f027a26aa06bc13902862752021c047008603c407c8ad68087010c5b7409b862e050c2ff400b8136002c4af807f1df5002e00584a312c1002e04d817f01ae026c005817f80fe233a005c7890926252c04d808302fe24f41368187121e061409e836b11fa3a14708831709c218ac1a5895d0abe002a0c2c17f127a06140c3c24f046e124c4af41858f1205fc49e890f10a2213c13b84a911d624b409b802300be178430e818509c2138c4ae89630ae2002a0c2c17f127a3a8c4a5417f810a026a005c90f07220e644278851013625544ab807f119e05fc005818512b611141e8864911fa09dc4a588eb11c201b20c2c17f0016026c03f88cf10a2213c1cc8391083210742548de1024224b447582370046017c2f0894b02b2185471c8f1102ee0c4c6ed874082ff026c03f8f8e82f3000404b40fd802e06e407e82f482db0e6c1cc838f021e058c03f8861115a223c427889915da0e9c45b84a3116505a64478163810a043a0abc3a3006d05560358036825b0e9c06e412b800204761d280dc82230e9c4fb40d986ca3f32059cb4d02ca2c0a045cda103d90006251800080e3023c019400180020272031cf67052e1dfc14d878a8003023c044809b0066000426380631ffa12a4140855301d202a407b8235062e1e7c253832480c700cc0008089098e0234254828100c6059c080804f1052154c07486a5046a02a2031c4a9006601c40b48033098e12a4270808d0112040403140718cd63b0c00f808a80c70a0402788290aa61b02000c08d01120002028c41300b60142000c0330002097411884c70136154c054804f01d204b46ae400180c60004035c3a30043009403583990042055c0aa816300d601bc02780db1bee05a2010c08f006601c40b1806b004203840378d1501d219ac0b44071873201ae044809b00b618a40128021011e03840c4808902da044405984dd049a01ac080812b01b204e43458151023a3a84038825b0d6501ae059815700d6345408e8ea100e105b604480f9006602a426e824d02d6055c0358d1501ee3a84074416b8312040406d86b30272018c3454169871e01120b3c39900dd0526046804e8043023c01981c301c2008423e84b7020a0a2404481e880430524037839107320114070805b03e600820a4c09b073a01ba010c0dd029202a412484dd02c6008401a804d86d634ac02641638112026a0a5ce3f0a8a1062094c4c502521efa0a3c3571f69035e1d2800a8083035c0204141846e001209ac3bf078a348a099c25107fa0bda096cca90c2e0cc2000c001145904ae0008caa82470004437411d8002291208cc0011491045e0008a7c822b000453c411380022942088c00114bd043e000886c821b0004520410b800228fa07fc00114cd03de0008a4281df000452340e98002295a070c00114a50376000898681b7000451d40d9800228f2067c00114c102e60008a808167000453240a98002298a04fc00114ed02760008a748137000446e408b800228e2038c00114b101be0008a7080db092c22287ee80cf376c3698d4080cb0bcc17882ed05c21d7c1468d231d2d017614a829d0d2d015e009800d019d014e00083a714e5013e0008a4a809700045374049800229aa022c00114d100de0008a728067000452e402d898e108c2238132804b0004536400b800225640408a6c800300041cc8033005a00dc4ac802d004a00dc625800b006e00b4623400b801609bc0168001006e03641c340338112014c016c03300160a24000802d004a012c0338a1b008a062404b8397141e133c1074045809600cc000800b005a009450d81c7119e02e41c78110806700cc0468b4d008a002c02480011ab2179c33980331c2a3b6c55e40498112252c019c049008a00cc0058001005a00940338089011a213c48780410c022552024c00b008a09bc01684dd000235640ed85eb0c3a34f4046816c808b00cc0008e15001600940338089011a2b3445b89610082007c61a8fe5047500ce01980450112256a019c00b006609bc0168045183213746ac85eb0c3a34f40ed808d000201141cc8b72806701140128c528017013c005804517d9002e019808f00160004019808d0112012470a8ab5168609f449e40498092013e04780328093223c019800100160094033808d00822f9a019c04b13ee01140258a150002024c1cc8049006600b4012804b119e285c123806f00e2333a024c04b016e0002019c0dd004a04aa005c0370096015c5094001806e0004087800b01b6000401b800b184a002c096802d004a00dc0008c7104de13740878d3d0c2e322c64f80fe8017043c044810f009e01b40338037009618a4059805d043e09bc01684dd096e) (ReplayFast.packedGroup 6 0x2862037c06f0dfe1a8424486fa80df01bc34f84850d4501be24384910df901ae23f848b0df901a64f885ca80c31bcc378859b0da9017e07c80f51325014e4e989c31382275415b89be809f014c1f58021009d014e04d8fa3074a014c04d813e80a7000404d805b00be020400580f902be000404d83eb0102040402880251e0e1a2c6ed839117d6014c562405f8002020404d83eb028a016c0ad8ac501e60094011800b02021a2c3448beb07921a141fc868d00a60e4424f8c2d0cf2077c14c8ff080a7311c00587cd03f20a6c14786790d061d4c33e40519e220002027c0010792020404d8a130202271c0768a10809b03e47ed404b8d5e1a3c0ca86aa809300040bb8437095e345c26b8dcf1cf9011625284a719fa05b406740418a76000201bc22d00d100ce28c8657083100b60008081001500960428000804301fc000c051073a00dc022800101ba00b4005802500920184010804b19a60132012c061001600dc020804500020374016811d004202740248033004a012c669804f02a6389404f84a91b9a110c27187f480a3017c016806100de0274024805300be01840878123013a01bc022837f006e00b4020804f0952072c13b80a901d200cc07b84e11d4101160288045072201ba028c051013a0186251803680a3017c028802d0092014e0208153013600dc0258e25013e137c23e817080a3131c01b8001008a01440fe4037806e00b4024403780d600dc016804100de014c06e808d02aa0224027809d001601840a7839100961d240228445069901b64218343083501ae0ab8024806f01b4035803680db01b4038805301b901b60ab80370312010427383a701ba00940878155013a053c7ea804b0e9206042228776805b00b403683a3005b00940208dd3004a0e6404a80970122028401680930041028602083c31c3e00da016c097013a01bc027809f0096137c01640918122016c66d4097894600da04ac025074e024606e8e150081023e0508191043206640cd869080bf017c012406d825600da020c05f0082009202fc12b02ad014600080dd01260142020c04100be013604a804e8083017c02080db009e01340258091072201140058d690361013602f804f012201bc06d805f0292037403680230066002c02683c70f9a17740248673071e33fc022406d828602a2035c1490259017e02f80370946017c02080db00d601b41c78045001602746fb816680db017c01b800101ba010406d806b0016012c0c4804919a601142518051012d01ae01b804b0736000406e81370092024c019806d0151017e1d380dd00d6027402f808f0112002a047c0410096036c0878123197a03dc6ff85fb0ce6007c078838f0392011202fc3a701ba036c020804b0312012422280f30112040402f81390151017e02f81510d11017e0c481810e921a4a020c04100a6128c010839d00420e6c03780e10082036c04e802100920e4c022805f039600ca02fc0f3004604dc026805f0bb217742ef86330be6341c1c0866d079e001c21a80b502c2377a026c24f046e00dc25480e88083037402080890041010606e80010112002c06d801f006e12bc074808f006608e408780e119fa026c08b804107321014022806f1eaa00d40fc804d0151045e07080010112002c06d80f1011e00cc01b84af01d208e408b8045072201bc273816b0151045e02480890016036c00f80e103be175468380a900920384044800b01b603c4047803302720dac157819f1c42027a070c42301c1045637a84850df1044e288854a8217140c27a83ca81c3013c04d804a80a30e44005809d0042013c025838f00920e3c070805100dd038603784a904ea03a407081f7038634c2028c0f9071e027c2bf84df050e1b9c380402182f211f404d811d013a002c0a580dd00020084089811700a20e3c70a81151bee042a0a5c11d004a0e9c01b809b0952002c04e81790296013c074804501523c2c2c281b68297026c027838f009205e41d3809d0016052c01b84a901d20504019414b81f233f401b84a9029615c470f80e9083a04841d88163015206dc2ee8de10ce617cc70080da829711f41c7814b050e027a0bcc09d001605e40ce806f0136023c06e804f003a0e4401b8045036a12a407481df011e03740e1c5d10bb602a40dbc23f05ed05e60bc81b7006d05e604d8178836f067404e41b580de06c61cc8048823b047404e8155800205520d4c1f91aa234a402c41a789e61c920d1c1771fc105be0bd83dc823306ec01e820104f207ba086c17d0b0e10da07fc1770e66371c73f40cf838615c476640b9874a033c05c80f901fd02e609580b9019e01fc040809b142207e4144847d0892286c27081e70dda3c4c67840ff817204ac03f8a1081db104c22480ed1e9e1b82067c12b00fe033a077c09b138d033e04d820281730e3c7fb807f0255026e041809b0256020c01b83a30137020c0d3809b0106014a04dc1a3013638940a985711c3e06c40d485cb13e210d204dc083004a020c0d381b5074e026a056ccfd0159026e0db8083013603a2056c41b0752380a04dc10d14fe025467e80830136046425184a7038602e406780ff176e03bc2c6831706b602b208cc09b021a29fc04a8cfd0106128c0e180b9019e03fc5db80ef062e04c405681b1083e123a086cfcf1b9e0d7c21b409b898e129c086809b1f9e)))) (q (q (ReplayFast.packedGroup 6 0xcdc05d80c7018610642af8187003201d60398075086a08bc1e7823102b611640038a1b1432283c26e84bd0cb239120c3c4a9000e284411481bb044a0a2c01b816103e6276a0b0c78507f21df203ec14f005a026c06e807d0202015416f8303030e12bc0b04187807e01b4161818708ae00440e081fb072200ca0c3ccfd1bc20e4420c8dcb0232130c6c8418588ae0b0c67e8e23096a380c2aa80c70831058604d814f005a01f4080831105ba037401f806d0586015467e80cd0846284425484b303760cdc1128037018e10646e58d230ade16340f7837d0f7a1f043e287b9022e0b2a0afc22902550336016809b029e012c0ac886102be03340b08307022a06ac1ad8436819b033417f81910309057e185815f030b06ac21b41618136053c0258159021e071c7f3809b029e072c0a8804b02b2071c5088161005e07ec228803308c60e441638ae30be9058604d8159038e00dc076833d077e0f14691815c8097026c0878e250836107426883bf078a16fc2e18437082a10cc1ac83910712045402583070906285a0aeca0313660c5c4f3414f829e284a0a8c3090201053e077809b135a05740038a11089200b407c8a0306d6026c344874b03961e6a0a4c0a90291040e16f82dd0255011e02383a08203011c08140dd808e040206dc04701b9009e02380da8017009c00540398072002a0a5c1a9000d03f616180fc817302e4003409783ea025a07fc09b01fd01961748064800b00140034149813639fa0a2ce3502cd050e08b8d3082830504003413f9aa2001a09cc89b000d04ce5538006825f045c276412d822e325a08cc4bf023101fe174807e824719ac003411d90b605a208dc0a90235045e0fc8006822333dc2518cbe81eb00fc1c640e980422842070c077037e05d2067c03f00763ab40398434816b069c71183ca8103049c09e811c8097114423340459b06364a003c0cf040204fc025839901ea020400580070106052402284a31da20612022c0830292012c1cc80f5008a050c0be844703ca137c251812c809701140a1800701c2052c01080830102053c0a48cd3001501160c08201027e026c2548023029203a40a5800701c20084040814f001637040db402389460112003c0830292080409f80070042053c0b48145019e09dc09181250102002c025814303020e3c0a583ad0c0a176c0db84a901d1001e010814f0106052409780810016008c00380b5040603a205ac1a50301008e0978201027e020c0a48081001603c4010814f0046060409c804b02860e3c0a580cf095203a40db85dd0bbe17cc68380b51a220ec470f81d0819f05440108110809700fc04d838f0102002c0b08167086e10d47ca802109ae058c2ac858d07c606840808181040204fc21a84370ab2135c2c6814f0342151c04d8149029603e40a2816902b2033c2b8856f1d6e054469181d301e6012a067c12f040204fc21b855909ae10d404d8149028a05a420c874d0762042c09982d3019e06d40d9822b0442045c0c381d6836b373c0da87ec8343080409f814502d2068420c8de103f90686100813f0ae207f20b0c2050102002c1c7814b02c200840a741618c0617bc054812302c2026c0a480f9040204fc0a28169003a04940d083a7089a05440be8e1f07623784735812e840b00840a78205040712a410142058152048c0b08c890042053c07488df0301080e1d38150840300841d2814e83fb04440a8418581c204bc6fb812c8233114428c405385d20612012c02500a504460128110800304640004129804a04a20a3c025028d022e012808a82df05bc000417f804a05fa0fdc0251389068e0d18000821b043400040ff81fe0002032c001004a01920fbc27b000107be012891483db3c5400041e9804a33ca0f3c0251f690796012842a83bb009429241db901200020eac0250f31074e012825683a300941b741cd8ebe00020e5c0251a5907260128fb0838f00944ec41c38e6600020d5c025035506d60128da08367074c00041b1804a11da0cfc025036506763138000832300941a24087810e00020c0c02517c505f60128bf482f7209c00041799e0a00020bbcec7000105d66ee800082e739ec000417182ea00020b5c0251d2d059e32e800082c739e4000415f804a17020adc0251a49055e70b800082ab352c00041539ae6000203cc079000101d603a8000807b00f4000403b807600020a8c02517e1053e01289f6829700945f44149804a2d0a0a2c0251121050e0128bec827f00945f5412f804a2ad2096c02517e504ae012827e8247009457e411d804a26ba08bc279000104560128374821f00941bc40f7804a0dea07ac02517dd03ce012826481db009413340e9804a2ea2070c02517cd037601282108103020400040398072000206dc0250419033e0128b7e815305dc00040a182fa000204fc17b000101ce039800080ef01dc000403f807e000204ec02513b20dd416d8d2080c3018404e87030b661b7204ec5990b4e1b6a04bc45b04921e0201bc025006d0256351869d07e61a6a035c7810f0a122c3c1405f80be1bec37f84810ded017e0358114809b017c02689ca8107020c000409381ea2d5203dc07b000102461708dc8811b15642c940898b5216b404485b30b562062044c5ad103616e44224085825e1ce203fc00105c20bb40b9862680e32d746288c3319a6) (q (ReplayFast.packedGroup 6 0xdac3df87a10f8a1ef4265844518ed01960f8800b001a04ec20a8437015a0ea40d68121067a339401a8c6680bb14c424c8495094a002c0418399005a0e4425484a3000e123423d84a7007a0bc416f82eb0202373c08a80211c5e163405881d5009e130c02580431bc2014e19e8c42809f30840108079000e020c00584c503ba106420e8de10182010c0e786c516c201740bf82930d710116170839107d1006e6c98045035e0562005c08310f6002c043816d05b6020c174802d0202008402780650722014c21a807700e633d400d816905860b04430889910ee077c09285d10bb60f1c1188237045e2222032c0f909f20b9c16d850505d2036c2a588ad022e01bc7908094809f05b444f400b82da0b6c041802d004213e4005854b072221ec44f88a710c2334c44c400b81060b6c172811502da020c016802b05b60ba408082e50a0a172c6ba85c900160cfc44f400b82da0b6c005808305d200b408084f905ca141416082bf0796105c6eb805709ae060c03c402b8a020b9418f82db05d2040417280f709f215240b4889f10f622ec07c83710dba1b5c2ce86d88017002c0b682db005a0ba404181010666227c43d802b01f21b82015c8a5087a1124453809b10f5002e0b6804f005600e40058cf4805705b4027833305b60ba415f82c500ca040406a802b1909019603d8c84809f229444f83b310e501364548597158d01260498a92806f008412040138026284200bc0890b9605f2009c007005a03e45098017142e04fc2ea8d070025005e50a8a13000e00b400b8603001f18cc6c4800e802f00b4009c6311405003e1c88a0e801b00b400080a90876021c024810701362844006814902f2046c08f81a3086e0374026800f0026005c2ac81630b1a01440f6803b006e105c2b78d23056a029201bc03b0b2a10dc2ac84190e9a042c05a857b05a6088428481d9006e1aa434786a70d6e0d3c19a84b9063500ee04d84a91c3e15c40a38068801b000401d80ff04560032025c6b30d560a7434a400d8002021c054843b063a067450884a900ca0c34188803b009e055c0628079001a0b7c0b3804909620144113847b1cca343c025406580020c74508803b009e00040548079001a021c21d819d05be01fc0b380a3009212c4028847b1a823ab406a85a5060a0b44025c0fb0942011a01dca11000202a421d80870092026c0bb843701ba371c1b0855b00a212a4113822b02ce067403c807f1d5a01042a1813306790006000814e8053072c0a84001805228440168cfd0076012c07780f90002031c1e283bf014e21846f08135048203cc3544001942200b401d80ef01f200a420c855503d6000425484c300fa04740404001805200b4508803b01de03e420c855503d6012c05d84af00ce01b436686c900020fe417080650da215bc649406d895e157c04d809f0bfa0154061806d007e01d2033c1bb044a00dc04040018832155450886cd0d920fb41fc86cb0da2144400080670ae9020604d80808177026c12080f30aba020635487b10f5e027c08083f906221ed203eccfd013612a47f384c30aba043c0e887ad100211340ea404b942200b404d804b01f2271a025c41b007600a403e804b080e02f4064803f003205ec22b80ac809733f401d841b078a0efc053802900960202053c2c11a461572040c09b0d9a1a04363819b138d01f620d83bf078a107467e809b086a10cc0408d951a06084c2df80bb00e6380c6918457048203cc1a186a8807728440168029013603740ac804d083a151c2aa8033086a0c8c36886cd07e61b2a014c14f013633f4014807d00760b8417482ed05e20f8c1f080e7039a371416384d71ea205ac0af8d231f9600642b7815901961062014c14f19fa026c21a80290066106420e81590196057409a807319e900ce21980810a1500a60a78435006633f401680cd0626026c50883ef014e105c28d80811a06057410980bb00e601dc19b8d23009a0eac077802905ae073c0f040818866156425185710c4100a650183130d8a0384014808109ba1cf2070c5b7065219fa05dc2bf02d2216442f885710d221ac09384dd0e2d029e219855902ba12bc2e5862080fb01f40ae40a5848203cc19e407d80fa053c18980a5000312a40538cfd0722125c0298ead0832339c21b80e102ea000407640a782261cec20c40a5829e12c4254807d19fa0334189809b014e02ec02089e502aa02b403c80e101da08940ac8cfd026a10642b78d23005e029400c40bb99fa17241c884310b0e014c0d940a7896612bc25481931a8207dc2c680a680fb00cc0a78cfd005a033404d82db05ba057425484af096212cc0568159026a1064033858d0aea1444053406799fa0b6c09a841909522844033856f1a460f7c03e803701da0cf203ec02f05a217d2033c2db19fa14fc2a18d2307be011a012ca1105161284103802501f211340e881d50d5500ce0a78cfd005a033404d80dd00fa0b1c04f810100aa0b6c16f82dd06060c4405d80331d5a399420c84f70a06019c039843702220a0c7f384b480cf027c756841b01861064732806d00ce038c0c28e950325038e25f84c303ad00ce67e843500e601b422b81c10066128c7f38620806701b422b8011002e33f40c281fb1f0600cc231874e813f027c07184348177053c25784a900fa00b404d80dd019a0c4c16d83030622) (ReplayFast.packedGroup 6 0xc40158029022a028401a401b810600b40cb819b031a1abc00d8766806315740028037010600b401580290396210401a402b8f7a063c0cc876300361aaa012c083000a00dc000855d0e4208cc00280370aba1c843938ff3000a00dc0108083005a03e433d80070052006c10481950e0d00062ae8005006e008400582e305be0b74015800108363e0c09580251e461c8438e800700620e9c1368bc28063307c7d48bc4804b0084012800080570b7416f8083012200ac01882ff00ae034c03c83c5077e02740f34035806a1aa43478f890d5d00d60c581990ecd00c601882e305be0b8416e85a50056020c0488035011e001401b80210106001c4e38ae502621c5201ac2e305be0b8416e85a5010602440028181006e00840418715011e2012018c02b01060244170855d000a00dc01080d3065a35ac60c808f100a109a015c08301220b74170855d015e001401b802d00aa067c1818311065a060460e8c19006200ac274803503e60a743d382b90f8100d63c282cd0ef100c608b80b30ead00ae01b87bf0e521da43d9818d021100960418023800a0b2200dc0df0201005e50b8a0f025e286a008ca17141e3c3c50d4005800a0624008800b0042005c01184a3094e106420e8cfd007a37840188159008201440f681c300763d4200bc011005600d400b85150831005e0168005031200d4087802b004200440448025002e0e3c00d4017805600b40238041006a00440028189021e022445e8c551842005c02281d1007201e402584a301ea00b40058189083210742528de1093a0ac4021817e8073036401c404b9d1a106201cc0770072012a022c02b002200b416f82e305c2002c2518419094e129478f86251ad60112025c78b0f1e10a43ad4035802200d42e287f30946023201ac011005600d2022c0f5008d00d62518045094e00d2022c419081a1cea015c021001600140c48011006214b401585430a7a126c24b849f0952077425384191b2637841d5841d0a2e05646e18171023e378c03c402b80620e642518e3b00620e646cd80050312043c296800b094600b401080110936127c20c84a903ba370c6f0840f1e7a0b740818dcf009e0214030844d01e22b0a002c4a309520114002808300422d64011800d005600b45af81411679011600280110062020c0108b59007b002c2968419083a37844f8805102b100160088005006214b40058083073200b41c8841916aa2d4c6f08d69152500160158083004200b400389c71eda12a459e800509462d7a01ac2dd061635e2015c08316b500460088083073200d45ad808300560724015800709d600f404180351eda15c408784c30f7d00d601e802b002200b400380830ae2043c01183990abe07440228035088e204427184a30952130c5db87bc806b00d460c824b027a00247ce8f090bc2045c56d862d09523d141a58bd7062e2cb2022c57103a200ac008838f000e020c0878023073230bc223881109d630c201ec0210106271c0158011004600842b881d1007a111c50a403d8056004400385710106043c1cc8021102213ac27184a3146900ae0418011005a0e3c1cc80210ae2006e50e8c210362009400d8c36804b045c62d401b9f3a2d82008c5730ae2020c0878011003600c4058804116fa01e42518f7e8037004401685710106043c0108cad192638fc1e6849709460b7424d8283000e12a408184c30516009400d836d049604a42d187c4803730542268b4c802315c4041810f0042002c2b984bf098600ac20b803d002214b46498e3f008a006a01ec02b024200842b884a903aa130c251817d010600b4087800b0ae604ec67e800d079e364c1e383df0bb2011c3198031195a0f34025803d1c8a319a01ec0f916c100ae26184a5097e128c2b88083021e002c0158011015a04ea015c4c3097e15c4041810f040e0f3403240118ae615c401884a309522c8c02e80210022105c058802d03aa00ac081803903ae33b4029402b895215c402e802109462c8c00880b103aa105c0168031002a15cc0a980790056011c0b9801b071203ac01e81451e860374021833d00be30f201ec2dd0202014a008c03100ba005425184a90ae615b4041802d0022018c19080788023040c0b581010072075c3068d811ef200440dc815f01a23b7417781bc8073078c06d4015807a00e400a86390602036a031c0310ae2128c5918083004215cc03c806300ce02c46104067865a00b47bc8dd715063c7c06d84830f260a44003406385c63a04048405d810615c42518b23095200c402e80b1005a05f40318f6700ca105c033802103a9019e0358161187901962b88c210952106c032832d057e397477982e31bc101962b88c2102fa144c1ae850d174e035c148405d804e00b2018c00b01060e6425180310ae2159401087f31c5e171408a808d0952040c70f841d1fce033c0f681588063020c0878391005a0e640108031011230842548a1d003a310c61b8bc716c2077c6a781b68063129425180670ada01740058021094a128c1c8802d0732020c17684a9097e130c25081f100ca3d441b38b2300f2003409d8031015a048409c8ce480cb043c00380b1184207540328c5507d22d841b587c50f7a10943dd40678106043c2b6858d016200841c8805d095212fc26184a103aa30840108083021e00b400383990952022c0328c5516c2))) (q (q (ReplayFast.packedGroup 5 0xe64640400f80020e64010800b00061654000809b005a0e3c09d8403081210642aa8119021e02c42c682eb05ba114c06d8483000a395450b400b804212bc00280f300061654041810f006e002c3de87bf0b6a16bc2d187cf0f86142c3e2400b8392000e00d80010732008400780031dc6001c0168001022e0e9c4cd801f14060dac02c861b0ce604b405b4003801e002c01180211dc600040178f45000e00b408b83a7140628544d9836b00b2049c0b286190a4e17e44f38d0b095e06ec04c8003003200fc00b400f804200b40c48001000a286462b801d071e045c6198d33025e174462e85db03d20f1c00786688017008c01080050022002c62f8021004600447cc800b800232e408c8d37077a0f0c67e816f0016001408683c101fa348c0798015017d004601280211f32000467e838f001600b41e08835074e0042012c00119fa0e3c005802d000a00a2011c021005a00140138023004900a662f8acb18ae30cc2028fde804b04140038c1b01da307404b8b88804700b40138005020a001c7b38001026603b43c08023071e009450c8f9d186500960038f67170a139c7ce8c308047001c0168f670049003e00080051e8a1cf2000c02301d2006c01680f90046001c0008121000a00a4010800d140628541b58d110296180c0078a168053008450c4023803600b40008121000a016c00e83a7187e04cc1e385dd0ce6077c0a181c480030084011800d000a00840118a19000e00a450d84dd010600b44e38a1101f22854222800101ba1bb2000c0010046008450a802b1366218c00581351e8500ae01080231422020c01689c7088a05941a68a0f072200840118083005a271c50880f9142e045c0ff8606805312bc00040238106008c0108083005a00d406e8031007233243448039006a00b404180310042332406e841b083a146c2bd8687076200740028133078e17742ef85f31a0e00ac01983f5005100e60168083006a00c406e80010042002c00280390962106c27e8e030a9e089c099867a807304dc09e8abc806b0004010800b010600b40028337074e30fc62880710722315c0a185d51a0e00d458a8125075900d60058001066e02bc01684b11e86165c02688a319a6076a000c001174e0004005841b09fa042c0558e028003001401b8021010600b400080f301ba3ee433d803190520122015c5f3005a0074041802b105200c45618e67161900c60168031150a0eb45634031829a00b2015cae5009236bc549402995861d645aa4001804200140798000804b009c3c1401b8106008401189c68003001401080830002009439e801b074e271a00dc55d000a00dc041802d0036) (ReplayFast.packedGroup 3 0x4c010800d0042020c4e3400380062042000c001188d00660008c2c802b00040108a128027000400a83a5000e30e4616808316ae0e4462380130285005604183a500022d5c0008c390002001c00e81df002717442ed8009182d0036000800d0025000e0108003000e0dac00a8a02802f000460b40158002000c003836b01c9000e04180010042000a008c00116ad003e17582dd01b5002e00080211dfd0016010864100023122001cfa3138d0006007800b000616545918083000e00040018595000a043c05880110aaa2822008c011010a16cc2d388488023021440e85991035000600580030002001427484e309d6)) (q (ReplayFast.packedGroup 2 0x8400089c7000e004c220800309c2286a001c009022e00341cc808300061e44183800f0229004600284a9000a128c00980110002008450a401380020052008c0090002008400280b913ce048c50d400980420004107800c80030074006838f000e0e6404183a50002004400c812d0ba2176c0048016801b) (ReplayFast.packedGroup 0 0x16800b000a128c00880090106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23199 : (runProg 6 (evenMask 217) (s23199,get4 s23199 0) p23199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h94 h98 h103 h104 h112 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u117 (R u101 Z1892 101) 117)
  have u97 := (R u117 (R u101 Z1899 101) 117)
  have u109 := (R u117 (R u101 Z1901 101) 117)
  have u69 := (R u117 (R u101 Z1903 101) 117)
  have u100 := (R (R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112) u120 120)
  have u57 := Z2912
  have u121 := Z2913
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s23199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5656 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,Z6979,Z1019,Z1019⟩,⟨(R Z2249 u36 36),Z7669,(R Z2249 u36 36),(R Z2249 u36 36)⟩,Z3449⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z6362 u34 34) u98 98),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1197,Z7172,Z1197,Z1197⟩,⟨Z2649,Z7849,Z2649,Z2649⟩,Z4909⟩,⟨⟨Z613,Z6773,Z613,Z613⟩,⟨(R u91 Z1422 91),Z7341,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2941 121),(R Z5053 u120 120)⟩,⟨⟨Z772,Z6884,Z772,Z772⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z7505,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,Z3234,Z5321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5751,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1072 117),Z7004,(R u117 Z1072 117),(R u117 Z1072 117)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R (R Z7696 u34 34) u94 94) u98 98),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3568⟩,⟨⟨(R u65 Z434 65),(R (R Z6543 u34 34) u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1224 u8 8),Z7203,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R Z2695 u120 120),(R Z4948 u120 120)⟩,⟨⟨Z671,Z6797,Z671,Z671⟩,⟨(R Z1495 u94 94),Z7377,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u121 Z2981 121),Z5090⟩,⟨⟨(R Z799 u8 8),Z6911,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u100 (R Z1868 u98 98) 100),Z7546,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,Z3271,Z5420⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5857 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1104,Z7052,Z1104,Z1104⟩,⟨Z2439,(R (R Z7752 u34 34) u98 98),Z2439,Z2439⟩,Z3713⟩,⟨⟨Z492,Z6713,Z492,Z492⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7248 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u117 Z2786 117),(R Z4975 u120 120)⟩,⟨⟨Z687,Z6822,Z687,Z687⟩,⟨Z1513,Z7419,Z1513,Z1513⟩,Z3095,Z5135⟩,⟨⟨Z878,Z6933,Z878,Z878⟩,⟨Z2155,(R (R Z7593 u34 34) u98 98),Z2155,Z2155⟩,Z3297,Z5461⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R Z6062 u34 34) u98 98),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1140,Z7116,Z1140,Z1140⟩,⟨Z2580,(R (R Z7768 u34 34) u98 98),Z2580,Z2580⟩,Z3830⟩,⟨⟨(R u91 Z546 91),Z6749,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z7292,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2866,(R Z5022 u112 112)⟩,⟨⟨Z724,(R (R Z6846 u34 34) u98 98),Z724,Z724⟩,⟨(R u91 Z1592 91),(R (R Z7452 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3172,Z5208⟩,⟨⟨(R u27 Z941 27),Z6954,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2209,Z7630,Z2209,Z2209⟩,Z3378,(R Z5566 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5703 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1031,(R Z6986 u94 94),Z1031,Z1031⟩,⟨(R u100 Z2257 100),Z7676,(R u100 Z2257 100),(R u100 Z2257 100)⟩,Z3475⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z6410 u34 34) u98 98),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1201,Z7183,Z1201,Z1201⟩,Z2656,(R Z4914 u112 112)⟩,⟨⟨Z621,Z6779,Z621,Z621⟩,⟨(R u91 Z1426 91),(R Z7349 u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2946,Z5059⟩,⟨⟨Z777,Z6892,Z777,Z777⟩,⟨(R u100 Z1799 100),(R (R (R Z7512 u34 34) u94 94) u98 98),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3257,Z5364⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5799 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1081 117),Z7019,(R u117 Z1081 117),(R u117 Z1081 117)⟩,⟨Z2392,(R Z7716 u94 94),Z2392,Z2392⟩,Z3589⟩,⟨⟨(R u65 Z447 65),(R (R Z6552 u34 34) u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u72 Z1230 72),Z7213,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u117 (R u101 Z2736 101) 117),Z4954⟩,⟨⟨Z675,Z6805,Z675,Z675⟩,⟨Z1501,Z7385,Z1501,Z1501⟩,(R u57 (R u27 Z3014 27) 57),(R Z5098 u120 120)⟩,⟨⟨(R u72 Z805 72),Z6915,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u121 Z2093 121),(R (R Z7568 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3275,(R Z5436 u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5871 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1108,Z7067,Z1108,Z1108⟩,⟨Z2448,(R (R Z7756 u34 34) u98 98),Z2448,Z2448⟩,Z3752⟩,⟨⟨Z500,Z6718,Z500,Z500⟩,⟨Z1324,(R (R Z7253 u34 34) u98 98),Z1324,Z1324⟩,Z2811,Z4993⟩,⟨⟨Z698,Z6827,Z698,Z698⟩,⟨Z1518,Z7429,Z1518,Z1518⟩,Z3101,Z5140⟩,⟨⟨Z901,Z6937,Z901,Z901⟩,⟨(R Z2165 u98 98),Z7598,(R Z2165 u98 98),(R Z2165 u98 98)⟩,(R (R Z3315 u112 112) u120 120),Z5478⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z6090,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1148,(R (R Z7128 u34 34) u98 98),Z1148,Z1148⟩,⟨(R Z2590 u98 98),Z7784,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3862⟩,⟨⟨(R u91 Z555 91),(R Z6753 u94 94),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z7301,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2874,Z5033⟩,⟨⟨Z739,Z6854,Z739,Z739⟩,⟨Z1606,Z7470,Z1606,Z1606⟩,Z3180,(R Z5218 u120 120)⟩,⟨⟨(R u91 Z977 91),Z6962,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2221,(R (R Z7645 u34 34) u98 98),Z2221,Z2221⟩,Z3386,(R Z5581 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5734 u112 112) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1040,(R (R Z6994 u34 34) u98 98),Z1040,Z1040⟩,⟨(R Z2272 u112 112),Z7683,(R Z2272 u112 112),(R Z2272 u112 112)⟩,Z3517⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R (R Z6456 u34 34) u98 98),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1206,(R Z7191 u94 94),Z1206,Z1206⟩,Z2665,Z4926⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z6786,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1430 91),(R (R Z7357 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2973 121),(R Z5066 u112 112)⟩,⟨⟨Z783,Z6901,Z783,Z783⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z7522 u34 34) u98 98),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z3262,(R (R Z5399 u112 112) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5847 u112 112) u120 120),Z88,Z88⟩,⟨Z1095,Z7028,Z1095,Z1095⟩,⟨Z2427,(R (R Z7737 u34 34) u98 98),Z2427,Z2427⟩,Z3620⟩,⟨⟨Z475,(R (R Z6556 u34 34) u98 98),Z475,Z475⟩,⟨(R u72 Z1239 72),Z7224,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u117 (R u101 Z2745 101) 117),Z4960⟩,⟨⟨Z679,Z6811,Z679,Z679⟩,⟨Z1505,Z7390,Z1505,Z1505⟩,(R u121 (R u91 Z3040 91) 121),(R Z5111 u120 120)⟩,⟨⟨(R u72 Z817 72),(R Z6921 u94 94),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z2117,(R (R (R Z7578 u34 34) u94 94) u98 98),Z2117,Z2117⟩,Z3279,(R Z5447 u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z5992 u34 34) u98 98),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1112,Z7079,Z1112,Z1112⟩,⟨(R u121 (R u117 Z2519 117) 121),(R (R Z7760 u34 34) u98 98),(R u121 (R u117 Z2519 117) 121),(R u121 (R u117 Z2519 117) 121)⟩,Z3757⟩,⟨⟨Z507,Z6722,Z507,Z507⟩,⟨Z1347,Z7262,Z1347,Z1347⟩,(R (R Z2830 u39 39) u53 53),Z4999⟩,⟨⟨Z706,(R Z6835 u94 94),Z706,Z706⟩,⟨(R u27 Z1566 27),(R Z7440 u94 94),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u57 Z3118 57),Z5146⟩,⟨⟨Z921,Z6943,Z921,Z921⟩,⟨Z2175,Z7616,Z2175,Z2175⟩,Z3352,Z5521⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z6188,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1164,(R (R Z7133 u34 34) u98 98),Z1164,Z1164⟩,⟨Z2613,Z7821,Z2613,Z2613⟩,Z3875⟩,⟨⟨Z576,Z6761,Z576,Z576⟩,⟨(R u91 Z1390 91),Z7313,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2930 121),(R Z5040 u112 112)⟩,⟨⟨Z757,Z6867,Z757,Z757⟩,⟨Z1626,Z7476,Z1626,Z1626⟩,Z3198,(R Z5231 u120 120)⟩,⟨⟨Z989,Z6968,Z989,Z989⟩,⟨Z2227,(R (R Z7649 u34 34) u98 98),Z2227,Z2227⟩,Z3413,Z5596⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5747 u120 120),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z6998 u34 34) u98 98),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R (R (R Z2376 u102 102) u109 109) u112 112),(R (R (R Z7692 u34 34) u94 94) u98 98),(R (R (R Z2376 u102 102) u109 109) u112 112),(R (R (R Z2376 u102 102) u109 109) u112 112)⟩,Z3546⟩,⟨⟨Z406,(R (R Z6534 u34 34) u98 98),Z406,Z406⟩,⟨Z1214,Z7198,Z1214,Z1214⟩,(R u100 Z2683 100),Z4941⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6793,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1461,(R (R Z7361 u34 34) u98 98),Z1461,Z1461⟩,(R u121 Z2977 121),Z5077⟩,⟨⟨Z790,(R Z6906 u94 94),Z790,Z790⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z7527 u34 34) u98 98),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z3267,(R Z5408 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5851 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,Z7040,Z1099,Z1099⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z7748 u34 34) u98 98),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3649⟩,⟨⟨Z485,(R (R Z6564 u34 34) u98 98),Z485,Z485⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7234,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2764,Z4968⟩,⟨⟨Z683,Z6816,Z683,Z683⟩,⟨Z1509,(R (R Z7401 u34 34) u98 98),Z1509,Z1509⟩,Z3074,(R Z5123 u120 120)⟩,⟨⟨(R u65 Z859 65),Z6928,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z2143 u34 34),(R (R Z7588 u34 34) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,Z3283,Z5455⟩⟩,⟨⟨⟨(R u100 (R u72 Z186 72) 100),Z6042,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1122,Z7100,Z1122,Z1122⟩,⟨Z2541,(R (R Z7764 u34 34) u98 98),Z2541,Z2541⟩,Z3810⟩,⟨⟨Z511,Z6731,Z511,Z511⟩,⟨(R u27 Z1377 27),Z7281,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2857 u103 103) u120 120),Z5009⟩,⟨⟨(R Z718 u94 94),(R (R Z6842 u34 34) u98 98),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1585 91),(R (R Z7448 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 (R u117 Z3142 117) 121),Z5194⟩,⟨⟨Z932,(R Z6948 u94 94),Z932,Z932⟩,⟨Z2200,Z7624,Z2200,Z2200⟩,Z3372,Z5536⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6256 u34 34) u98 98),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1186,Z7142,Z1186,Z1186⟩,⟨Z2645,Z7837,Z2645,Z2645⟩,Z4905⟩,⟨⟨Z583,Z6767,Z583,Z583⟩,⟨(R u27 Z1398 27),Z7330,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2934 121),Z5044⟩,⟨⟨Z766,Z6876,Z766,Z766⟩,⟨(R Z1656 u94 94),(R (R Z7491 u34 34) u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R Z3209 u94 94),Z5314⟩,⟨⟨Z1008,Z6973,Z1008,Z1008⟩,⟨Z2235,Z7654,Z2235,Z2235⟩,Z3443,(R Z5618 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5659 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1026,(R (R (R Z6982 u34 34) u94 94) u98 98),Z1026,Z1026⟩,⟨(R u100 Z2251 100),Z7670,(R u100 Z2251 100),(R u100 Z2251 100)⟩,Z3469⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R (R Z6363 u34 34) u98 98),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1198,Z7173,Z1198,Z1198⟩,Z2651,Z4910⟩,⟨⟨Z616,Z6776,Z616,Z616⟩,⟨(R u91 Z1423 91),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2942 121),Z5056⟩,⟨⟨Z773,Z6885,Z773,Z773⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z7507,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,Z3245,(R Z5323 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5789 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1073,Z7006,Z1073,Z1073⟩,⟨Z2382,(R Z7698 u94 94),Z2382,Z2382⟩,Z3569⟩,⟨⟨(R u65 Z437 65),(R (R Z6544 u34 34) u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1225 u8 8),(R (R Z7205 u34 34) u98 98),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u117 (R u101 Z2729 101) 117),Z4949⟩,⟨⟨Z672,Z6799,Z672,Z672⟩,⟨(R Z1496 u94 94),Z7378,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2982 121),Z5091⟩,⟨⟨(R Z801 u8 8),Z6912,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z7549,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,Z3272,(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5863 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,(R (R Z7058 u34 34) u98 98),Z1105,Z1105⟩,⟨Z2441,(R (R Z7753 u34 34) u98 98),Z2441,Z2441⟩,Z3724⟩,⟨⟨Z496,Z6714,Z496,Z496⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7250 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u117 Z2788 117),(R Z4984 u112 112)⟩,⟨⟨Z688,Z6824,Z688,Z688⟩,⟨Z1514,(R (R Z7424 u34 34) u98 98),Z1514,Z1514⟩,Z3096,Z5136⟩,⟨⟨Z883,Z6934,Z883,Z883⟩,⟨Z2156,(R (R Z7594 u34 34) u98 98),Z2156,Z2156⟩,Z3303,Z5462⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z6064 u34 34) u98 98),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1142 u94 94),(R (R (R Z7118 u34 34) u94 94) u98 98),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2582,Z7776,Z2582,Z2582⟩,Z3854⟩,⟨⟨(R u91 Z548 91),Z6750,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),(R Z7296 u94 94),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2868,(R Z5025 u120 120)⟩,⟨⟨Z726,(R (R Z6847 u34 34) u98 98),Z726,Z726⟩,⟨(R u91 Z1596 91),Z7458,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z3173,Z5211⟩,⟨⟨(R u91 Z967 91),Z6956,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2214,(R (R (R Z7633 u34 34) u94 94) u98 98),Z2214,Z2214⟩,Z3382,(R Z5567 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5718 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1036,(R Z6988 u94 94),Z1036,Z1036⟩,⟨(R u100 Z2258 100),Z7678,(R u100 Z2258 100),(R u100 Z2258 100)⟩,Z3489⟩,⟨⟨(R u72 Z393 72),Z6422,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1202,Z7185,Z1202,Z1202⟩,Z2658,(R Z4917 u120 120)⟩,⟨⟨(R Z639 u5 5),Z6781,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1427 91),(R Z7351 u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2949 57),Z5060⟩,⟨⟨Z778,Z6894,Z778,Z778⟩,⟨(R u100 Z1800 100),(R Z7515 u94 94),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3258,(R Z5366 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5819 u112 112) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1083 117),Z7020,(R u117 Z1083 117),(R u117 Z1083 117)⟩,⟨Z2401,(R (R Z7734 u34 34) u98 98),Z2401,Z2401⟩,Z3598⟩,⟨⟨(R u65 Z450 65),(R (R Z6553 u34 34) u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,Z7215,Z1232,Z1232⟩,(R u117 (R u101 Z2738 101) 117),Z4955⟩,⟨⟨Z676,(R Z6807 u94 94),Z676,Z676⟩,⟨Z1502,Z7386,Z1502,Z1502⟩,(R u57 (R u27 Z3015 27) 57),Z5102⟩,⟨⟨Z806,Z6916,Z806,Z806⟩,⟨(R u121 Z2100 121),Z7571,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3276,Z5441⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5954,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1109,(R (R Z7072 u34 34) u98 98),Z1109,Z1109⟩,⟨Z2451,(R (R Z7757 u34 34) u98 98),Z2451,Z2451⟩,Z3753⟩,⟨⟨Z503,Z6719,Z503,Z503⟩,⟨Z1329,(R (R Z7254 u34 34) u98 98),Z1329,Z1329⟩,Z2815,Z4994⟩,⟨⟨Z701,(R (R (R Z6829 u34 34) u94 94) u98 98),Z701,Z701⟩,⟨Z1524,Z7430,Z1524,Z1524⟩,Z3102,(R Z5141 u112 112)⟩,⟨⟨Z906,Z6939,Z906,Z906⟩,⟨(R Z2167 u98 98),Z7603,(R Z2167 u98 98),(R Z2167 u98 98)⟩,(R (R Z3316 u112 112) u120 120),(R Z5488 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z6094,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1151,(R (R Z7130 u34 34) u98 98),Z1151,Z1151⟩,⟨(R Z2592 u98 98),Z7794,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3866⟩,⟨⟨(R u91 Z557 91),(R (R Z6754 u34 34) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z7303,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2877,(R Z5036 u112 112)⟩,⟨⟨Z751,Z6863,Z751,Z751⟩,⟨Z1620,Z7471,Z1620,Z1620⟩,Z3187,Z5224⟩,⟨⟨(R u91 Z979 91),Z6964,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2223,(R (R Z7646 u34 34) u98 98),Z2223,Z2223⟩,Z3388,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5735 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,(R (R Z6995 u34 34) u98 98),Z1041,Z1041⟩,⟨Z2329,(R (R (R Z7688 u34 34) u94 94) u98 98),Z2329,Z2329⟩,Z3519⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z6476,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1208,(R (R Z7192 u34 34) u98 98),Z1208,Z1208⟩,(R Z2670 u36 36),(R Z4930 u112 112)⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z6787,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1447,(R (R Z7358 u34 34) u98 98),Z1447,Z1447⟩,(R u121 Z2974 121),Z5071⟩,⟨⟨Z784,Z6902,Z784,Z784⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z7524 u34 34) u98 98),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3263,Z5403⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5848 u112 112) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z7029,Z1096,Z1096⟩,⟨(R (R (R Z2429 u103 103) u109 109) u112 112),(R (R Z7738 u34 34) u98 98),(R (R (R Z2429 u103 103) u109 109) u112 112),(R (R (R Z2429 u103 103) u109 109) u112 112)⟩,Z3642⟩,⟨⟨Z480,(R (R Z6558 u34 34) u98 98),Z480,Z480⟩,⟨(R u72 Z1241 72),Z7226,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u117 (R u101 Z2746 101) 117),(R Z4962 u120 120)⟩,⟨⟨Z680,Z6813,Z680,Z680⟩,⟨Z1506,Z7394,Z1506,Z1506⟩,(R u121 (R u91 Z3041 91) 121),Z5115⟩,⟨⟨(R u72 Z820 72),(R (R Z6922 u34 34) u98 98),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z2130,(R Z7581 u94 94),Z2130,Z2130⟩,Z3280,(R Z5450 u120 120)⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z6002,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1113,(R (R Z7085 u34 34) u98 98),Z1113,Z1113⟩,⟨(R u121 (R u117 Z2525 117) 121),(R (R Z7761 u34 34) u98 98),(R u121 (R u117 Z2525 117) 121),(R u121 (R u117 Z2525 117) 121)⟩,Z3763⟩,⟨⟨Z508,Z6724,Z508,Z508⟩,⟨(R Z1355 u94 94),Z7274,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R Z2831 u39 39),Z5003⟩,⟨⟨Z710,(R Z6837 u94 94),Z710,Z710⟩,⟨(R u27 Z1570 27),(R (R Z7444 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z3132 121),(R (R Z5174 u112 112) u120 120)⟩,⟨⟨Z926,Z6944,Z926,Z926⟩,⟨Z2193,Z7617,Z2193,Z2193⟩,Z3353,(R Z5528 u120 120)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (R Z6194 u34 34) u98 98),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1167,(R (R Z7134 u34 34) u98 98),Z1167,Z1167⟩,⟨Z2641,Z7827,Z2641,Z2641⟩,Z3880⟩,⟨⟨Z578,Z6762,Z578,Z578⟩,⟨(R u91 Z1392 91),Z7318,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2931 121),(R Z5041 u112 112)⟩,⟨⟨Z761,Z6871,Z761,Z761⟩,⟨Z1641,Z7479,Z1641,Z1641⟩,Z3201,(R Z5261 u112 112)⟩,⟨⟨Z1001,Z6970,Z1001,Z1001⟩,⟨Z2229,(R (R Z7650 u34 34) u98 98),Z2229,Z2229⟩,Z3415,(R Z5601 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5748 u120 120),Z35,Z35⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z6999 u34 34) u98 98),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R (R (R Z2377 u102 102) u109 109) u112 112),(R (R (R Z7693 u34 34) u94 94) u98 98),(R (R (R Z2377 u102 102) u109 109) u112 112),(R (R (R Z2377 u102 102) u109 109) u112 112)⟩,Z3547⟩,⟨⟨(R u1 Z411 1),(R (R Z6536 u34 34) u98 98),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1216,Z7199,Z1216,Z1216⟩,(R u100 Z2687 100),Z4944⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6794,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1470,Z7363,Z1470,Z1470⟩,(R u121 Z2978 121),(R Z5084 u120 120)⟩,⟨⟨Z793,(R (R Z6907 u34 34) u98 98),Z793,Z793⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z7528 u34 34) u98 98),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z3268,Z5409⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5852 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1100,(R (R Z7043 u34 34) u98 98),Z1100,Z1100⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z7749 u34 34) u98 98),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3651⟩,⟨⟨Z486,(R (R Z6566 u34 34) u98 98),Z486,Z486⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7235,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2768,Z4970⟩,⟨⟨Z684,Z6817,Z684,Z684⟩,⟨Z1510,Z7409,Z1510,Z1510⟩,Z3076,Z5127⟩,⟨⟨(R u65 Z862 65),Z6929,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z2144,(R (R Z7590 u34 34) u98 98),Z2144,Z2144⟩,Z3284,Z5456⟩⟩,⟨⟨⟨Z247,Z6050,Z247,Z247⟩,⟨Z1127,Z7103,Z1127,Z1127⟩,⟨Z2554,(R (R Z7765 u34 34) u98 98),Z2554,Z2554⟩,Z3811⟩,⟨⟨(R u27 Z518 27),(R Z6737 u94 94),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z7283,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2860,Z5010⟩,⟨⟨Z719,(R (R Z6843 u34 34) u98 98),Z719,Z719⟩,⟨(R u91 Z1586 91),(R (R Z7449 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z3144 121),Z5197⟩,⟨⟨Z933,(R (R Z6949 u34 34) u98 98),Z933,Z933⟩,⟨Z2201,Z7625,Z2201,Z2201⟩,Z3373,(R Z5538 u120 120)⟩⟩,⟨⟨⟨(R u72 Z381 72),(R (R Z6310 u34 34) u98 98),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1188,Z7153,Z1188,Z1188⟩,⟨Z2646,Z7840,Z2646,Z2646⟩,Z4906⟩,⟨⟨Z603,(R Z6768 u94 94),Z603,Z603⟩,⟨(R u27 Z1402 27),Z7331,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2935 121),(R Z5047 u120 120)⟩,⟨⟨Z768,Z6877,Z768,Z768⟩,⟨Z1657,Z7494,Z1657,Z1657⟩,(R Z3210 u94 94),Z5316⟩,⟨⟨Z1011,Z6975,Z1011,Z1011⟩,⟨Z2236,Z7655,Z2236,Z2236⟩,Z3445,(R Z5635 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1028,(R Z6983 u94 94),Z1028,Z1028⟩,⟨Z2252,Z7671,Z2252,Z2252⟩,Z3470⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R Z6364 u34 34) u98 98),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1199,(R (R Z7178 u34 34) u98 98),Z1199,Z1199⟩,Z2652,Z4912⟩,⟨⟨Z617,Z6777,Z617,Z617⟩,⟨(R u91 Z1424 91),(R Z7346 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2944 121),Z5057⟩,⟨⟨Z774,(R Z6890 u94 94),Z774,Z774⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z7509,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,Z3246,Z5324⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1075 117),Z7016,(R u117 Z1075 117),(R u117 Z1075 117)⟩,⟨Z2388,(R Z7712 u94 94),Z2388,Z2388⟩,Z3572⟩,⟨⟨(R u65 Z441 65),(R (R Z6546 u34 34) u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1226 u8 8),Z7208,(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u117 (R u101 Z2732 101) 117),Z4952⟩,⟨⟨Z673,Z6803,Z673,Z673⟩,⟨(R Z1498 u94 94),Z7379,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u57 (R u27 Z3003 27) 57),Z5094⟩,⟨⟨(R Z802 u8 8),Z6913,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z7550,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,Z3273,Z5431⟩⟩,⟨⟨⟨Z139,(R Z5869 u120 120),Z139,Z139⟩,⟨Z1106,Z7061,Z1106,Z1106⟩,⟨Z2442,(R (R Z7754 u34 34) u98 98),Z2442,Z2442⟩,Z3729⟩,⟨⟨Z497,Z6715,Z497,Z497⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7251 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R Z2805 u102 102) u120 120),(R Z4987 u120 120)⟩,⟨⟨Z689,Z6825,Z689,Z689⟩,⟨Z1515,Z7425,Z1515,Z1515⟩,Z3099,Z5137⟩,⟨⟨Z894,(R Z6935 u94 94),Z894,Z894⟩,⟨Z2162,(R (R Z7595 u34 34) u98 98),Z2162,Z2162⟩,(R (R Z3311 u112 112) u120 120),Z5463⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6086,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1145 u94 94),(R Z7121 u94 94),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2585,Z7779,Z2585,Z2585⟩,Z3858⟩,⟨⟨(R u91 Z550 91),Z6751,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R (R Z7297 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2870,Z5026⟩,⟨⟨Z728,Z6852,Z728,Z728⟩,⟨(R u91 Z1597 91),Z7468,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3174,Z5214⟩,⟨⟨(R u91 Z971 91),Z6959,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2219,(R Z7640 u94 94),Z2219,Z2219⟩,Z3384,(R (R Z5568 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,(R Z6989 u94 94),Z1038,Z1038⟩,⟨(R u100 Z2263 100),Z7680,(R u100 Z2263 100),(R u100 Z2263 100)⟩,Z3508⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z6442,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1203,Z7186,Z1203,Z1203⟩,Z2660,Z4918⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z6782 u94 94),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1428 91),(R (R Z7355 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u57 Z2950 57),Z5062⟩,⟨⟨Z780,Z6896,Z780,Z780⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7519 u94 94),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z3259,Z5370⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5820 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1086 117),Z7025,(R u117 Z1086 117),(R u117 Z1086 117)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7735 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3603⟩,⟨⟨Z455,(R (R Z6554 u34 34) u98 98),Z455,Z455⟩,⟨(R u72 Z1233 72),(R (R Z7217 u34 34) u98 98),(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u117 (R u101 Z2740 101) 117),Z4957⟩,⟨⟨Z677,(R (R Z6808 u34 34) u98 98),Z677,Z677⟩,⟨Z1503,Z7388,Z1503,Z1503⟩,(R u121 (R u91 Z3029 91) 121),Z5103⟩,⟨⟨(R u72 Z808 72),Z6917,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u121 Z2106 121),Z7574,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3277,Z5443⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5988 u94 94),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1110,Z7075,Z1110,Z1110⟩,⟨Z2454,(R (R Z7758 u34 34) u98 98),Z2454,Z2454⟩,Z3754⟩,⟨⟨Z504,(R Z6720 u94 94),Z504,Z504⟩,⟨Z1330,(R (R Z7255 u34 34) u98 98),Z1330,Z1330⟩,(R (R Z2827 u39 39) u53 53),(R Z4995 u112 112)⟩,⟨⟨Z702,(R Z6832 u94 94),Z702,Z702⟩,⟨Z1526,(R (R (R Z7434 u34 34) u94 94) u98 98),Z1526,Z1526⟩,Z3103,(R Z5144 u120 120)⟩,⟨⟨Z910,Z6940,Z910,Z910⟩,⟨(R Z2169 u98 98),Z7612,(R Z2169 u98 98),(R Z2169 u98 98)⟩,Z3326,(R (R Z5490 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z6130 u34 34) u98 98),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1152,(R (R Z7131 u34 34) u98 98),Z1152,Z1152⟩,⟨(R Z2593 u98 98),Z7818,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3868⟩,⟨⟨(R u91 Z558 91),Z6757,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z7304,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 Z2917 57),(R (R Z5038 u112 112) u120 120)⟩,⟨⟨Z753,Z6865,Z753,Z753⟩,⟨Z1621,Z7472,Z1621,Z1621⟩,Z3192,Z5226⟩,⟨⟨(R u91 Z980 91),Z6966,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2224,(R (R Z7647 u34 34) u98 98),Z2224,Z2224⟩,Z3390,(R Z5591 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5736 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z6996 u34 34) u98 98),Z1042,Z1042⟩,⟨(R Z2352 u45 45),(R (R (R Z7690 u34 34) u94 94) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,Z3524⟩,⟨⟨(R u104 (R u72 Z399 72) 104),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨Z1210,Z7193,Z1210,Z1210⟩,(R u100 Z2676 100),Z4937⟩,⟨⟨Z645,Z6789,Z645,Z645⟩,⟨Z1450,(R (R Z7359 u34 34) u98 98),Z1450,Z1450⟩,(R u121 Z2975 121),Z5073⟩,⟨⟨Z787,Z6904,Z787,Z787⟩,⟨(R u100 Z1852 100),(R (R Z7525 u34 34) u98 98),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z3264,(R Z5404 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5849 u112 112) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1097,Z7032,Z1097,Z1097⟩,⟨(R (R (R Z2430 u103 103) u109 109) u112 112),(R (R Z7739 u34 34) u98 98),(R (R (R Z2430 u103 103) u109 109) u112 112),(R (R (R Z2430 u103 103) u109 109) u112 112)⟩,Z3645⟩,⟨⟨Z481,(R (R Z6560 u34 34) u98 98),Z481,Z481⟩,⟨(R u72 Z1244 72),(R (R Z7228 u34 34) u98 98),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u117 Z2748 117),Z4963⟩,⟨⟨Z681,Z6814,Z681,Z681⟩,⟨Z1507,Z7395,Z1507,Z1507⟩,Z3069,Z5116⟩,⟨⟨Z830,Z6925,Z830,Z830⟩,⟨(R Z2138 u34 34),(R Z7584 u94 94),(R Z2138 u34 34),(R Z2138 u34 34)⟩,Z3281,Z5451⟩⟩,⟨⟨⟨(R u72 Z184 72),Z6030,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1114,(R Z7096 u94 94),Z1114,Z1114⟩,⟨(R u121 Z2529 121),(R (R Z7762 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3780⟩,⟨⟨Z509,Z6726,Z509,Z509⟩,⟨(R Z1356 u94 94),Z7276,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u117 Z2843 117),(R Z5005 u112 112)⟩,⟨⟨Z712,(R (R Z6839 u34 34) u98 98),Z712,Z712⟩,⟨(R u91 Z1580 91),(R (R Z7446 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 (R u117 Z3136 117) 121),(R Z5175 u112 112)⟩,⟨⟨Z930,Z6945,Z930,Z930⟩,⟨Z2197,Z7620,Z2197,Z2197⟩,Z3355,Z5533⟩⟩,⟨⟨⟨(R u72 Z332 72),Z6248,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1176,(R (R Z7135 u34 34) u98 98),Z1176,Z1176⟩,⟨Z2642,Z7830,Z2642,Z2642⟩,Z3881⟩,⟨⟨Z580,Z6765,Z580,Z580⟩,⟨(R u91 Z1393 91),(R (R Z7322 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2932 121),Z5042⟩,⟨⟨Z764,Z6872,Z764,Z764⟩,⟨(R Z1653 u94 94),Z7485,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z3206 u94 94),(R Z5264 u120 120)⟩,⟨⟨Z1002,(R Z6971 u94 94),Z1002,Z1002⟩,⟨Z2230,(R (R Z7651 u34 34) u98 98),Z2230,Z2230⟩,Z3417,(R Z5604 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5749 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z7000 u34 34) u98 98),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R (R (R Z2379 u102 102) u109 109) u112 112),(R (R (R Z7694 u34 34) u94 94) u98 98),(R (R (R Z2379 u102 102) u109 109) u112 112),(R (R (R Z2379 u102 102) u109 109) u112 112)⟩,Z3550⟩,⟨⟨(R u1 Z417 1),(R (R Z6541 u34 34) u98 98),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1219,Z7200,Z1219,Z1219⟩,Z2688,(R Z4945 u112 112)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6795 u94 94),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1487,Z7367,Z1487,Z1487⟩,(R u121 Z2979 121),Z5088⟩,⟨⟨Z796,Z6908,Z796,Z796⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z7529 u34 34) u98 98),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3269,(R Z5412 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5853 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,Z7046,Z1101,Z1101⟩,⟨Z2436,(R (R Z7750 u34 34) u98 98),Z2436,Z2436⟩,Z3708⟩,⟨⟨Z489,(R (R Z6568 u34 34) u98 98),Z489,Z489⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z7238 u34 34) u94 94) u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R Z2775 u53 53),(R Z4972 u112 112)⟩,⟨⟨Z685,(R (R Z6819 u34 34) u98 98),Z685,Z685⟩,⟨Z1511,(R (R Z7413 u34 34) u98 98),Z1511,Z1511⟩,Z3089,(R Z5131 u112 112)⟩,⟨⟨(R u65 Z866 65),Z6930,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z2147,(R (R Z7591 u34 34) u98 98),Z2147,Z2147⟩,Z3291,(R Z5457 u112 112)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6052,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1131,(R (R Z7108 u34 34) u98 98),Z1131,Z1131⟩,⟨(R Z2565 u34 34),(R (R Z7766 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3823⟩,⟨⟨(R u91 Z541 91),(R (R Z6738 u34 34) u98 98),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z7285,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2863,Z5011⟩,⟨⟨(R Z721 u94 94),(R (R Z6844 u34 34) u98 98),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1590 91),(R (R Z7450 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 (R u117 Z3149 117) 121),(R Z5201 u112 112)⟩,⟨⟨Z934,Z6950,Z934,Z934⟩,⟨Z2203,Z7628,Z2203,Z2203⟩,Z3375,Z5539⟩⟩,⟨⟨⟨(R u72 Z382 72),(R (R Z6312 u34 34) u98 98),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1195,Z7160,Z1195,Z1195⟩,⟨Z2647,Z7845,Z2647,Z2647⟩,Z4907⟩,⟨⟨Z607,(R (R Z6769 u34 34) u98 98),Z607,Z607⟩,⟨(R u27 Z1404 27),(R (R Z7333 u34 34) u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2937 121),Z5048⟩,⟨⟨Z770,Z6878,Z770,Z770⟩,⟨(R Z1658 u94 94),(R Z7501 u94 94),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z3211,Z5318⟩,⟨⟨Z1016,Z6977,Z1016,Z1016⟩,⟨Z2239,Z7657,Z2239,Z2239⟩,Z3446,(R Z5636 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5691 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1030,(R Z6985 u94 94),Z1030,Z1030⟩,⟨Z2253,Z7674,Z2253,Z2253⟩,Z3472⟩,⟨⟨(R u72 Z391 72),(R Z6406 u94 94),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1200,Z7182,Z1200,Z1200⟩,Z2654,Z4913⟩,⟨⟨Z618,Z6778,Z618,Z618⟩,⟨(R u91 Z1425 91),(R Z7347 u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2945 121),Z5058⟩,⟨⟨Z775,(R (R Z6891 u34 34) u98 98),Z775,Z775⟩,⟨(R (R Z1791 u33 33) u39 39),Z7510,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z3247,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5798 u112 112) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1077 117),Z7018,(R u117 Z1077 117),(R u117 Z1077 117)⟩,⟨Z2389,(R Z7714 u94 94),Z2389,Z2389⟩,Z3579⟩,⟨⟨(R u65 Z443 65),(R (R Z6550 u34 34) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1227 u8 8),Z7212,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u117 (R u101 Z2734 101) 117),Z4953⟩,⟨⟨Z674,Z6804,Z674,Z674⟩,⟨Z1499,Z7381,Z1499,Z1499⟩,(R u57 (R u27 Z3012 27) 57),(R Z5095 u112 112)⟩,⟨⟨(R Z803 u8 8),Z6914,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z7567 u94 94),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,Z3274,Z5432⟩⟩,⟨⟨⟨Z141,(R Z5870 u120 120),Z141,Z141⟩,⟨Z1107,Z7066,Z1107,Z1107⟩,⟨Z2445,(R (R Z7755 u34 34) u98 98),Z2445,Z2445⟩,Z3743⟩,⟨⟨Z498,Z6716,Z498,Z498⟩,⟨Z1307,(R (R Z7252 u34 34) u98 98),Z1307,Z1307⟩,Z2806,Z4991⟩,⟨⟨Z691,Z6826,Z691,Z691⟩,⟨Z1517,Z7427,Z1517,Z1517⟩,Z3100,Z5139⟩,⟨⟨Z898,(R (R Z6936 u34 34) u98 98),Z898,Z898⟩,⟨(R Z2164 u98 98),(R (R Z7596 u34 34) u98 98),(R Z2164 u98 98),(R Z2164 u98 98)⟩,(R (R Z3314 u112 112) u120 120),(R Z5474 u112 112)⟩⟩,⟨⟨⟨Z300,Z6088,Z300,Z300⟩,⟨(R Z1147 u94 94),(R Z7126 u94 94),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2588 u98 98),Z7781,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3859⟩,⟨⟨(R u91 Z554 91),Z6752,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z7300,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2872,(R Z5029 u112 112)⟩,⟨⟨Z733,Z6853,Z733,Z733⟩,⟨(R u91 Z1598 91),Z7469,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3178,(R Z5215 u112 112)⟩,⟨⟨(R u91 Z973 91),(R (R Z6961 u34 34) u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2220,(R (R Z7643 u34 34) u98 98),Z2220,Z2220⟩,Z3385,(R Z5569 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5732 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,(R (R Z6992 u34 34) u98 98),Z1039,Z1039⟩,⟨Z2265,Z7682,Z2265,Z2265⟩,Z3512⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R (R Z6454 u34 34) u98 98),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1205,Z7189,Z1205,Z1205⟩,Z2662,Z4922⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z6783 u34 34) u98 98),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1429 91),(R (R Z7356 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u57 Z2954 57),Z5064⟩,⟨⟨Z781,Z6897,Z781,Z781⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7520 u94 94),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z3260,Z5372⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5843 u112 112) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1089 u69 69),Z7027,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7736 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3613⟩,⟨⟨Z459,(R (R Z6555 u34 34) u98 98),Z459,Z459⟩,⟨(R u72 Z1235 72),Z7220,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u117 (R u101 Z2742 101) 117),(R Z4959 u112 112)⟩,⟨⟨Z678,Z6809,Z678,Z678⟩,⟨Z1504,Z7389,Z1504,Z1504⟩,(R u121 (R u91 Z3038 91) 121),Z5104⟩,⟨⟨(R u72 Z814 72),Z6920,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R (R Z2112 u97 97) u109 109),Z7575,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3278,Z5445⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z5990 u34 34) u98 98),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1111,Z7078,Z1111,Z1111⟩,⟨(R u57 Z2490 57),(R (R Z7759 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3756⟩,⟨⟨Z506,(R (R Z6721 u34 34) u98 98),Z506,Z506⟩,⟨Z1331,(R (R Z7256 u34 34) u98 98),Z1331,Z1331⟩,(R (R Z2829 u39 39) u53 53),(R Z4998 u120 120)⟩,⟨⟨Z704,(R Z6833 u94 94),Z704,Z704⟩,⟨(R u27 Z1565 27),(R Z7438 u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z3112 57),Z5145⟩,⟨⟨Z914,Z6942,Z914,Z914⟩,⟨Z2170,Z7614,Z2170,Z2170⟩,Z3351,(R Z5491 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z6132 u34 34) u98 98),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1158,(R (R Z7132 u34 34) u98 98),Z1158,Z1158⟩,⟨Z2600,Z7820,Z2600,Z2600⟩,Z3873⟩,⟨⟨Z565,Z6760,Z565,Z565⟩,⟨(R u91 Z1389 91),(R (R Z7310 u34 34) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u57 Z2926 57),(R Z5039 u112 112)⟩,⟨⟨Z754,Z6866,Z754,Z754⟩,⟨Z1622,Z7473,Z1622,Z1622⟩,Z3196,(R Z5228 u112 112)⟩,⟨⟨Z985,Z6967,Z985,Z985⟩,⟨Z2226,(R (R Z7648 u34 34) u98 98),Z2226,Z2226⟩,Z3412,(R Z5594 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5737 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1063 u5 5),(R (R Z6997 u34 34) u98 98),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2374,(R (R (R Z7691 u34 34) u94 94) u98 98),Z2374,Z2374⟩,Z3545⟩,⟨⟨(R u72 Z400 72),(R (R (R Z6496 u34 34) u94 94) u98 98),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1212,Z7196,Z1212,Z1212⟩,(R u100 Z2681 100),Z4938⟩,⟨⟨Z647,Z6792,Z647,Z647⟩,⟨Z1455,(R (R Z7360 u34 34) u98 98),Z1455,Z1455⟩,(R u121 Z2976 121),Z5074⟩,⟨⟨Z789,Z6905,Z789,Z789⟩,⟨(R u100 Z1853 100),(R (R Z7526 u34 34) u98 98),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3266,Z5405⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5850 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1098,Z7033,Z1098,Z1098⟩,⟨(R (R (R Z2432 u103 103) u109 109) u112 112),(R (R Z7740 u34 34) u98 98),(R (R (R Z2432 u103 103) u109 109) u112 112),(R (R (R Z2432 u103 103) u109 109) u112 112)⟩,Z3647⟩,⟨⟨Z482,(R (R Z6562 u34 34) u98 98),Z482,Z482⟩,⟨(R Z1249 u120 120),Z7231,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2753,Z4964⟩,⟨⟨Z682,Z6815,Z682,Z682⟩,⟨Z1508,Z7397,Z1508,Z1508⟩,Z3073,(R Z5120 u112 112)⟩,⟨⟨(R u1 Z836 1),Z6926,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z2139 u34 34),(R Z7586 u94 94),(R Z2139 u34 34),(R Z2139 u34 34)⟩,Z3282,Z5452⟩⟩,⟨⟨⟨(R u100 (R u72 Z185 72) 100),Z6038,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1115,(R (R Z7097 u34 34) u98 98),Z1115,Z1115⟩,⟨(R u121 (R u117 Z2532 117) 121),(R (R Z7763 u34 34) u98 98),(R u121 (R u117 Z2532 117) 121),(R u121 (R u117 Z2532 117) 121)⟩,Z3799⟩,⟨⟨Z510,Z6727,Z510,Z510⟩,⟨(R Z1358 u94 94),Z7277,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u117 Z2847 117),(R Z5008 u120 120)⟩,⟨⟨Z715,(R (R Z6841 u34 34) u98 98),Z715,Z715⟩,⟨(R u91 Z1584 91),(R (R Z7447 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z3138 121),Z5193⟩,⟨⟨Z931,Z6947,Z931,Z931⟩,⟨Z2198,Z7623,Z2198,Z2198⟩,Z3357,(R Z5535 u112 112)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z6254 u34 34) u98 98),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1183,(R (R Z7136 u34 34) u98 98),Z1183,Z1183⟩,⟨Z2644,Z7832,Z2644,Z2644⟩,Z4904⟩,⟨⟨Z582,Z6766,Z582,Z582⟩,⟨(R u27 Z1397 27),Z7325,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2933 121),(R Z5043 u120 120)⟩,⟨⟨Z765,Z6873,Z765,Z765⟩,⟨(R Z1654 u94 94),Z7489,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z3208 u94 94),(R (R Z5294 u112 112) u120 120)⟩,⟨⟨Z1005,(R (R Z6972 u34 34) u98 98),Z1005,Z1005⟩,⟨Z2233,Z7653,Z2233,Z2233⟩,Z3441,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z7002,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R (R Z7695 u34 34) u94 94) u98 98),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3564⟩,⟨⟨(R u1 Z424 1),(R (R Z6542 u34 34) u98 98),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1222 u8 8),Z7201,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u100 Z2693 100),Z4947⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6796 u34 34) u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1494 u94 94),Z7369,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u121 Z2980 121),Z5089⟩,⟨⟨(R Z798 u8 8),Z6910,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u100 Z1864 100),(R (R Z7530 u34 34) u98 98),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z3270,Z5419⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1103,Z7050,Z1103,Z1103⟩,⟨Z2438,(R (R Z7751 u34 34) u98 98),Z2438,Z2438⟩,Z3712⟩,⟨⟨Z491,Z6684,Z491,Z491⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7241 u94 94),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u117 Z2784 117),Z4973⟩,⟨⟨Z686,Z6820,Z686,Z686⟩,⟨Z1512,Z7416,Z1512,Z1512⟩,Z3091,(R Z5134 u120 120)⟩,⟨⟨(R u65 Z868 65),Z6932,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z2150,(R (R Z7592 u34 34) u98 98),Z2150,Z2150⟩,Z3294,(R Z5460 u120 120)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z6058 u94 94),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1134,Z7111,Z1134,Z1134⟩,⟨Z2574,(R (R Z7767 u34 34) u98 98),Z2574,Z2574⟩,Z3824⟩,⟨⟨(R u91 Z544 91),Z6748,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z7287,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2864,Z5021⟩,⟨⟨(R Z723 u94 94),(R (R Z6845 u34 34) u98 98),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1591 91),(R (R Z7451 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z3158,(R Z5204 u120 120)⟩,⟨⟨Z935,Z6952,Z935,Z935⟩,⟨Z2207,Z7629,Z2207,Z2207⟩,Z3376,(R Z5552 u112 112)⟩⟩,⟨⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z6361 u34 34) u98 98),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1196,Z7168,Z1196,Z1196⟩,⟨Z2648,Z7846,Z2648,Z2648⟩,Z4908⟩,⟨⟨Z612,Z6772,Z612,Z612⟩,⟨(R u91 Z1421 91),Z7336,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2940 121),(R Z5051 u120 120)⟩,⟨⟨Z771,Z6879,Z771,Z771⟩,⟨Z1765,(R (R Z7502 u34 34) u98 98),Z1765,Z1765⟩,Z3219,(R Z5320 u112 112)⟩,⟨⟨Z1018,Z6978,Z1018,Z1018⟩,⟨Z2242,Z7667,Z2242,Z2242⟩,Z3447,(R Z5648 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23199 ok23199)
