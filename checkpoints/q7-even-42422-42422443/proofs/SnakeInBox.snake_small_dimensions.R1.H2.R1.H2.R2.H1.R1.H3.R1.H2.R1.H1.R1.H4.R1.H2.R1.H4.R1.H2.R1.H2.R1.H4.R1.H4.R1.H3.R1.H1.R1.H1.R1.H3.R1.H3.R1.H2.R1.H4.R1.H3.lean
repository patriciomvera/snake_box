import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s35661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 6641602572536254922782) (lf 1351843) (lf 1351843)) (node (lf 139100905971885) (lf 108863664291910) (lf 139100905971885) (lf 139100905971885)) (node (lf 66527500738601) (lf 738675008532152346) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 110512261177481) (lf 3211625) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 7084387492795500675124) (lf 101716168319113) (lf 101716168319113)) (node (lf 680003) (lf 693629115579973640) (lf 680003) (lf 680003)) (node (lf 70926083956785) (lf 6936768495413189017636) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10671546503) (lf 810733704497758236) (lf 10671546503) (lf 10671546503)) (node (lf 35737416605737) (lf 9298194964217533874272) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 720660604922314764) (lf 52232641470535) (lf 52232641470535)) (node (lf 2072701) (lf 999902477678247996) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454287) (lf 963880281621315608) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543157) (lf 140746078707724) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 1153049056546455564) (lf 70925010329633) (lf 70925010329633)) (lf 141304224751841))) (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 7896161319033439420456) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575611) (lf 127551335628880) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803301) (lf 1044919782925271066) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 25840603750407) (lf 3424627) (lf 25840603750407) (lf 25840603750407)) (node (lf 102266259734690) (lf 1117002671636545600) (lf 102266259734690) (lf 102266259734690)) (node (lf 126458200129735) (lf 738665111853760520) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056371) (lf 9445624768634053771300) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 963862688898400296) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607889) (lf 74770213339144) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120868889) (lf 87967104499724) (lf 8120868889) (lf 8120868889)) (node (lf 140754468946164) (lf 8560289158177139441734) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 122606352326807) (lf 6346391615862070296604) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622825) (lf 1153019920428040206) (lf 16711622825) (lf 16711622825)) (node (lf 17181712544) (lf 6493992582353198022670) (lf 17181712544) (lf 17181712544)) (lf 3227913))) (node (node (node (lf 1543577607) (lf 3244369) (lf 1543577607) (lf 1543577607)) (node (lf 15503532199) (lf 9150666016837537234984) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 122053039210547) (lf 35738221944865) (lf 35738221944865)) (node (lf 68727060930667) (lf 738678307067035680) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 87970662170760) (lf 3539327) (lf 87970662170760) (lf 87970662170760)) (node (lf 11879686309) (lf 9298276011418640646208) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 9445579717244617195528) (lf 5436465223) (lf 5436465223)) (node (lf 16443547861) (lf 846773493143404592) (lf 16443547861) (lf 16443547861))) (node (node (lf 837756402579759250) (lf 1080969473349779520) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538930286629) (lf 135799215603724) (lf 33538930286629) (lf 33538930286629)) (node (lf 12839366271999406669852) (lf 96762392346636) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114587327) (lf 1044957166320730204) (lf 17114587327) (lf 17114587327))) (node (node (lf 53328528793625) (lf 9297933718055750565916) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026805) (lf 792723697793630244) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418583777378) (lf 8560136005003482988558) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3195157))) (node (node (node (lf 13356032135) (lf 3162463) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 8855401020266358947884) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557171361) (lf 1152996279987568648) (lf 106115557171361) (lf 106115557171361)) (node (lf 17047617766) (lf 891800694397911072) (lf 17047617766) (lf 17047617766))) (node (node (lf 10182981046451145162756) (lf 1080969471201927232) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819243183) (lf 1135039060915486832) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 999873891315466248) (lf 14295916691) (lf 14295916691)) (node (lf 8121032761) (lf 1153018270220779568) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214830093) (lf 1117024658647875696) (lf 2214830093) (lf 2214830093)) (node (lf 93696104730989123072213014) (lf 12013142028) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 1044943972181000204) (lf 140202699579551) (lf 140202699579551)) (lf 70926889525345)) (node (node (lf 106113677893777) (lf 1008916278163537948) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570810925) (lf 96763197677616) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257891) (lf 1152999578523107342) (lf 15638257891) (lf 15638257891)) (lf 3326241)))) (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1008916278297755678) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401632412) (lf 108863664521286) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13282160193960349040680) (lf 8560081968405024210970) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7379454313395251101828) (lf 3178861) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 9298023803242437673012) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646725) (lf 6493974564656153624584) (lf 1646725) (lf 1646725)) (node (lf 17248952497) (lf 8191147092427720228900) (lf 17248952497) (lf 17248952497))) (node (node (lf 1253401) (lf 954848892573876252) (lf 1253401) (lf 1253401)) (node (lf 11215908654132681343016) (lf 9298276029010826690656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553951382) (lf 891797393312530444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732019261) (lf 9445732868219250393148) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52229017165839) (lf 1135017067461705752) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543129) (lf 806234502782550030) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313297) (lf 7305604285601620901902) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506746634698944))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 8265105207707556298792) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 7986839632) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803241) (lf 1044919782925369370) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593105864873598986) (lf 3424633) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12483674274) (lf 8412724209487914467392) (lf 12483674274) (lf 12483674274)) (node (lf 126458200121478) (lf 7305703361494888349704) (lf 126458200121478) (lf 126458200121478)) (node (lf 8121131109) (lf 90167201890340) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635278472) (lf 864785696119324716) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497320592) (lf 806222407751811080) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376104027) (lf 1153009474127265804) (lf 6376104027) (lf 6376104027)) (node (lf 140754468896956) (lf 9445777909713082318918) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 87421577519247) (lf 7822176177757792567324) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638710399003) (lf 135800021549082) (lf 34638710399003) (lf 34638710399003)) (node (lf 106993846205060452603936802) (lf 738668410388643854) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3178765))) (node (node (node (lf 2617368583) (lf 3162451) (lf 2617368583) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 6862999537914772619308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862534689) (lf 639585914816921608) (lf 70922862534689) (lf 70922862534689)) (node (lf 68726792478765) (lf 8191147090228696973344) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96767761850504) (lf 94567664214060) (lf 96767761850504) (lf 96767761850504)) (node (lf 103365905588388) (lf 1008923977697722454) (lf 103365905588388) (lf 103365905588388)) (node (lf 5302181903) (lf 891787500258377736) (lf 5302181903) (lf 5302181903)) (node (lf 1040503) (lf 891809489417191472) (lf 1040503) (lf 1040503))) (node (node (lf 102265185853586) (lf 123158725263456) (lf 102265185853586) (lf 102265185853586)) (node (lf 7852171301) (lf 87968916439052) (lf 7852171301) (lf 7852171301)) (node (lf 1826911) (lf 96764271394828) (lf 1826911) (lf 1826911)) (node (lf 70927023841393) (lf 1153049056546455644) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10625756950164884652056) (lf 6862999529118679597084) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064504365) (lf 90165322604580) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474425509) (lf 8191246159524894654478) (lf 128108474425509) (lf 128108474425509)) (lf 3277079))) (node (node (node (lf 1188963496369373188) (lf 3342687) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 57728185999369) (lf 9150666019036560490540) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197728417) (lf 6936615357632695353352) (lf 141300197728417) (lf 141300197728417)) (node (lf 139654084739246) (lf 87968178634784) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 10182981059645553180676) (lf 1080987063388209219) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12819226767) (lf 9150548947436481200212) (lf 12819226767) (lf 12819226767)) (node (lf 6241820755) (lf 693632409685573644) (lf 6241820755) (lf 6241820755)) (node (lf 9445854497302812360888) (lf 9445777897618454413360) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521677) (lf 1144050654458658936) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515671) (lf 7986708492) (lf 1515671) (lf 1515671)) (node (lf 1144037465621446814) (lf 122052099571724) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926621089857)) (node (node (lf 123708011454609) (lf 8855392004271011168284) (lf 123708011454609) (lf 123708011454609)) (node (lf 95509714830349899919687724) (lf 1044933531652653104) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504007367) (lf 9445777878926756741134) (lf 15504007367) (lf 15504007367)) (lf 3227941)))) (node (node (node (node (lf 548871) (lf 3522871) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608610) (lf 8264925063722461151272) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 7986708560) (lf 4362592287) (lf 4362592287)) (node (lf 136904835916005) (lf 846761398515499034) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 106507) (lf 3342701) (lf 106507) (lf 106507)) (node (lf 8560118009301034123428) (lf 9298239976024551850036) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 8191075019440519381000) (lf 1630279) (lf 1630279)) (node (lf 111830139851395718072385586) (lf 846766895268331556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797321) (lf 1144000076923781148) (lf 2214797321) (lf 2214797321)) (node (lf 11216124835161333661736) (lf 9150621013826612281444) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510272597) (lf 1044919782924828684) (lf 6510272597) (lf 6510272597)) (node (lf 70926889492541) (lf 999907975236288582) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52231030431759) (lf 9150539907251877609496) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953526453) (lf 78070694699022) (lf 12953526453) (lf 12953526453)) (node (lf 6510223393) (lf 6051252710184853962766) (lf 6510223393) (lf 6510223393)) (lf 3195139))) (node (node (node (lf 106501) (lf 3227975) (lf 106501) (lf 106501)) (node (lf 8412526037914533249156) (lf 8855446054063609479208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 140746079264848) (lf 17114325151) (lf 17114325151)) (node (lf 8855486620552901755048) (lf 999883786920116250) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 86871083442310) (lf 3375485) (lf 86871083442310) (lf 86871083442310)) (node (lf 59926672416805) (lf 9298167925027583557696) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012041) (lf 8560081958509419560968) (lf 15638012041) (lf 15638012041)) (node (lf 7852564533) (lf 90167201988644) (lf 7852564533) (lf 7852564533))) (node (node (lf 85231410240267290920763402) (lf 1135001673762045996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483379) (lf 98415418146824) (lf 483379) (lf 483379)) (node (lf 6107586587) (lf 90165322481676) (lf 6107586587) (lf 6107586587)) (node (lf 14093889002893577273406) (lf 7248511056) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 122608365592719) (lf 9150341751067296202780) (lf 122608365592719) (lf 122608365592719)) (node (lf 105016045559963) (lf 135800424103968) (lf 105016045559963) (lf 105016045559963)) (node (lf 126459139874978) (lf 792711605111881742) (lf 126459139874978) (lf 126459139874978)) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3227993) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 9297969755648862617644) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268288176160) (lf 792708304429219848) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13429788193594314408036) (lf 846764696245076000) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812127763) (lf 131951059927107) (lf 1812127763) (lf 1812127763)) (node (lf 1360121175547961382) (lf 1080987069293920352) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 184724396580942) (lf 1044909887320621064) (lf 184724396580942) (lf 184724396580942)) (node (lf 2089207) (lf 96763197915184) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477275) (lf 136352864796792) (lf 33537319477275) (lf 33537319477275)) (node (lf 846777897163571364) (lf 96760446189580) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105785658228184424664186958) (lf 103360267517964) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023808609) (lf 1153049056546488424) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357631633) (lf 7084387479601361141788) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570860077) (lf 90166127910948) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 78071500242958) (lf 16443547813) (lf 16443547813)) (lf 3277083))) (node (node (node (lf 92919001325703) (lf 3391845) (lf 92919001325703) (lf 92919001325703)) (node (lf 89464347826477860678565896) (lf 8265006131814288850990) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197630113) (lf 8190993954647226564616) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129722695761) (lf 87968178733088) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838725143) (lf 109961364504600) (lf 5838725143) (lf 5838725143)) (node (lf 12819226767) (lf 8855446079352376918102) (lf 12819226767) (lf 12819226767)) (node (lf 761941) (lf 846754799297871884) (lf 761941) (lf 761941)) (node (lf 8523849851) (lf 8560181066288524214332) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241624093) (lf 6346436649659320827928) (lf 6241624093) (lf 6241624093)) (node (lf 1564839) (lf 135804584968204) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 122052099670028) (lf 53332690051153) (lf 53332690051153)) (lf 116061638510497148122693696)) (node (node (lf 8265006124671624773776) (lf 9371954881531346681884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557187757) (lf 103366106153020) (lf 106115557187757) (lf 106115557187757)) (node (lf 62129454243941) (lf 720660608143589402) (lf 62129454243941) (lf 62129454243941)) (lf 3424553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195197) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 1035937876733116456) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341883) (lf 122053777408080) (lf 8523341883) (lf 8523341883)) (node (lf 132506789404841) (lf 8560181047596826542106) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206988890263601156) (lf 3482023) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8560118009301034107016) (lf 9298276008120105762874) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027736550504384708614) (lf 6493992579054663139336) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007251) (lf 891802891542118436) (lf 2007251) (lf 2007251))) (node (node (lf 2214797321) (lf 774711504548495400) (lf 2214797321) (lf 2214797321)) (node (lf 132503030833321) (lf 9298276037806919712880) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510272537) (lf 792721498568917004) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792889672658419772) (lf 999907975236386886) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357615247) (lf 8855446045267516456984) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526441) (lf 98415820898318) (lf 12953526441) (lf 12953526441)) (node (lf 17181712606) (lf 720654011879129102) (lf 17181712606) (lf 17181712606)) (lf 3547567))) (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 8855464068462118993960) (lf 6912548903) (lf 6912548903)) (node (lf 35738356162593) (lf 122053777408092) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315742819) (lf 738678305187987488) (lf 7315742819) (lf 7315742819))) (node (node (lf 88520417992841) (lf 3383707) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538124849165) (lf 9298194946625347829824) (lf 33538124849165) (lf 33538124849165)) (node (lf 647179) (lf 846751502910849032) (lf 647179) (lf 647179)) (node (lf 16712114357) (lf 1044925280752042020) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897410068490) (lf 109963243552820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532083) (lf 1153019920025387016) (lf 1532083) (lf 1532083)) (node (lf 53332555767837) (lf 90167201529868) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249067231) (lf 1153043558988234832) (lf 17249067231) (lf 17249067231))) (node (node (lf 8191210140627843104910) (lf 6862963500321660567580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325083) (lf 87968178397216) (lf 12819325083) (lf 12819325083)) (node (lf 64328745951333) (lf 792711606990929934) (lf 64328745951333) (lf 64328745951333)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3244381) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 9298023798844391161900) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421857) (lf 74772964802568) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788193594314358828) (lf 9445579730438756728864) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 945853788618670227) (lf 1080950779504255006) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702671) (lf 1117018065336205412) (lf 11879702671) (lf 11879702671)) (node (lf 184725470445649) (lf 1044909887320719368) (lf 184725470445649) (lf 184725470445649)) (node (lf 8121131113) (lf 1153018270220681264) (lf 8121131113) (lf 8121131113))) (node (node (lf 6241361947) (lf 1080987065535823968) (lf 6241361947) (lf 6241361947)) (node (lf 1098981675319574692) (lf 108856349188108) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 105785658228184424395685918) (lf 1153024867290284044) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023611969)) (node (node (lf 106113677910161) (lf 8855301932278463594524) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221912093) (lf 96762392371248) (lf 35738221912093) (lf 35738221912093)) (node (lf 57731273252903) (lf 1152999578523009038) (lf 57731273252903) (lf 57731273252903)) (lf 3178785))) (node (node (node (lf 92919001325701) (lf 3424615) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289447) (lf 8265105211006091182126) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595480224) (lf 6051225685288554807304) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129722499121) (lf 9445732852826087604256) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893319) (lf 1143997877900525592) (lf 10268893319) (lf 10268893319)) (node (lf 62125695688749) (lf 8855473100950141190230) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151175) (lf 999877188910170124) (lf 5839151175) (lf 5839151175)) (node (lf 8255266875) (lf 999902477678149692) (lf 8255266875) (lf 8255266875))) (node (node (lf 103364831715482) (lf 7084360455804573614104) (lf 103364831715482) (lf 103364831715482)) (node (lf 2023591) (lf 7248175116) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 1044957166320730124) (lf 8657838175) (lf 8657838175)) (lf 141304359002337)) (node (node (lf 2617548835) (lf 9298239962830412316700) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021021) (lf 1153024867290284083) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454243881) (lf 738675006653104154) (lf 62129454243881) (lf 62129454243881)) (lf 3506479))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 9297933719155262193694) (lf 15235063971) (lf 15235063971)) (node (lf 139100905906333) (lf 135802974240838) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642281) (lf 7305703371390492999706) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261243017) (lf 3228009) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 8264979113515059462196) (lf 128105521160357) (lf 128105521160357)) (node (lf 811075) (lf 8559982879317617229832) (lf 811075) (lf 811075)) (node (lf 13577380161131920359472) (lf 7305703376888051138596) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14429708439) (lf 837755302262030364) (lf 14429708439) (lf 14429708439)) (node (lf 62125695672361) (lf 9150666047623862812768) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 738675003700232204) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926889607277) (lf 1044938474623041596) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 52229017165851) (lf 1008916277895102488) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825639465) (lf 140749501890572) (lf 3825639465) (lf 3825639465)) (node (lf 6510321745) (lf 140746079174668) (lf 6510321745) (lf 6510321745)) (lf 141304224686273))) (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 8265096200508301541416) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 135805256138832) (lf 12953575599) (lf 12953575599)) (node (lf 132506789388457) (lf 84669643751450) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448981879698046982) (lf 3473779) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11678351522) (lf 1144024269400817728) (lf 11678351522) (lf 11678351522)) (node (lf 117661167575174) (lf 8191093033839028895752) (lf 117661167575174) (lf 117661167575174)) (node (lf 1859795) (lf 90166128148516) (lf 1859795) (lf 1859795))) (node (node (lf 87971199107208) (lf 1008898685172187176) (lf 87971199107208) (lf 87971199107208)) (node (lf 7084346957107568115856) (lf 98415417589768) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120967193) (lf 999887084514967564) (lf 8120967193) (lf 8120967193)) (node (lf 1153060609606975676) (lf 999907976175927366) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 105014166282383) (lf 8412426952121298173980) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622809) (lf 1112497969947000858) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 6936714440123032567822) (lf 6913040483) (lf 6913040483)) (lf 3260681))) (node (node (node (lf 2617319431) (lf 3260753) (lf 2617319431) (lf 2617319431)) (node (lf 15503515811) (lf 9298239969427482083368) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567473) (lf 122053777522782) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129722712109) (lf 9445471644047699640352) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 96766755192968) (lf 3277185) (lf 96766755192968) (lf 96766755192968)) (node (lf 12685025453) (lf 9372062987713613070400) (lf 12685025453) (lf 12685025453)) (node (lf 6376005711) (lf 891787498379329544) (lf 6376005711) (lf 6376005711)) (node (lf 16443547829) (lf 846773494217146416) (lf 16443547829) (lf 16443547829))) (node (node (lf 86871888846994) (lf 1116998270368809024) (lf 86871888846994) (lf 86871888846994)) (node (lf 3825639461) (lf 98416625664012) (lf 3825639461) (lf 3825639461)) (node (lf 12839492374438441861148) (lf 96763197653004) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445881521099733975230) (lf 122053039210588) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293663) (lf 9371720694350722990108) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026797) (lf 806241101328810020) (lf 35738222026797) (lf 35738222026797)) (node (lf 107598678076773038304280612) (lf 9445579720543152078862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227925))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (node (lf 31339370061833) (lf 9150593961442522431532) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728441) (lf 5903597689503081414664) (lf 141300197728441) (lf 141300197728441)) (node (lf 139654084739246) (lf 87967104892960) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 10182981059645553180690) (lf 131954818023435) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11879702671) (lf 1144050658216755320) (lf 11879702671) (lf 11879702671)) (node (lf 14430134419) (lf 1044909887589253128) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 8560289146082511536176) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 4093911069) (lf 1135039057157390448) (lf 4093911069) (lf 4093911069)) (node (lf 1515699) (lf 16576544780) (lf 1515699) (lf 1515699)) (node (lf 139653010940118) (lf 108858899480588) (lf 139653010940118) (lf 139653010940118)) (lf 70926889525313)) (node (node (lf 123705863938193) (lf 1080973872201596956) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570810909) (lf 98418102599728) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108608643271) (lf 8560289127390813863950) (lf 128108608643271) (lf 128108608643271)) (lf 3391779)))) (node (node (node (node (lf 90119) (lf 3408183) (lf 90119) (lf 90119)) (node (lf 24741763391523) (lf 1080973872335814686) (lf 24741763391523) (lf 24741763391523)) (node (lf 9298023808193998979228) (lf 135802974470214) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13282196226605860044840) (lf 792718204060696602) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 1080973873812209716) (lf 128104984289417) (lf 128104984289417)) (node (lf 15369674953) (lf 6936696422425988169736) (lf 15369674953) (lf 15369674953)) (node (lf 141303419314353) (lf 8560081973902582349860) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 204823) (lf 1008892088102420508) (lf 204823) (lf 204823)) (node (lf 11216124826914795126824) (lf 9372063005305799114848) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108003719927611542) (lf 84667764260876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889558125) (lf 9445777904215524180028) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 17044242358287) (lf 1144024266716463128) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120705081) (lf 806241099852414990) (lf 8120705081) (lf 8120705081)) (node (lf 53332555735073) (lf 693632413309550606) (lf 53332555735073) (lf 53332555735073)) (lf 9482770504547611443392))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 8855401018067335692328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 16576774224) (lf 17114325179) (lf 17114325179)) (node (lf 132506789159081) (lf 84669643849754) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81605370723245044522893318) (lf 3449251) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1417261) (lf 8486511185782886891584) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 792708306576998408) (lf 15638012103) (lf 15638012103)) (node (lf 8121131061) (lf 1153011673150914596) (lf 8121131061) (lf 8121131061))) (node (node (lf 101165808427144) (lf 109962706681900) (lf 101165808427144) (lf 101165808427144)) (node (lf 8855301943827497287824) (lf 806241099449761800) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8255152219) (lf 792723697592205324) (lf 8255152219) (lf 8255152219)) (node (lf 2089087) (lf 1153030364848816198) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 8264898035527627112476) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751533025091634) (lf 87966299349024) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15504023779) (lf 8191093037137563779086) (lf 15504023779) (lf 15504023779)) (lf 3195149))) (node (node (node (lf 4764852231) (lf 3195219) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 7084360466799689891884) (lf 1384489) (lf 1384489)) (node (lf 70922862469153) (lf 693629111150673928) (lf 70922862469153) (lf 70922862469153)) (node (lf 68727060930661) (lf 8560081971703559094304) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 105562780491840) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 1080981571735781462) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 9445624753240890982408) (lf 6375989263) (lf 6375989263)) (node (lf 974951) (lf 8191246178216592326704) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 125357748519012) (lf 1286173) (lf 1286173)) (node (lf 93091568025198314593337380) (lf 90163376324620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690001951) (lf 1153018270220419084) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841377) (lf 140746079174748) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10625756967207516225564) (lf 7084360458003596869660) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33539064504349) (lf 98417297195044) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789605) (lf 8560181040999756775438) (lf 15369789605) (lf 15369789605)) (lf 3162395))) (node (node (node (lf 1188972292462395396) (lf 3514795) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 89464347826477860678582308) (lf 9298239971626505338924) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115288670369) (lf 7305550239107557474312) (lf 106115288670369) (lf 106115288670369)) (node (lf 17047535790) (lf 1153009474127659040) (lf 17047535790) (lf 17047535790))) (node (node (lf 2080579607) (lf 702645114417414168) (lf 2080579607) (lf 2080579607)) (node (lf 1564847) (lf 8855446078252865290324) (lf 1564847) (lf 1564847)) (node (lf 696403) (lf 720654007852449804) (lf 696403) (lf 696403)) (node (lf 1153058410315284664) (lf 891816085681651772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384602653) (lf 1144052853481914492) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023609) (lf 16576643084) (lf 2023609) (lf 2023609)) (node (lf 139652943757470) (lf 127550328799244) (lf 139652943757470) (lf 139652943757470)) (lf 70926620958785)) (node (node (lf 7084274890716363292816) (lf 8855446047466539712540) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 95509714830349899919622172) (lf 98418102730800) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15503777959) (lf 6051252716781923729434) (lf 15503777959) (lf 15503777959)) (lf 3260709)))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8265006128515753967656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 16576643152) (lf 8523358271) (lf 8523358271)) (node (lf 128108608659625) (lf 891797393983979546) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 122891) (lf 3285391) (lf 122891) (lf 122891)) (node (lf 8560081976655523119240) (lf 8265006138411358617658) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12027736550504854511682) (lf 8560009900915381501960) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2023669) (lf 846766896073637924) (lf 2023669) (lf 2023669))) (node (node (lf 270361) (lf 756691608480841758) (lf 270361) (lf 270361)) (node (lf 106114751783057) (lf 9150666049822886068324) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120885333) (lf 84669643309068) (lf 8120885333) (lf 8120885333)) (node (lf 70926889361469) (lf 1044943972181082182) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 86441664369572614550798358) (lf 8265105198911463276568) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 98415820800014) (lf 12416622761) (lf 12416622761)) (node (lf 8657838113) (lf 6936696425724523053070) (lf 8657838113) (lf 8657838113)) (lf 3227907))) (node (node (node (lf 2483134469) (lf 3260743) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 9150593959243499175976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588751483038) (lf 140754065293392) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9150634525732254580904) (lf 9445777885523826507802) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95667176464518) (lf 3416479) (lf 95667176464518) (lf 95667176464518)) (node (lf 33538393350157) (lf 9371954901322555981888) (lf 33538393350157) (lf 33538393350157)) (node (lf 127556839325832) (lf 792708308456046600) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980582645) (lf 1153011673151012900) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590831888008332066826) (lf 864786795630952494) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417827) (lf 135798813589512) (lf 417827) (lf 417827)) (node (lf 8255135771) (lf 90166127788044) (lf 8255135771) (lf 8255135771)) (node (lf 14093889002893308837950) (lf 140746079043664) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7010483411371519295630) (lf 9297915703657241051164) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107355) (lf 87967104655392) (lf 12685107355) (lf 12685107355)) (node (lf 1876069) (lf 792711605917188110) (lf 1876069) (lf 1876069)) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3277145) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128487) (lf 7084387488397454164012) (lf 57727649128487) (lf 57727649128487)) (node (lf 96718788228421268019740704) (lf 846751500762972168) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13429734148749317144620) (lf 846764697050382368) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5570256915) (lf 1035913683047833628) (lf 5570256915) (lf 5570256915)) (node (lf 11142112670088899641358) (lf 1117015866312949856) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 184725470322766) (lf 74774039101448) (lf 184725470322766) (lf 184725470322766)) (node (lf 2023655) (lf 999895880608383024) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521691) (lf 138551888052348) (lf 51129505521691) (lf 51129505521691)) (node (lf 9002857885867424759972) (lf 98418102239244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105784551419033653416149022) (lf 999902477677985804) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808577)) (node (node (lf 106113677910173) (lf 9297996768450533867548) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977645) (lf 90167940186148) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099005867797004452) (lf 999877188910710798) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408159))) (node (node (node (lf 110511187370119) (lf 3457381) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 1008916279371497518) (lf 92919941079177) (lf 92919941079177)) (node (lf 7121298999747529801888) (lf 8559928836122088685576) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129722695729) (lf 1153009474127757344) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84023517438318590189256710) (lf 1008889889079164952) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 9150593984532266614870) (lf 1450033) (lf 1450033)) (node (lf 16376307922) (lf 891790796242665484) (lf 16376307922) (lf 16376307922)) (node (lf 8389615723) (lf 891816087560699964) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 900812294651707416) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564823) (lf 127550328561676) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 127550328897548) (lf 70925010329693) (lf 70925010329693)) (lf 116061638510494949099438144)) (node (node (lf 8265006124671624741008) (lf 8855473069064303984668) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399665325) (lf 103362079621180) (lf 103916399665325) (lf 103916399665325)) (node (lf 66527500755045) (lf 720660608948895770) (lf 66527500755045) (lf 66527500755045)) (lf 3359023)))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 1106053) (lf 1106053)) (node (lf 125905424130211) (lf 1080973873006903336) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228243487) (lf 135804584968272) (lf 4228243487) (lf 4228243487)) (node (lf 136904835915977) (lf 891797395863027738) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1206988891270258698) (lf 3539313) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12550791341) (lf 963880284305670208) (lf 12550791341) (lf 12550791341)) (node (lf 98531217821735768159698950) (lf 6936714436824497684488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056439) (lf 891802892347424804) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 783718703803252776) (lf 3825475609) (lf 3825475609)) (node (lf 106114751766673) (lf 9372063014101892137072) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120885273) (lf 846764694902669324) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658288700) (lf 1044943972181180486) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014166282395) (lf 9150593950447406153752) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526425) (lf 1044933529370951694) (lf 12953526425) (lf 12953526425)) (node (lf 15101313184) (lf 8191075022739054264334) (lf 15101313184) (lf 15101313184)) (lf 3383707))) (node (node (node (lf 1351813) (lf 3342667) (lf 1351813) (lf 1351813)) (node (lf 3154436131) (lf 9150611973642008690728) (lf 3154436131) (lf 3154436131)) (node (lf 70922862583857) (lf 135804584968284) (lf 70922862583857) (lf 70922862583857)) (node (lf 8255283307) (lf 738678305993293856) (lf 8255283307) (lf 8255283307))) (node (node (lf 97316511015049) (lf 3408255) (lf 97316511015049) (lf 97316511015049)) (node (lf 59927477723173) (lf 9150666030031676768320) (lf 59927477723173) (lf 59927477723173)) (node (lf 876611) (lf 8191201120230085984264) (lf 876611) (lf 876611)) (node (lf 16980549861) (lf 9445777891021384646692) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008792731) (lf 1080962876280012852) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466531) (lf 78068748238860) (lf 1466531) (lf 1466531)) (node (lf 68725987057693) (lf 1153011673150554124) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249067199) (lf 127550597431376) (lf 17249067199) (lf 17249067199))) (node (node (lf 8191210140627843072142) (lf 7084324429206577840156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16845856923) (lf 98417028988960) (lf 16845856923) (lf 16845856923)) (node (lf 59930430971941) (lf 7305757407988951777294) (lf 59930430971941) (lf 59930430971941)) (lf 3260687))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128485) (lf 1008916279237279788) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691323553) (lf 999873890375270408) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114734823) (lf 891800692518862880) (lf 17114734823) (lf 17114734823))) (node (node (lf 3557007385) (lf 864783491928686632) (lf 3557007385) (lf 3557007385)) (node (lf 1450159) (lf 1080990367828803686) (lf 1450159) (lf 1450159)) (node (lf 5839167571) (lf 74774039199752) (lf 5839167571) (lf 5839167571)) (node (lf 8658034793) (lf 999895880608481328) (lf 8658034793) (lf 8658034793))) (node (node (lf 33537051025421) (lf 1117015862554853472) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 108863664209932) (lf 516153) (lf 516153)) (node (lf 140202833862871) (lf 108857020432396) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590897)) (node (node (lf 123705863954577) (lf 9150449837458353291292) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311917) (lf 98418102501424) (lf 68723839311917) (lf 68723839311917)) (node (lf 13208400238713586335814) (lf 999877188910809102) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3211553))) (node (node (node (lf 110511187370117) (lf 3457383) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402121) (lf 8855446057362144362542) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933327044768) (lf 6493947543058389352456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084153425) (lf 1044923081728786464) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14429659287) (lf 711654512695427100) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 9150666042126304673878) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376054855) (lf 1044913185854963724) (lf 6376054855) (lf 6376054855)) (node (lf 17114833147) (lf 1044938474622943292) (lf 17114833147) (lf 17114833147))) (node (node (lf 12617752730) (lf 8264952076524132401176) (lf 12617752730) (lf 12617752730)) (node (lf 2023575) (lf 12013371404) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 122053039210508) (lf 6510338081) (lf 6510338081)) (lf 141304358969585)) (node (node (lf 6644080675) (lf 9298275991627431346204) (lf 6644080675) (lf 6644080675)) (node (lf 106115557138605) (lf 1153024870713393212) (lf 106115557138605) (lf 106115557138605)) (node (lf 66527500754985) (lf 738675007458410522) (lf 66527500754985) (lf 66527500754985)) (lf 3522863))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 9371720695450234617886) (lf 1368227) (lf 1368227)) (node (lf 7084401006900703232156) (lf 999907980940656710) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13282196226605860044900) (lf 792718202181648410) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 900825490670485556) (lf 128104447385737) (lf 128104447385737)) (node (lf 1745097) (lf 693629116653715464) (lf 1745097) (lf 1745097)) (node (lf 17248952553) (lf 792723699739787300) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429642887) (lf 864776900026302492) (lf 14429642887) (lf 14429642887)) (node (lf 62126769446957) (lf 9298240000213807661152) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976533143) (lf 792718200033984524) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926889607261) (lf 103361341521980) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 18144022421519) (lf 1080973871933161496) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639541) (lf 140754065293324) (lf 8120639541) (lf 8120639541)) (node (lf 8657838173) (lf 6051225688587089690638) (lf 8657838173) (lf 8657838173)) (lf 9482770506747171700928))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 9150539916047970631720) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 7248412723) (lf 12953575583) (lf 12953575583)) (node (lf 136904835899561) (lf 1153006175592775706) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593097067773902854) (lf 3539315) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12483674284) (lf 8265096213702441074752) (lf 12483674284) (lf 12483674284)) (node (lf 126457260597382) (lf 738665112927502344) (lf 126457260597382) (lf 126457260597382)) (node (lf 9224480056518695862450) (lf 999889283538616356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101165808427158) (lf 1080956279210246184) (lf 101165808427158) (lf 101165808427158)) (node (lf 8855301943827497320616) (lf 74774776741896) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1549291054145634328) (lf 1044923081459761164) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 140754468946108) (lf 9445732873716808532038) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 122606352326799) (lf 6420223628153316507676) (lf 122606352326799) (lf 122606352326799)) (node (lf 9150449853405299277976) (lf 84670381948954) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7181492323) (lf 7305649321597894688782) (lf 7181492323) (lf 7181492323)) (lf 3293449))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 9298275998224501112872) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567457) (lf 127555362193512) (lf 70922862567457) (lf 70922862567457)) (node (lf 68726792478821) (lf 792721500716531744) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 96767761850510) (lf 3309953) (lf 96767761850510) (lf 96767761850510)) (node (lf 12684992677) (lf 9372081002112122585152) (lf 12684992677) (lf 12684992677)) (node (lf 5436465167) (lf 891787499184635912) (lf 5436465167) (lf 5436465167)) (node (lf 16443416757) (lf 9445579739234849751088) (lf 16443416757) (lf 16443416757))) (node (node (lf 102265185861787) (lf 1135012668878323776) (lf 102265185861787) (lf 102265185861787)) (node (lf 64325255864357) (lf 87964353036300) (lf 64325255864357) (lf 64325255864357)) (node (lf 12839492372788973043740) (lf 999895880608120844) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105473) (lf 1153043558988234844) (lf 2105473) (lf 2105473))) (node (node (lf 53330676293661) (lf 7084333436405832597532) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026781) (lf 792723702357032996) (lf 35738222026781) (lf 35738222026781)) (node (lf 13134604255219359170596) (lf 891790796914212878) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3277077))) (node (node (node (lf 22541666164743) (lf 3277151) (lf 22541666164743) (lf 22541666164743)) (node (lf 57728186064937) (lf 9298167914032467279916) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115557105825) (lf 6051171642093026263048) (lf 106115557105825) (lf 106115557105825)) (node (lf 16108011694) (lf 999887084515360800) (lf 16108011694) (lf 16108011694))) (node (node (lf 10182981059645284696068) (lf 131954818023491) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 11745419407) (lf 8265105231896812109908) (lf 11745419407) (lf 11745419407)) (node (lf 117661972979858) (lf 9445777875628221857800) (lf 117661972979858) (lf 117661972979858)) (node (lf 141303956185273) (lf 999895881548021808) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241394717) (lf 1144046256412147824) (lf 6241394717) (lf 6241394717)) (node (lf 1564857) (lf 6174433292) (lf 1564857) (lf 1564857)) (node (lf 123160269340830) (lf 1153030364848504844) (lf 123160269340830) (lf 123160269340830)) (lf 70926889394241)) (node (node (lf 106113677861009) (lf 1135017067730141212) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723570745373) (lf 96765009952816) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 999877189850349582) (lf 15638257863) (lf 15638257863)) (lf 3457315)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 9298275992726942973982) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592315) (lf 6174670899) (lf 4362592315) (lf 4362592315)) (node (lf 13282196226605860028456) (lf 7305757414586021543962) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 7379454317793767399558) (lf 3260781) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160329) (lf 8855401024664405458996) (lf 128105521160329) (lf 128105521160329)) (node (lf 1876181) (lf 720650712538939400) (lf 1876181) (lf 1876181)) (node (lf 140753663492272) (lf 792723701618835492) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 2214797335) (lf 1080949682140479516) (lf 2214797335) (lf 2214797335)) (node (lf 11216124835161333678124) (lf 9372081019704308629600) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568553853078) (lf 84668569567244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558109) (lf 1153024867290677308) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 52228882915343) (lf 7896161310237346398232) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825541145) (lf 846775145766289422) (lf 3825541145) (lf 3825541145)) (node (lf 70925010313249) (lf 693632414114856974) (lf 70925010313249) (lf 70925010313249)) (lf 9482761497348356702400))) (node (node (node (lf 73733) (lf 3162439) (lf 73733) (lf 73733)) (node (lf 8412526040113757855906) (lf 9150548923247225389096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 140746078945331) (lf 12819226783) (lf 12819226783)) (node (lf 136904835670185) (lf 1153006175592874010) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538393350181) (lf 8855446067257749012544) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512009) (lf 792708307382304776) (lf 13490512009) (lf 13490512009)) (node (lf 8389566565) (lf 999889283538714660) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 963864887921655852) (lf 1269787) (lf 1269787)) (node (lf 8855301943827363070096) (lf 891787497708085256) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6241869851) (lf 846766893925957644) (lf 6241869851) (lf 6241869851)) (node (lf 14093889002893577470046) (lf 122052099670096) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 122606218076303) (lf 8486258964412544385052) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550665754) (lf 98417028759584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369789603) (lf 738668411462385678) (lf 15369789603) (lf 15369789603)) (lf 3244301))) (node (node (node (lf 4764917767) (lf 3342675) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 900818893063749676) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288241712) (lf 720650709317550088) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68727060930605) (lf 792721502595579936) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 221203) (lf 125353990062147) (lf 221203) (lf 221203)) (node (lf 26941189316623) (lf 1117010368754810966) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 74772965359624) (lf 62128917192783) (lf 62128917192783)) (node (lf 974935) (lf 8560181059691454447664) (lf 974935) (lf 974935))) (node (node (lf 2214830107) (lf 126457260146790) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447589) (lf 98417296834572) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701903) (lf 891816085010481164) (lf 69825498701903) (lf 69825498701903)) (node (lf 70927023841345) (lf 1044957166589247582) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625756967207516225560) (lf 900818891990007836) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570860085) (lf 90167940087844) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 891790798793261070) (lf 16443580645) (lf 16443580645)) (lf 3195163))) (node (node (node (lf 1188972293469052932) (lf 3342691) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 89464347790445215167578120) (lf 9298276000423524368428) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197695665) (lf 639585919246123016) (lf 141300197695665) (lf 141300197695665)) (node (lf 1974385) (lf 999887084515459104) (lf 1974385) (lf 1974385))) (node (node (lf 1677910023) (lf 774702708455473176) (lf 1677910023) (lf 1677910023)) (node (lf 1433743) (lf 9150593983432754987092) (lf 1433743) (lf 1433743)) (node (lf 6241820755) (lf 738668406630367244) (lf 6241820755) (lf 6241820755)) (node (lf 1121531563521933496) (lf 891816086486958140) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093878285) (lf 6346382606463792283672) (lf 4093878285) (lf 4093878285)) (node (lf 1564851) (lf 122052099334156) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 7248412684) (lf 1843297) (lf 1843297)) (lf 70926084087873)) (node (node (lf 8264866511433774596240) (lf 9150593952646429409308) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 95509714816837451367415836) (lf 135801498075184) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9076843046387410583718) (lf 6936696432321592819738) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 1008916278968844328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341807) (lf 122052099571763) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803303) (lf 891797394789285914) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 221195) (lf 3375473) (lf 221195) (lf 221195)) (node (lf 8560118005452542083208) (lf 9298023806540972556346) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027664488512300269574) (lf 720650714417987592) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2056437) (lf 846766897147379748) (lf 2056437) (lf 2056437))) (node (node (lf 3825410057) (lf 1008893187614048286) (lf 3825410057) (lf 3825410057)) (node (lf 106114751766697) (lf 9298240002412830916708) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167513) (lf 1153006175592333324) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366109) (lf 108858899562566) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614550798350) (lf 8855401009271242670104) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12416622745) (lf 78073312182286) (lf 12416622745) (lf 12416622745)) (node (lf 70925010214945) (lf 7305631307199385174030) (lf 70925010214945) (lf 70925010214945)) (lf 3260675))) (node (node (node (lf 303109) (lf 3342663) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 9298167911833444024360) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 122052099670067) (lf 1581121) (lf 1581121)) (node (lf 9150666052579047833768) (lf 6493992592248802672672) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 95668115996815) (lf 3539325) (lf 95668115996815) (lf 95668115996815)) (node (lf 59927477755949) (lf 8855464081656258527296) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 7305757404690416893960) (lf 745551) (lf 745551)) (node (lf 16712114405) (lf 8560289139485441769508) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957989897477251082) (lf 1080959577745129518) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417811) (lf 1044933528968298504) (lf 417811) (lf 417811)) (node (lf 68725718605853) (lf 999889283538255884) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093884496544902398014) (lf 1044957166320730192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191075032088930599054) (lf 6420241642551826022428) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16845873339) (lf 98417028857888) (lf 16845873339) (lf 16845873339)) (node (lf 59930430972003) (lf 8191147080333092323342) (lf 59930430972003) (lf 59930430972003)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 8265006130714777223212) (lf 57727112241161) (lf 57727112241161)) (node (lf 96718788228420168508112928) (lf 891787497707765768) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13429788193594314407980) (lf 8560136014899087638560) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10403111059) (lf 1080949679992627228) (lf 10403111059) (lf 10403111059)) (node (lf 1360121175480778766) (lf 1035953272043389028) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1513271053890756686) (lf 1152996279988125704) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023639) (lf 1044931877553176624) (lf 2023639) (lf 2023639))) (node (node (lf 1946378253) (lf 1080981567977685078) (lf 1946378253) (lf 1946378253)) (node (lf 1098981675520925874) (lf 96765009592332) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 105785658228184424664186910) (lf 1044938474622779404) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 70927023743073)) (node (node (lf 88521357598865) (lf 900825489059872796) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738221977629) (lf 98417297424420) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 1044913185855504398) (lf 1892455) (lf 1892455)) (lf 3440927))) (node (node (node (lf 110512261111943) (lf 3359079) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402149) (lf 1117002670428586030) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933595545776) (lf 639585921125171208) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70926084186193) (lf 8560289137286418513952) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10268893331) (lf 1080947483117223960) (lf 10268893331) (lf 10268893331)) (node (lf 26941189365801) (lf 9298167937122211463254) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 78070694395916) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 9445624781828193304636) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638235) (lf 8855211858086892765208) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023615) (lf 127555362160652) (lf 2023615) (lf 2023615)) (node (lf 53332690051105) (lf 7248510988) (lf 53332690051105) (lf 53332690051105)) (lf 116061638501487749844697152)) (node (node (lf 8265006124671490523280) (lf 9150620974244193681436) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103916399599773) (lf 135802303152188) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731273498665) (lf 8560009910810986151962) (lf 57731273498665) (lf 57731273498665)) (lf 3440943)))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1117002670025932840) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341871) (lf 127550328799283) (lf 8523341871) (lf 8523341871)) (node (lf 136904835915945) (lf 84668570009626) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887652997285959254020) (lf 3359091) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12550774947) (lf 1008916280579457088) (lf 12550774947) (lf 12550774947)) (node (lf 127008023060679) (lf 7305649318299359805448) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056419) (lf 8191246171619522560036) (lf 2056419) (lf 2056419))) (node (node (lf 3825410057) (lf 864783497096069160) (lf 3825410057) (lf 3825410057)) (node (lf 106114751733905) (lf 9372081028500401651824) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967253) (lf 891800691847462924) (lf 8120967253) (lf 8120967253)) (node (lf 141304224768189) (lf 108858899660870) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606352326811) (lf 9298167903037351002136) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711688377) (lf 98415821029390) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 8560009904213916385294) (lf 140752589668512) (lf 140752589668512)) (lf 3178761))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 8855473075661373751336) (lf 6912598055) (lf 6912598055)) (node (lf 35738222010401) (lf 12013371484) (lf 35738222010401) (lf 35738222010401)) (node (lf 1630370142566047842) (lf 8191093047033168429088) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 97317584773263) (lf 3441023) (lf 97317584773263) (lf 97317584773263)) (node (lf 59926403915789) (lf 9298239982621621616704) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 8560136001704948105224) (lf 876635) (lf 876635)) (node (lf 16980549845) (lf 1153011673151143972) (lf 16980549845) (lf 16980549845))) (node (node (lf 102814874558611) (lf 1080966174814896186) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466515) (lf 98415820259340) (lf 1466515) (lf 1466515)) (node (lf 68725718556701) (lf 846773490995822604) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358756543) (lf 1153049056546455632) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1318945) (lf 8264916049926136627228) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 87968917061664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 64328477483045) (lf 846754800640425998) (lf 64328477483045) (lf 64328477483045)) (lf 3293455))) (node (node (node (lf 13355835527) (lf 3293533) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 1080973873275338796) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197744817) (lf 1044909887320064008) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175128751) (lf 891800693324169248) (lf 16175128751) (lf 16175128751))) (node (node (lf 5704687641) (lf 810742495423397932) (lf 5704687641) (lf 5704687641)) (node (lf 97318524477583) (lf 1117019164847833190) (lf 97318524477583) (lf 97318524477583)) (node (lf 102157552558725185994768402) (lf 1152996279988224008) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926621024313) (lf 1044931877553274928) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 51129237069837) (lf 1135030261064368224) (lf 51129237069837) (lf 51129237069837)) (node (lf 466983) (lf 108859637678092) (lf 466983) (lf 466983)) (node (lf 123710025162911) (lf 108857825738764) (lf 123710025162911) (lf 123710025162911)) (lf 70926889590881)) (node (node (lf 88521223381137) (lf 9298023790048298139676) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311901) (lf 96765009854512) (lf 68723839311901) (lf 68723839311901)) (node (lf 13208400238713586335782) (lf 1044913185855602702) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3244321))) (node (node (node (lf 92919001391241) (lf 3539303) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121808009) (lf 9150593962542034059310) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602263833815416992) (lf 7305604282303086018568) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70926084153393) (lf 9445777888822361391136) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10671546515) (lf 756690508969213980) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688745) (lf 9298239994716249522262) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376054807) (lf 78072573444108) (lf 6376054807) (lf 6376054807)) (node (lf 16980598971) (lf 103361341423676) (lf 16980598971) (lf 16980598971))) (node (node (lf 12617777309) (lf 8265006119719660945432) (lf 12617777309) (lf 12617777309)) (node (lf 9076653869361316282518) (lf 7986839564) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329681) (lf 1153043558988234764) (lf 70925010329681) (lf 70925010329681)) (lf 141304358969569)) (node (node (lf 10699552943005363372067) (lf 9372062967922403770396) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557073053) (lf 1153024867290767420) (lf 106115557073053) (lf 106115557073053)) (node (lf 66528037642341) (lf 8191093043734633545754) (lf 66528037642341) (lf 66528037642341)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 1859747) (lf 9298023791147809767454) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401697948) (lf 1112511167039520838) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108807751488355205487820840) (lf 792718202986954778) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7379382255801213173892) (lf 3441003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 8265006135112823734324) (lf 101716705222793) (lf 101716705222793)) (node (lf 1876169) (lf 6051252706886319079432) (lf 1876169) (lf 1876169)) (node (lf 16175145137) (lf 792723700545093668) (lf 16175145137) (lf 16175145137))) (node (node (lf 7895918115861830975622) (lf 109961632940060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446953) (lf 9372026976508780085344) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951430) (lf 846761396367736844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732019293) (lf 1153024867290546236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 34636831121423) (lf 1117002668952191000) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362543145) (lf 806232303759261710) (lf 4362543145) (lf 4362543145)) (node (lf 6510321697) (lf 6936669404126758780942) (lf 6510321697) (lf 6510321697)) (lf 9482770506747171569856))) (node (node (node (lf 89070240841860) (lf 3473729) (lf 89070240841860) (lf 89070240841860)) (node (lf 125905424130181) (lf 9298113868637915480104) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114341567) (lf 12013371472) (lf 17114341567) (lf 17114341567)) (node (lf 136905372803273) (lf 999883785980575770) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593105863866925062) (lf 3252619) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12483657890) (lf 8855401031261475225664) (lf 12483657890) (lf 12483657890)) (node (lf 1035945575462789254) (lf 9445471630853560107016) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2007157) (lf 1044925280483409956) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640520) (lf 810742500590780460) (lf 101165338640520) (lf 101165338640520)) (node (lf 8855234388183685070992) (lf 135798812934152) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1549304248956256280) (lf 87968178241548) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139105000128700) (lf 1044943972449714246) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 122608365609119) (lf 7084306414808068325404) (lf 122608365609119) (lf 122608365609119)) (node (lf 1531963) (lf 98416626204698) (lf 1531963) (lf 1531963)) (node (lf 6913024035) (lf 738668409583337486) (lf 6913024035) (lf 6913024035)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3342673) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 8855220876281263800364) (lf 15503515783) (lf 15503515783)) (node (lf 35737953509409) (lf 135805256171624) (lf 35737953509409) (lf 35737953509409)) (node (lf 59930565189677) (lf 792721501521838112) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 792721505079378056) (lf 85771571191836) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 103915728511141) (lf 1080980472224153684) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 8191246156226359771144) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 891809488611885104) (lf 991351) (lf 991351))) (node (node (lf 102265051635858) (lf 1144019868133081152) (lf 102265051635858) (lf 102265051635858)) (node (lf 4094074917) (lf 98417028366348) (lf 4094074917) (lf 4094074917)) (node (lf 12839492374438441811996) (lf 1044931877552914444) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023841401) (lf 127550597431388) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625612834976808796184) (lf 8855220867485170778140) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311931) (lf 846775147242684452) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241507) (lf 891790797719519246) (lf 15638241507) (lf 15638241507)) (lf 3326229))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 8855464070661142249516) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728433) (lf 6493893499862860808200) (lf 141300197728433) (lf 141300197728433)) (node (lf 17047617710) (lf 1044923081460154400) (lf 17047617710) (lf 17047617710))) (node (node (lf 10182981059645553131524) (lf 1080987063388209163) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1433767) (lf 8855401042256591503444) (lf 1433767) (lf 1433767)) (node (lf 1744981) (lf 1152996279988355080) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284712) (lf 1044931877821808688) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537319477261) (lf 1135043455203901560) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515687) (lf 12013240332) (lf 1515687) (lf 1515687)) (node (lf 139653010940062) (lf 6174670860) (lf 139653010940062) (lf 139653010940062)) (lf 70926621089889)) (node (node (lf 123705863905425) (lf 1144024266984898588) (lf 123705863905425) (lf 123705863905425)) (node (lf 95507501207548606221221916) (lf 135801497944112) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638257831) (lf 1044913186124136462) (lf 15638257831) (lf 15638257831)) (lf 3195173)))) (node (node (node (node (lf 286727) (lf 3473719) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 8855211866882985787432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 12013240400) (lf 4362592303) (lf 4362592303)) (node (lf 132506789404901) (lf 846761397710192666) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7379454317793767399556) (lf 3309933) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 6789194545579406164104) (lf 9298167918430513791028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125358554284164) (lf 720650713344245768) (lf 125358554284164) (lf 125358554284164)) (node (lf 1007667) (lf 7305757420083579682852) (lf 1007667) (lf 1007667))) (node (node (lf 1677910025) (lf 1134992877669023772) (lf 1677910025) (lf 1677910025)) (node (lf 11216124835161333678120) (lf 8855473108646722584676) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798001593970114710) (lf 999883785980035084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492573) (lf 108857825820742) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52228882882575) (lf 8265096191712208519192) (lf 52228882882575) (lf 52228882882575)) (node (lf 8120639513) (lf 891811142040076302) (lf 8120639513) (lf 8120639513)) (node (lf 8657838161) (lf 8559982882616152113166) (lf 8657838161) (lf 8657838161)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 8412724196293774934056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 140749501890640) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052579048063144) (lf 8560289133987883630618) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 783713206245908614) (lf 3219847) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941055082509) (lf 9150593972437638709312) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 8191147077034557440008) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389566517) (lf 1044925280483508260) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044376608787) (lf 1080958478233501740) (lf 17044376608787) (lf 17044376608787)) (node (lf 434227) (lf 891787500996575240) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 891802890870751244) (lf 6376087579) (lf 6376087579)) (node (lf 14093889002893577470014) (lf 127550328897616) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 122606218043535) (lf 8855193845887406506012) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819341499) (lf 87968916832288) (lf 12819341499) (lf 12819341499)) (node (lf 15504007331) (lf 7305703364793423233038) (lf 15504007331) (lf 15504007331)) (lf 3260685))) (node (node (node (lf 4765048839) (lf 3211609) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 8264952087519248678956) (lf 57727112241189) (lf 57727112241189)) (node (lf 96718788228421268288241696) (lf 738665108095467528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68726792429613) (lf 7305757417884556427296) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 679955) (lf 131951059927051) (lf 679955) (lf 679955)) (node (lf 34637904994319) (lf 1026943873765376096) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513271053890756686) (lf 999873890375827464) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2040055) (lf 891809490490933296) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236557) (lf 131954818285680) (lf 18143888236557) (lf 18143888236557)) (node (lf 134702859460773) (lf 90167939727372) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332689936415) (lf 103359462211596) (lf 53332689936415) (lf 53332689936415)) (node (lf 70927023808625) (lf 1153043558988349534) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10625756967207516209176) (lf 9297969746852769595420) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064438813) (lf 135800692539428) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241445) (lf 9445624756539425865742) (lf 15638241445) (lf 15638241445)) (lf 3244315))) (node (node (node (lf 110510650499207) (lf 3375461) (lf 110510650499207) (lf 110510650499207)) (node (lf 89464347826477860678582280) (lf 900825490267832366) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197695649) (lf 639585920051429384) (lf 141300197695649) (lf 141300197695649)) (node (lf 70926084186217) (lf 1044923081460252704) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5838675991) (lf 837753103238774808) (lf 5838675991) (lf 5838675991)) (node (lf 11745419407) (lf 9298167936022699835476) (lf 11745419407) (lf 11745419407)) (node (lf 7852499029) (lf 792711602964119564) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315186360) (lf 8191246184813662093372) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6241361933) (lf 6346391613663047041048) (lf 6241361933) (lf 6241361933)) (node (lf 1466535) (lf 122053777408012) (lf 1466535) (lf 1466535)) (node (lf 6510338141) (lf 140746078945292) (lf 6510338141) (lf 6510338141)) (lf 116061638510497148659695712)) (node (node (lf 8265006124671624773784) (lf 9298167905236374257692) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95509714830349899516968988) (lf 103359462211635) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1908841) (lf 7305631313796454940698) (lf 1908841) (lf 1908841)) (lf 3375401)))) (node (node (node (node (lf 548899) (lf 3522875) (lf 548899) (lf 548899)) (node (lf 88255274414894044227608580) (lf 1026930677478359080) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341791) (lf 122057803939920) (lf 4228341791) (lf 4228341791)) (node (lf 132506789404873) (lf 8191246166121964421146) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206980094170578948) (lf 3441009) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8560118009301034123400) (lf 9298167921729048674362) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027736546106338197510) (lf 9445453616455050592264) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007267) (lf 9445579732637779984420) (lf 2007267) (lf 2007267))) (node (node (lf 204809) (lf 1080950781652107294) (lf 204809) (lf 204809)) (node (lf 97318390276241) (lf 9150666050922397696102) (lf 97318390276241) (lf 97318390276241)) (node (lf 8120967255) (lf 738678302235164684) (lf 8120967255) (lf 8120967255)) (node (lf 68726792364093) (lf 1153030364848586822) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357615255) (lf 9150548914451132366872) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622837) (lf 135799216144398) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490593) (lf 720654011073822734) (lf 141302345490593) (lf 141302345490593)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 3154452519) (lf 8486529186987256873000) (lf 3154452519) (lf 3154452519)) (node (lf 35738356260913) (lf 122057803939932) (lf 35738356260913) (lf 35738356260913)) (node (lf 9150666052578913616040) (lf 6936714450018637217824) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95668115988614) (lf 3359103) (lf 95668115988614) (lf 95668115988614)) (node (lf 59926672416781) (lf 9298185939426093072448) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 846751502105542664) (lf 876623) (lf 876623)) (node (lf 16712114389) (lf 999889284478255140) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957988797898440714) (lf 864790094165835828) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 98415418376200) (lf 1482931) (lf 1482931)) (node (lf 68725987057749) (lf 1044925280483049484) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249067259) (lf 122053039210576) (lf 17249067259) (lf 17249067259))) (node (node (lf 8191210140627843104918) (lf 6641602571436743295004) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001394393243) (lf 87968916930592) (lf 138001394393243) (lf 138001394393243)) (node (lf 57731139264549) (lf 8560081961807954444302) (lf 57731139264549) (lf 57731139264549)) (lf 3211535))) (node (node (node (lf 13355786375) (lf 3195229) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061861) (lf 8855301941074556616748) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421873) (lf 74772159496200) (lf 106115691421873) (lf 106115691421873)) (node (lf 13429788191944845590572) (lf 846764698124124192) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161240211) (lf 1144000075715338268) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 1080989268317175908) (lf 12819243183) (lf 12819243183)) (node (lf 1513271053890756686) (lf 999873890375925768) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2039929) (lf 96764271657008) (lf 2039929) (lf 2039929))) (node (node (lf 4093878299) (lf 1026943870007279712) (lf 4093878299) (lf 4093878299)) (node (lf 1098979476296319140) (lf 135801497583628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658228184424664121374) (lf 103361341259788) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023743041)) (node (node (lf 123705863954585) (lf 8265006121918684200988) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311925) (lf 891811144321777712) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731273482311) (lf 78072573984782) (lf 57731273482311) (lf 57731273482311)) (lf 3490079))) (node (node (node (lf 92918464454789) (lf 3408231) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824393) (lf 1144024268192858158) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545760) (lf 5903651732698609958920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926084186161) (lf 999887085454999584) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10671562903) (lf 1134990678645768216) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622125) (lf 8855464093750886432854) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376054867) (lf 78071499702284) (lf 6376054867) (lf 6376054867)) (node (lf 8523833403) (lf 103360267681852) (lf 8523833403) (lf 8523833403))) (node (node (lf 10738704538) (lf 8264925054926368129048) (lf 10738704538) (lf 10738704538)) (node (lf 1368215) (lf 127551335628812) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 140746079043596) (lf 6510338129) (lf 6510338129)) (lf 141304359002361)) (node (node (lf 1335331) (lf 9150666010240467468316) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 103366106382396) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642343) (lf 720660610022637594) (lf 66528037642343) (lf 66528037642343)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 1144024267790204968) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 127555362160720) (lf 8523341855) (lf 8523341855)) (node (lf 128108608430249) (lf 999883785980477466) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 12550791331) (lf 1080973874617516096) (lf 12550791331) (lf 12550791331)) (node (lf 127008023044231) (lf 738665111048454152) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056403) (lf 891802893421166628) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929289) (lf 109962438246440) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030800529) (lf 9372081032898448162936) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510256153) (lf 87966299193356) (lf 6510256153) (lf 6510256153)) (node (lf 141304224719037) (lf 1153030364848685126) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521357582479) (lf 8855464059666025971736) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416524441) (lf 135799216373774) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668512) (lf 720654012952870926) (lf 140752589668512) (lf 140752589668512)) (lf 3211529))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 11745435815) (lf 9150620980841263448104) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567481) (lf 16576774236) (lf 70922862567481) (lf 70922862567481)) (node (lf 62129722712165) (lf 8560027928508030550048) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 97317584773257) (lf 3473791) (lf 97317584773257) (lf 97317584773257)) (node (lf 59927477723149) (lf 9372026958916594040896) (lf 59927477723149) (lf 59927477723149)) (node (lf 12175328519692063621130) (lf 846751503984590856) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980549813) (lf 846773492338098224) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 109964048859200) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 78073311641612) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861204) (lf 891809487940616204) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816735) (lf 140746079174736) (lf 17114816735) (lf 17114816735))) (node (node (lf 35736342749213) (lf 8855211860285916020764) (lf 35736342749213) (lf 35736342749213)) (node (lf 1548349) (lf 135800424333344) (lf 1548349) (lf 1548349)) (node (lf 64328745918501) (lf 846754801445732366) (lf 64328745918501) (lf 64328745918501)) (lf 3326223))) (node (node (node (lf 13355901063) (lf 3342685) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 8855392013067104190508) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197744801) (lf 74774038544392) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114734767) (lf 8191246169420499304480) (lf 17114734767) (lf 17114734767))) (node (node (lf 10182836931263069306884) (lf 864785690951942188) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11879702695) (lf 1117024662405972080) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 8560289124092278980616) (lf 14430150867) (lf 14430150867)) (node (lf 8658034745) (lf 96764271755312) (lf 8658034745) (lf 8658034745))) (node (node (lf 51131384569883) (lf 1080989264559079524) (lf 51131384569883) (lf 51131384569883)) (node (lf 417831) (lf 135802974158860) (lf 417831) (lf 417831)) (node (lf 140202833862815) (lf 999907975236206604) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590849)) (node (node (lf 123705863938201) (lf 9371810766343270563868) (lf 123705863938201) (lf 123705863938201)) (node (lf 33538661785629) (lf 135801497845808) (lf 33538661785629) (lf 33538661785629)) (node (lf 13208400238163494748198) (lf 78072574083086) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277089))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289445) (lf 9298167915131978907694) (lf 128104984289445) (lf 128104984289445)) (node (lf 581699) (lf 693629114774667272) (lf 581699) (lf 581699)) (node (lf 62129454063665) (lf 1153009474127888416) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429642899) (lf 774704907478728732) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446959) (lf 8855464099248444571744) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839052823) (lf 1152999578522468364) (lf 5839052823) (lf 5839052823)) (node (lf 17114816699) (lf 1153024867290447932) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 9298023787849274884120) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 16576774156) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 127550597431308) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969537)) (node (node (lf 11208532131) (lf 9372080982320913285148) (lf 11208532131) (lf 11208532131)) (node (lf 103915996946589) (lf 1153057306910392380) (lf 103915996946589) (lf 103915996946589)) (node (lf 62129454227497) (lf 8560027925209495666714) (lf 62129454227497) (lf 62129454227497)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p35661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea443388ad10021f2c09a83a90e721d1439882bf0caa0f1c0e988031b32391c17689e78d12199a401c739034a36cc40184710d12127454f47319ce206946ef41d3861a0c4416582370cd60b5424e87fb105623043988aa313ce074c0bc4a7785da29be10082a8943f03b4262856d117e160c2c887391a4206942b3498b8e72159a45fc58319ed08ee07684cd098a15b42c1823b0e72159c2b1903d0daa040c28185911b322e646ee8ddf08d2069c401849f0bd217ac24e837d0e3a1e1c3c483a1074622dc3448c6f1b66030c61d48b78072022a38ec71d0e3e1a92401d03d1bba19ac33082cb0d1236cc15b8fa318de1fde02b84ad094908ee2b684c501da160c26184cd0e72159c2b181a5035e06c40d6859100ba08ec81d446384b63e9211dc6d500ba0efc3a28bb71ce22ed47e585eb093a0df461b837f08c602b433386890192391c01c8a6f0fee107439988b704751fde55182fb143e01f41d0898b0a462b8a11dce711c8e0adc1bf8bb7077e200c410844f15461ccc45f88990fee29dc12d85bb1ec608ec16a4a7786fe37cc5d983bf1c760d341408a8501160d2c1d181550d5605dc4ed4a6f94ee29bc20987331fe73fcc2274fcb80ba129433584ad05960b8c6478fcb1c8d40f634285e50cc140ee8138e6ea0730b1481bc201045d3fae444888f115a219c3e587b11fd540d68158f92a0671c5c15f8173206319547b2809aa05f402c42e445f88be11bc1be502d867a0cec013502b9eca19527e5c2b71f4530ee133891e986f02cc32e894e81db130c07688858b06164473640ed898630d4817903100ba409c8148885016602c417182ef205a0174261858301da30ec61b8cd7202200e42568c398242021a61ac5831ae122162619031017a40b405c902b205e0174813902901db00ac13384c10986133425b85831e8630d461c82b71f263e8c3d887ab10ce22bc4478801110a1e7c329831100d601b42da840f01da010c08e852306c2182c4088fcb0bbd40c626184c50b06376a817c4c10986160c78c502d8b063b6a815c58319ad3e8e01582671f4540a62c18f40a04f179425584a4a04b0bb405b502385da02ca810c8671001407e0cc8142a03b1ce42b1501b908e217c26884b50a8140662bc90190aee160c7a250198af23ccc2b78f388af315e42c785851e59405e7ae84a4a02b02440188161012d404e0448087073e0492808c19f03460df211cc2391ea9403e2c584d8a01b00c404e8f650ca5402e433888ea01300ec2475007873e04a2802c0ff0a113f36368842b1f991d0e3688742a0070cdc1ca8354a00301a43dac7b5115a1e7241dc83b097d3ffe7c98ffd89a23fee3d9881f108d28b63678a2c9ff3229c3d046ef8d9e1bba7fbc8af11150eb619883ac9feb0da41b281b29fe7208445bc8b9116d2016402844c8dd31b3c1d086e89fe314bc0c681329fdf0dcc23d4fed819a04ca7f5c097000a04ca7f4c1331fcf3da43d44a2d8c5a28b27f2c4df0a153f8e41888a70f713f8643088ad107931de0ae8c769fbf09042f64fdd8d9e18943744fdb884a11ea7bfc42f0cc909ae13583611efe1fba7d5c19306c23eac3ea480782e234323ccc799100d22a645588a886b30cdc1ac41b9866e0e441aa41b5836a0dcc0dc4fd982b234027ebc1c91fab1eac7e9c8af0fb520a63cc88289fa338a46b9814f1cdd21ee44c887a913b1b3c35c83970dd11e6e3cd889d0d213f3e2d585ec900b208c45988049f9b1bfc3a148098f3620241b047f191561fc243ac821117221d27e5c79910f93f2619c86d10dfe1a921a9c33706a50d5e19b835687570cc41d547c584020a8a0ffc1ff04911ca644987c486a30cdc1a847258e521a543924fc78daa03ec26f85089f8b1b3c35a89909f871aec3938fc18d3a174a7ddc6cf1f753efe35e872688a7103c2298fbd86c23dfc41049938d9e264a23ec6950d3e13ca095c47d1bc2160c6ec412382560da4091447d8b1e16146e8447988fa0d9423c4fbb87421adc3764fb995662c1c3b48b0a9f6f0d941b882949f6b2aec58c874d16353ece1cf829688bb11b422e837c8f2f1e5c4424fb185a63ebe1b08fad8fea3eae455880c9f531b3c516c3a10ddd28961cc839f03e5220644588af1101265e44c87f685331ce4333429385260d9c14c499187421bb24c7c98f1322265c288899a94430e8c377499387461bb228ec51d145a28cc2888a248a3b147451485131445147628b851d1441263e4c689930a26263a4c6c5170a3a26327d3c6b50dcd3e9601982af1f473e4c7d0c30b1f3f1eac45787fe9f3b02c40598089010e040c216839f1eb93e6e16d86649f331ebc7cbc89310b53e56017826100d51fb643387ec9ec700cc7b18f93812202627c8c2591f1f01140354f8d8126029a7c5c2d901653e26011801f1f0f0a2c0444f85873e0a427c1c39b08f53e06459889e905b22b44164f7f917220227bec27d01113dee29485569ef3008c7bbc5e509493dd608881c89ee7012c0534f71850a02227b7c7a91edb22b43da4f6b823e0df27b4c8ad0f953d9e3e688af0f6d3d9644788670f613d8e1098f618f5a1fa645387e89ebf16ec3294f5d8da609041be4b1788561bfc1de42278436089c0134a3f9eba2c5c2ff8a3e9ebb17c42fa8a409eb717c456f4f5981f614227abc28904f20df27aac5a30bb93d4e10c8221004d) (ReplayFast.packedGroup 6 0xbb405b866700463faa854c8930f45429e2b690a589e2150282ec0f7202541062a08eefa0e620fa727c88b115e20fa401c2f10ccd1f464018ef30fa23bb43878ef51dd6130c77784c520ba12e46a690410b2e393a822c7b3103e211c807504190063bac6a684c31dde3bcc3e88eed0e1e410477a84c51b7641743809045034a415465a802b1f261ec43d58867115e20043cf907f0d0a3bc41338fa300d60b2c01e80b6a0ff1e2483f8666a08b353477684b91c9f393c2c581692089428e070879f0f8322bc3e047a1914e1e8403650a1821207ca84ec7af20ce073a84dc11301c11f0e45387c2a133099c847c11700db00b4036508d840208c2845c7cb115a1f6283dc2ed0ccd1f8640f87e09fcb1b547f2506985da19aa401c7d1097212dc80e909b1cbe13142618803213a41ec846908f034a1ce482a908b00563e4c3d588af0f3e42648199068a1330bb405b8667007a1a1484c8f1aa11f12e425b908ea13f06944c5507b8e221c4c78e4e5f9e2a1c5c78748038fa2426c80e82f3097212d426288030882059c70b87b10f521eac43388ad115e20043e587db061a0b2c84e8e5f20be05fc0d6907b0b16385481f8134a13b373438b8dc6a137358c38b8d5ca0f711040e5506f855240c601180b69fd72c5c1544e5fa03a13142618e5f1b92357c2208e1702ce1ec43d58867115e20043ed830d05963fac05980b500a205fc8378cc69fd7130c72f8d5f02ce0bcc06280c900a212e47f58d5b1cb63c4404d84410f621eac43388af10021f6c18682cb016e05fc83d4feb80a212e42618e5f1abe110404d87b10f56219c45788010fb60c341658feb016d1f463e88eeb203a40c284cc26700d5425e10382a8a0631f44818509588420bac15450938e82159a848c6970d3a1c9a847cf2320663c62846c4b9096e359479590331e3d422e25c84b718aa33248198cc4a1131acc39350319ab605b48184819915e2062843c39b08e542162b9854288eb0e6423a50839126216c840c4f10a8941fe1658435061941f60d2906aa0f715ec0e55031897212dc78a90311ab5414612d85bb042541262738544a077224c40d501d856a0acc6b14d958b9e08c26c4c81f0f651f4625b84c520ba40743e88dcd1b76195444488ad0f9613142618dc9207636540ce8d8902ae13142618dc9033a36240bf8feca077058c220888b115e1f6c7f5c17f20a1385e25c90488fa340740bf84c3097212d43e881a503323bbc81d8e171fd6357a831c2ed0552383601180b28fa340740bf84c520ba130c3e88eef1de6393c0d68e0d096e195444488ad0f9605347f6c4b9096a3fb23e8c7d10986397c81d888d1126216c8318f18a0f31a1483bc7370ccd419e44987de8fa340740d687d1088240740bf84c520ba0bcc833816702a23422833c4b9096e419c68490311c35419e25c84b720ee19546b1809b20ce1eaa83bc4b9096a222483ac8ad0f9604d4176903f874e08ee154823b05491f4680e817f097212d481f87d11a3a3fae0ad8feaa0e722bc42b50718d0a199a837c111038d41b6011904ea0cf22bc3ed90518b22072a80ec4c520ba130c25b9051203a37346e48dcf1b761ce432a8dc7111a224c42d906320da3652831c4b520c54076262905d20a2130c25b901d1dde3bd477990410caa2234776889310b6419c727906d8b2e159a833c4b50b1605942a1501d898a417482884c3203a41548338cc71316332a833c4c520ba130c833906d1e46414c6af5067898a41748289066a0db40744c5c597131541ae17680b4a0d30bb405b8667007a1a1403582671e4d419e79590531ac94076262905d203941962c884d8a0c7162c82b5061911a3e5c2a1501d85e6200c220901d115e1ffc18682cb20bf02d405b80510191407625b888b0caa4072401c4b9096e200c72e505da0ba373415a8dbaa0bb0aac82e8ef30562416c747505d85560ab415a8e9f20b70bb43e250598b12136282bc16b0a85415602880b90161414625b90510caa222c457883f2095414e0158bb6a0a313146e68ef308863bcc6b1901d115e1ffc18682cb016e008c0288cc900563e4c3d88867103a413c0b98f1ca09f0fac826c3a70551412e2c784d8a03b358c25c87ab203a026c0288167016202e4730504982ce026a823c85b1126210c26c50458136410e3d9881f108e1362820c7391de940ee25b8f2320763bba81fc4b71cc2393c81dc2b50ca940763d5888b096e19546648d631f9700ac7c94c3b89b20c448108844986f20fc26c4bb7896e40d25dac6d50da215aa5d9c6d50da2158a50fc201004d13362f281d38d0e1992095c0970f521eac45688af0f961e7c099800d00d503b62c881d3098a04ac0768583143e074c266805d1766069405880b7017a02e4165858f1aee3d2c7708cdd204e0adc7d18f489767163c7394ae3817a3e2a551c1a52049287e2c181d30982163c78f4731805601aa0e9c0ed03a61cc2401ce6120663472398c5830e611f460d281ad1bdd1cc626084c50ada371c39c8567034a164472e4709829e40540668fe88753224c3e8423b84020b220e9c0ed0ada40742c880ed143e08ec262856d0e72159c1d485830e12056c0e947098e1236640d68df28e1306940ce8d8c8753160c6df81a51ca5074e25a84b90ada1ce42b3817f1fd604b426184cd098a12dc2c18731057e195404d87090f62)) (q (ReplayFast.packedGroup 6 0x153608c8587039d08d602285b48133026411a8efd01a219b477586771dfe131c7e98ef889730d843488f81101508d606884c10cf23bca04cc0d1103641f404c90dd098e3cdc33b8f388133034440d907d0cda216c04c8235098e300425c819920c512e604c906a846b41ac0cc866d2155026672f885b01a2206c83e87cb0cda0bcc11a84c71e2a30046ad86731e26026405681d10332076458b8e1314ee42b204cc4b7098e3c546ad84b90172330c01580990f62219c44786570b661ecc40f885f103a300c60084b51fd63c3c0b985430a8a15342a786bf14ee0b2417683b9074e02dc1f6801b00b6016419f908d05070a0c1be46bf9406268450281dd0e6e25bc39380dd0d7e280211ac85b0172397c068881b20fa3c446678045096e3cdc3e58d69097202e4667802b01321ec4433888f0cae16cc3d588af0f3e1ecc40f885f103a0bcc25a8e171e5a150c2a290e304960c1c12c83ef07d63a9419f83a714ee08b611a801f0459397e40d80d120fa397a177c05b05de02ca856c15b13760bfc4da4feb98023faa855cc1720c72c5c831486b8d761c9a42dc0d1103641f442d84c71e5a397c435817f098e39940b584410f9612d485587b10f661eac433881f115e207442f87db216d216e83e8e5f0f9612d47888e5b1e1e15d40b5854310b6224c3d790ad1ab5437e0d4837c9cbf397c2638f2d0e2e3cda58bcb1720f541f626084c30cf23c8a40dc81b20fa437a854c28d06f920461b0882b1021206e06882f30972437c05c90a90e4a437426090e51c2e439c3e590e921d629dc1d383eb1036224c3d7809b21c143ae4e081e114b143a626090e7097212d418384431ade335404d802b008a1ecc3d5881f115e217c3cf85430a8a438e28f8066a1131e24844878aa1bf034433682f32152437426090df08821f2c872816b21c5439e38987171e7d439679886771e65438e23c90b1035a05e44dd8a77219241ea854c0d10cda3f4e39c907a8f9b22bc3e647dfa1521f7a42bcfd310ad43866b686771add437e73486771cd5437686e8f150d023caa86ec6770cf23c5a86dc5850a85431e0d690c69bdb37b468d8d0702a635426f6cded029e05a47084ded9ca605746f650cb856e432a86cc79f21af22bc3d550d584460a4a869c119024623d2868c02d1f1d433e02290cd805a16d2069c02b01a5432e15582b120b634b285cc0452171432619c8b16a18f050c862c0210161430e38b8654a18300ac1338f93217f3e7c188412b805604aa577c7130b0a13c457750bd85d20df2401c73b100542ee3cf8068877b0ce421483bca17300ac2da4151a172059c0a8816b1a1942e685c817302be340285ccd2102b637ca857c2cb05311cb625b84b50e2e1cb283fc25b04251a7634e85ed0cd541d62c68542a09f0ce41de488b85da0a8a400c7110e2e3782285c6d50a151f463d588af0f3e16d608c806881a31f44260888b01a2353c260816f1ded03463e884c11116034477e8d4f098213246de84c71df2069482a8cb7008a12e415b802b20a6026c38087b10f56219c45788010f3e3bdc3878eff0b2e1ce403582670b6a41fa445c7d1099213044458dd7209e33d2836c44307d5418610082a6a09f12e425b90331ba121e64558878911703443e884c70982222c0bf81a50332387c3e58d6902b60bcc25c84b5013641d43d4488b8fa213044458e1782da05c46b3488b81a241543e884c1097212dc85787d109821f2c263888b1e5a35a479b871720a5222e3e880d11c2e13043e584b91116309c6158f311ada026c3d888671002207418682cb016e008c02d8059209e1c4c79f845f20c1222e3e880d11c2e13043e584b7111613043888717213e3cca445c6551116223445788930ffe206c18682cb20da02da70bc0d120aa1f4426084b9096e385c857cc57199a40cc6694e178fa2130426384b9096e385c3e880d109821f2c221843520c242bc84f8f3ea15f03443e884c120a6427c6b75061898212e438090af0e2e35b479f802b0b2e1ce404d87890f561a1445790611e7542be26084b91ace3ccc01585970e72026c3c487ab0d0a22bc79790618f3e034a3e5c2b5215d1cb683086548b6b1a1477d40d384ce3e3a068c7d1098203447288d4f02c21f4426080d11a9e3bf415b8bef098e3be42648dbd17e60bcc25c84b7096a026c3d887a910ce22b444787cb0caa194c356886b02fe06b47078133026a034c1d386f51dee05e43878eff0e7229dc4e189bf0e5a1a1445d8efb116616d444f4a7794ee0b2244fc89f0d2141c639c9070a16f0fbc2a280dd038d42d6011822ea0df0e9c7f6c2ed20dd03463e884c7098212e425b80d11c2f3cb46b490331e6d03463e884c9098212e425b80d119ea37448198dd681a31f4426084c9216a11041798e170fa2130426490b5096e0ad4435817f035a034438b86551112223c45688670f961ec47f640d1982230346b380d11c3921ae17990b08faf21ac3eb50b5897212dc7348e632066347a859c0db0a4942c6176905ea15f0aac156905b1d51385e6128c291ada0acc70b87b110ce200418682cb20be05fc0d680d11c4542b625c809a81a3054422084b9096a0acc70b87b10f521eac43388ad115e20043e587db061a0c440998135038e08dc20a80d1071a3eb61b08fad05a942ae26384c11ad2385c7324fed9c2e342c0a88fec9fd7) (q (ReplayFast.packedGroup 6 0x3ef4227413d9dfa3bdc0188039222e1ab475f82b70f523db43d887ed1b1208ec1dc813d13163be441d8e9105920a8c0fb80230426092c12d8efb0d0a12c449781dd116d20ee5f88bef17e62fd410088ad004e3bac01e8ef31ee61374052837f059a0b3c348818f10210d0e77b8efd0e1e3bfc75f82b7013e32dc061883b007e0d0c1648efb0d0a24ba26ec4ed0a02033c26e483b9d7e027c65b80c3007e0d0c77d86850b9e257a1a1d0c104ce10d48508066822b3bdc77e870f1dfe445c38a870700621ab475f82b70f5a3fe43d48f6d0f62402c6c4809117de2fcc329883b08fe120c0088481014a3e34433880f05960b3416788bb10ee21b42ef91030e5e08ec707811511aa234c32d88d6822b11fc775801109063afc5f78bf3027a262c77c818f0f920dfc08a820906860b241a888dc822b3a442e288ad04ca32dc08a80668d5b3bdc77e816f0d59447e4148690a23b13b440f51198962123a502c5d5092e3baa4b7c7010e1e3bfc238868911c31ce43c446ad81223bdc50286ad05b612f43d78f97214e25bc4708ef92232446e2b78542a23302fc5f88bf50e021c3c77f84710d121e240f9832b0e76436e08f827692df1ebc7cb8091140a1ab425e90a7196e25bc4708ef892df0b6c85d8e91097a28143d78f970f621e5c805896f1dd6436c2a186590ae616ec77f8efb0d1243a286dc2db21763a44380870f0c8a3bfc23886890f1a199436b85d50bca3bec130860691c31ebc7cb898b1dfe1c3c86d48d98baa126a356c2f30f62402c6c481bd17de2fcc32986550d5a1c3c3838eff08e21a2488b883b0906120446c88e10d2210444148450a22f14a44c58ef88a6b3fdc25f85350ca9443e0bf910f1c1e02fc5f88bf5033a066c0cb8ef904ee14a43f2847f1dd6445601c8057095a0222887cf690a5a443c099511382de026a888c7e31179443e00a87e4a21b15b42cb8eff0e1e442e2788546a21314b4883c0cd026d4416125806aa2073da429687e50906005424081370d22205c1d551018056025a87fc5e521fb1ce433050fb82fe069c0cd8ef91c1e43e6297889ea1ef32dc87ac03f014943ce15b8fcaa1e30adc50f50ef8b9217842d850ed859608ea874c5e50cc9439e01f8068841b08343c750cb807e3e32829c05d204540362b284f509293fc602e80b69fd31b6c5344f9d895a128a7adc5e704913d5686b8a1f80623e4a501cf9300023e324d0c04b131b13ec24a48c5831a21cc461c00d01490a1e02e902684ef09dc143837c9173012c24a48b380ba02c2457c03f0f523db47c648ad80ae287a455c05d2049229e05e88a585c602d2451c2ab057a0adc7488a031d7d09ae015826a8d3b01447ce469b8d361a72384c0950e112286048900c913f00c47f4489989822682449c4c109a5221e15a90ca91070adc8294873812a3fc211cc6cb047121c6291898c906f1b2c7aa45db8d96176a2efc6cb0bbd177636585dc8dc71b1c37147338d921cca39ac6c90e691cbe364872e893711fc24d4139812a04e2098c095026104de04a8136826b025409a449388fe124a24cc47f0931125e23f8496905717cc7ad4133812a04ca054c09301510d2e197834a8147024c05140ab812602aa052c0930149125623f8494812f024404b409b8122026a04ec0910139205e41588168ff720ac3fd481f915620da3f1c8ab0fc51f1e40f87c68f7f207c3df480d915e203225fc8af097d1e4645787908fcf22bc3f341fd913207f2436c89910e5219e459889e8f2b22cc3ca4861916621c2409c8b310251fce45c87f290a7219c462481d90ce2072079c89301e5214644988c2909b224c4294793914e1e4a425c8a71105212645388509063229c418480b915a202a3f2c8ad0fc91e3e456878e907322b44304691914a1a4241bc8a10d21203e45186908c7b221c31e45a990da16a226ec84d09b9203642584dc9017212426e44bf907212fa3f2c837097d0d8640783608fc720341b047c990160d820fec7e503f91e563f181fc81e71f2407940198f2a00623c8c79100311e4e3c980188f1f1e3c00c4f738992024c7b94fdf8da63f7a802c4e320093f761d08fdc9f9f1b4c7e74a218d9e28827d3c6cf1f4d264636789908ddb1b3c37646e78d9e1b9a06cc33d01b11bae36786ea86ab0cdc1aa45ed8da617b27acc6d51eb1141e36a85068a1f1b5428745098daa1422286c6d50a193f163128fc4a1cb02f4871c05d1f15219644988649fd302440aa80cd1fd20272870c025053a051a86ec2db21770b043e2427f84fe08ba85bcf930f571eac45790baa15b1b6c4b04a1f806e287a855c28704ee066c0cb837c8b5b16b4013507d83324152835c2bd20d63a4216ec2dd06f941ae155906a8b9b171c2e686a4a0d70b643e2506385c619927f5c5bb0cb1029e025809308fe1e7c3db882f00d201ac05280a7092a03bc20d823704d507b6049879f0f6e01a4052810902fe07b2779c0531de53e0622d82e10655268604889a09de701541be426b8e6201a41c6826a9cbf07dc40d4c0386c220344558b178fea0b4242dc02d10b5281615582bd1d22280e100881a934300ac4d047a7903e1e9a500c6db15a5268604b87b38f66207c42384d292df012c049802b012e223e3d588af0f3e216e08b8068811f0a2c046c08d0036023a40dc2db05451f2e25a86bf8e2e150a2a7c0450e61) (ReplayFast.packedGroup 6 0xd561cb83549fc7125c7f18f72a1f70abc12c90faa21b0abc12c91039f9643f686c8730911f223c7e550fb9f9643de3d68ff9211d43be0cc80b6a1db00fc3d5446ba1b23e4a0cfc0bd114e0b8c17781a3033e40447ab846b0655170e43b88610b8542ee83f80d2a14f055408a50a1808a1eae015816f022e1eac04b5081a1b2025a83fd0d91f951bce0c680a48c7b1bcc40f863ca0d73dbc7b94ebf80723afa828c277010940fe05981d1016d4036058805906f93f1e26f85089c1b02f416c8e0d05453dae29485409dfb04847b548cd8a52233277dcd89012d3be62a9886590ca20ca050c0a11a9d3bae39c903c9d7f12b402b80869d231a1487e4dbd819a0564099410186fa03f40808026996f3db40524bf587521eec0524bf39fee2fc638786770cb12fbe2f284a0940b096401789a3807e045c03348df85963e32360c6c10ba523362b785409193015c01348a38e1e19dc32a486d9f8e128a3cac1f7209918fe017825900d512ee3db87cd022b033409940a389f61e74416849481433bf477b80a1022a18fc0518dbd034a3be42638eeb00ba2b8c75f8673204e3bea051c8a302fe12dc25a866d0992132c7758ef9033a383c0ae809b0f5212ec7b68f691d7e04cc33b8673001a3bfc77d80a30e721794348c2cb0cd118fe77b8efd1146444c77e80a1022a3bdc31f8dbd114e3afc3398099050e3bea31fc4b7096a13242658eeb1df218fc75f816f097518fe33686770ce63bfc87f8efa89771ebc7cb87ad1ff21ec480588a30cda1e5432b85450b66139c25d863f1df60a2c2f284af0c6118fe2d985bb1d2212b480444bb996e00ac01f88c88777057404d41159dfa3bdc4519113022a05fc77b87a9097636f40d281991df2383c294886c822b02843368efd1146045482a8cb71f961ea441682ed016e199401e805d1409045677e8ef7114604548894203840643ba08acdbd1dfa3bdc05087b10f521eb43d787ed1eda20b47fc8f970d2205bc320863f097a19b42a18545119a32dc2b78ef911be3bec08a8ebf0cee3bfc39c86670cc20b2c2f28f731dd5045616d80bf05160eec08a48df8cda19bc3398eff1d7e236e39c88d585b6199a466c8a30cda00ac01f90cb059619944698eeb0bca3bec3398ebf21763a44130821701ba019a41dc86710ed1a463d78f970f5a3fe43d8900b0f5236f477e8ef70142228c048883b1dd623543f2800900221a4432b88c909ce05bc2a248c98b66232c77d85bb1d22402425688c9196d232e81384ab0036123a464c5ff00d51a4677e80910f523bdc3d78f971b7a20ec77588d50fca002400b87b10fda0284451864b11921a4465b48c980ae12b401c90271df619cc75f80bf0112092c13e82131d211a4677e80a10c9602443d48ef70f5e3e5c6de88d50fca3db44518063219643dc20d86911d7e030c33988c9119a3bec2e782c88d232fcc5f7848109061c1c38a869110521fec3878eff037a0bcc23884511196237c18b88db11af08dc16848d5a22e3bfc387816f0b0a442a41dc0911dfa3bdc3d487af1f2e20b423f804b0fca14a477c816f221a4032050cef71dfa02846de88d5107612d446b81a503323be470784c702ba3bac02e809b0332383c0bf87a91ed204d41768ae3207d235e41d80a11b7a229c75f88ab01a121d643a844e9047204c411483b9dfa02846de88d51dee20ec0bf81a503323be4707852902ba21b43d4809a91ab0adc8358ebe90db3bdc0ae8f69026a0e9c17682a90476008c571483b814236f477b8efd114e3afc15b91131dfa3bdc0508dbd114e3afc15b80910f621ea43d687af201620b47fc8f9720aa32dc41d886d097a0bb405b803d00ba3bac0698efb11ae235477f816f1dee150c2c28ef692df19ac2b485d511bb13d424d48d78e1e3bfc46ac6850cca234e2ea849690db19543f2870f222e3bfa41dc47f1dd6017405b902705963e8c77d4817859602da050cef71dfa028425a84b709963be44518817107605fc0ce8e0f02ba026c3d48f6d1ed204d409983a7001a43b4051483b9146444c25b84cb1df2228c3d8900b0caa1c3c4c58efe902f228c3ca86551122203e6c491128f2b1c3c4b785971dfd028677b8efd1146028425d91128d5b14b409a44bb82fe1ea47b690f70f5e3e5c7b487b10fda3bf44518ef702de00c425d8ebf01520294165800f007a012c775823b074e4424707813f115a3a4481390511df512ee45190fb02de05fc0488bf117ea02fc88784bd113e383c16d819d032e3be413b83bb1dfe1c3c84243bb88e21a2419540a19dfa228c77b80a1222504f640b88c081433bdc0b78efd0d5a3afc15b87af1f2e1ec48058ef7014215b409e83438caa07f625e8542827b028477e87af1f2e3bdc3878eff222e429a08ac5851dfd02863568ebf1dfa0adc3d78f970f62402c77b80a10caa12f484040a180621ab475f8efd056e1eb47fc87a91ed23db43d887ed2042362477b8091037a2fbc5f9870f0e0e1c5477f9117022a12ec31c8645068621b4165823b074e4424707813d07760ee44c58ef901423a4416489bf05461a140fb907f1df5028616782cd059600e45f88bf51076008406580d501ae07f405089a303ff172c2e886a483fb08245f88bef17e62fd40528793031e1e540fe87c9101e0dfc26e837d1dd609cc2f581fe90db02a47c6830b061a01240238411070e)))) (q (q (ReplayFast.packedGroup 6 0x36e06d8a8a9d2b011442d43a987521ebc04e4e818da61b443354acd857e0af47404987930e3b0c15c8e8c930f0acc1578e94916b22d46ab8983855a34e24c0c42d08520aa2291c5231302260c28b89869303146c28c8ad28a472b244c085231599114e17d823708a5493e2628dcca49b012c26480aaa49715dc922c4c309ad22d615b82b1056a34b23ccc7991169225e454889693e717ec4f952438c0617e456e5241898a36ba75dc6d30da2198275cc4c509a53ad602f84a495e73d543ff4aed807e480a574cf6d1ee5263e4c7887115cb2b9428c851515d92b96574851f15e521c629088710a362b92604cb9d1ee63022757cef301153a2e7458eaf15ae180456f4eaf8bfe180c56c4e8b943628742fe8a169c7f13ec6a24dff8cfe224a69bcea71d5e34dc71f858b1bfe490c61b4dff9d5e3a9c69b8e3f0b1649149208eb51d7219b433a86791d163aea69bceaf1d4e160c9258eaf1a6e484c86b883f1d723a9c25a85290a5a135475a8dff0cea06744c58ebaa4973abc69b924989e248ea923c67909a9491669b816f1d5d279e39c89e6a4873abc90a8d369d17236c74552419d5e14a47538d371d72130c920854323ce024404b809b0012193432491cba3961352920c09110aa217c7cb8d891086025c04d84d50012190e32187e4a47f05fc2b2523d82ba14b4099523b82de484c91ccf990a8148de7fe9014a46b015c25152338a52130c25f5231898a43d2917c04b092d48b61358fcaa45715dc26852298b061342913c14f056e026a90cd0d71eda486404b5225810e022411f8f84a447419c0e45221873e0a52815d02b0139487e0ce85648d3b00e4256869ca0a33bf48284dbd8a5a36f290ec4f11199486e7fd84d484d700ac01f90cb014a1cc4034841b01d60bd411b826aa0a302fc82852198002029290bc83f242b435c909c03102de025a908c0450929483e1d18128a41b1074397515585e2068c05a44af895e45527ddcfc51f76123a4c8c78b0f121acc4c851b7806616ec8db43ad8dee0eb2905c05d01651bc6378872ea413104422752078986133c7f08550a40b19e44495203898a134c8e68f8ca4031bec3a150858a52421213fc03b0402173c13f51ff80660af47c951fd8002025a87ecf93001e43f28fdc4b70ca547e615e91f78b763d8a8fac893239a3dca334c7390cd147ce8e18892a38305a48e091c4907720ec2ee419f8d0e067a8f8c66523df0b2c7b951ed80b211728f5c381097147a68f191e79ff647128f2cd892035478e01591e182d2025a8efcff9046947768dd84d0996f32dc3ce51db9f2e14fa8ecc03102aa033404b87a90f5a20b43e191d7892a461c28c80e0a3ab069405851d1a1ae47448e9c83f09a1474602287a90f5a20b47fc84950a3201a2196c4710659473e26291c909a147363df8846a3971f9441e51c9907a3db487a51c7830202928e2c58b09a146f6338802f1f1e224c8ddc7a7108d46d626091bd113142060159080a26f130401591b5226e46ea8e1c831108147067fd8096a37701143cf882f237546fe7778546a37b011404b87a90f5a20b47fc91bb892e17e42a751b9805646de3298f651f2546d601591b3912646c67fd8f92a35f14b425f51ad834a229a3fecf6d0ff946ae7b691a0a353008404551a7805e028a8d2c1af0161468e339830aa343012c26480a4a33f1efc8ab519d8b0e07228cdc55309ea128a34ec057094a1a7425151998e1e16342a3519782fe04ca8cac0e1001a01a28c9c0cd22dd46460bf81c8a31f2134419518d89be13ca3efc7df0391457e0c4857522bd462e27a87390ad546266a791570f7e217a82ed05d010d461e2888494a30b13ec56547cf90621f3a8c1c4fb0aa546066c4809ca2c7040c28650a984f642a285ecf6b0a811aee35d85d285bb02c416e80b29ed71f1c42f4ef7874e04c2172c2e5217939460d781b106f90b7621682dc9c1f138c2854d4f8aea3daa050cd4f0062353c77b80a11ca205a404b87af1f2e419c3d687c30b0e13c40898541039214b40bf91631c1d45fe00680e0a2fb435c8bdc031012d45e68bb8234814708d402284c7014545de3cf90d7220145d608481c8a2e7060c2978708a2e30d940db516f830614bc099508182c242042da516d80b2016c1be50df8356437a845c52d030204cc84581c88fa300fc3e8516b8b4225725fac52d03022fd409951639a9e02847288ef702d205f48b15169804608c23f7c8090fde09ba307c6670c1e19aa8b3c56b0aca459639c85a0a2c7050c065909b89e2426a8b0c1890af6457e8ab87bb8392419c3dd515d806e021c045827d0189456e030837ca2af132c8ab5159819a03828abc1890149455602b8f76a2a7012c2648181029e3dbe0528f6f012d454606581489f1f09847c7514fa1ae40528a6c7290f5d452e3e187cea2930abc7c945b18a5a057409b4207840e16c2106c20d01cd445e35c9116a28f063444f408f817e023a81bc2ab206d4516265818d0151450e37e83bca283009c89fc4e109e544f60d29054a27702e4177901120a944e605c8051204544de86b8f92a26b03340aa8872a267125c898c2cb0baa1992897c497225b17547cd512b90622162894d0210615449e3d68ff90a9d449617682a8a2471b6c3b751218996432a379c4cb0de5445e1cb86eaa21f030c149891ea0ff0abc12c907f0a9d) (ReplayFast.packedGroup 6 0x3b1405084c112a63c345fec2bd26b9237e7868d5900564a6c86b883f240a3bfa29acf0d1ab2028429a88df1dea2fe415e8e9721ba0adc7624bf9898200ac4a9d1d11f25237e0508f0d09563c2c8d18e9717f219c415b8fa325b20b2c9058dc28a6b02846ac802b1e1a14d477a8bfd12a63a5c15e8f930f523db49608f79204e17949a38dc3007a0b2426288dea68f1a1c7cd495380563c344a98f9325360aac13f8ec492a73c342e7872521ae20fc4a589530c964ad25fec0a11e1a3c2c33891a3129e3a5c86e868c8a6b02847868d590a6a3c2c8de80d31d2e2fe686e8ec48a6b028426080451ab200ac7868bf917fa14d474b82bd1f2624ac3d487ad059220b47fc849724221cc403485d504ba03bc9a381d31b8514d6260847f1e1a02442e7894b1e0e1c944a986450c96193c95a88990a6a20fa069c02b01a6436494d535da1ba3a5a9adc8350f4e216a8d1cf0d04c2468a9acc47f0a52131c3f253579ff221049145355808a26329a9d30b0f594a1e7cb9286a6a34ac49a7d1bb211d4d3605091e58b06484c0b784f123c94d2e265919aa61309849845081807e42028e4c4c5239247129a4c57f09a14b960c484cb0aea14a49725347a1ae20fc3d48f6d098a3ae47c680a505fa106c11b8c02a68b13148e253438996029246fc8df054547e626f8506a3470af40198f9321ae20fc8d191f91b854d063388892a3f33bfc2629254a347082415e91f900663e4c3d8902123460b2487e80bb198143f68fc82bd006643f28d1c1f71cbe0a8c76282cb23451bde157809c8d371a6c827413d88321bdc1d5813d0e5d2636263898c9bdb05540ac8d7482a305446f6533f8d8a400a99ec6291f511b9e35986e6a67711f45405145a39a45127b0cf6104294afe29692bf1fce026a8bbc02b007e45dc035435787261b0c1128356872f1ae41cb5333a66604ca99cc47d1f7d0e5e1cb86eca66f0e5c35c8352a26713248995335a0761eba999c4b5014906e636281b8a663058404e4f9f86223e7c04d532f8d6e264a39ec73d034e159a996c951265728847d4808ca5cb4b942a948698f7e21a2439c18d10e63d9c9265329873e0df2993d23f10794c9622187130ee1460e2949182a64705a404d5321806e0d34140822aa63f0ee40a2531d856605cc04d531b8b0613528a4c03322914c66155905aa5b3131401f826725b14c5e16592c2a62b0df417283af05414c4e12c830a80870104021531180ba009a987c25925b700bc96d52ab855a4aaa986d2e305514c2e7fc885aa4af132c92b5309805e4b7a3fec7fd06154c1e2c584d4a597110c9655305847e0a5a96ec04525b94c0e1bb828ea5bb4b744495301872a0d4297fc2ab0f894bf608981c8a5f74ba426a52f989ea12a297bc591099d45ae389916aa5eb04240e752f3821213c42924eef9dde150a978d2e909b14bbe4248840808f011c0c280a4a5db05fc08481eea5d71c4c4a940bb80a202ec7c552e9a29e20fa85ac01b21693e3e0178f8ea5cf015c25252e590d21efc05252e39f9a19aa970d21709a54b7e262803f09a64b768dd806aa5b7044403352d989a646ec39852d7912646ec2a752d591264b4e4208ff921994b46296818102694b3e2078fb0a59b052401282a09f433e8404d52cb8e260faa964c52d113d4b1e06a819702854b161c98350a5870b143e252c180ba3dda95fc15d02654af67cc809aa577486c90952b9816e076c05952b78ae2491295ac4d301da1362959c039091d0cc619884171021074e17181d2a56319fc26c52af87660a9291fc4c9247d4ab62c8811924f544ce0258f6d105a44cc7c652ab88820c428cfc9a10096467c41a52a9808a13ec77c8494a54f14b40a98132a54b05ac2ba85290d7d4a8e0b3809ca543163c268519b8a5220e47b6857522ae062401e919aa47f20b47b6804b1172029427a923ea53f08041d982a6a53b011424b529b856e3e4a944c44b25114a6625b82bd0ca54a5e15b8bb6a52b00ac0b49178a52703ec8094efb8a863bec42f52818b22046494084d8a52306944595239a472026a8adc02501aa06ee4c081ba80bf017c8ad528f8062025c7fd8892a51b01f48034fd5839e3f5480a44d78b1e135a23ac31d08e9010e0218808a517423416452898b26073a943c84309a14a167fe8096a50700fc42d4fad80863eb2940d1bb00d949fe02e84a2a4fb0dcc1b28128a4f700fc2629279a3ba01a293bc01b22d149d601f8aa0a4e70d1c49c5271892e470c269526f82fe02da936c4c124d716442685269a2d20212933c4f524cb132445c5263898a13423d0c7a10f59495e0c690f4a48705b4915c2b9013932de40e83ee95031af439046c78d8e0e3c07587e294a719e433a8ec4937314244c743cf87b20f7c1e78a80879726e41e289b7078226ea1e2c9b9078a0f2c5254a1da48628742fb8a18949300fc65b806a8753130c9154137819a00c41d48136937326e452483d514a522d692b88b4a16f261c6a44e3f9c7e34fa550c02b216d265e8648666904f265c4134a9b85aa1fec43e4517953a2a8428b8a9aa4c34324335525f81f203d4013525d898a3e32800c4c5007e40047c6525b8d0a18da92cc2e705d60df22f0c25b1471171e2e385e1040d495e15b8986a4ab19c426948c59ed23db426588c4a4a73e4c33887b2a4a314844b04ec381fe009a564c4fb1591)) (q (ReplayFast.packedGroup 6 0xb0c3439360a86b163c33a84cea86717549a354319f9643648734cc180ae3302a17d02d1df950b626291b0a857190429f5429833a50860ba83b30289507616d9420924f0f5c4934f778d1617947bb8eb5283a3d5aa13c82d13413dde3458f76a84b16cc32b47b98f7220c44d054238baa1062926c17f249950861618328a83f05546c54f778bca3ddc31a8eb500c21b941be941d85c21cec331541b8bca4d1aa0cc2ab26c1505e0b490758e1e41d2a0ac6752095504e1429038a82343247f647a184b21e848a44ea79d4e12bc74c540f8af62842a06c14f039122c62ba88b0a8170b2c7d2540980a202e47b841ef88d205d40f754078192414aa02c16f0e1e40aaa01c52f026d50060649022a7fb4ff415153ff8896073a9fec3b305914fee0068496a7f30af498c8e82a7ef200c1be53f5855e3a7a9f9c155058232129f8c46903e54fbe3d98a1ea7db0ce419d82a89ee300dc7b853eb8baa124a9f4c8550a894f9e08b815901c1101e3808406a7cb069405b53e3a05e19629f0c4f502fe4d929efd24b27bb470c4c653db9c9e133a9ecc2b50e2e19629ebc83f23454f568548efd011910261628408a7a70bb4332526185da0804930905a9157069445553d18e2e057c2a153cf8baa3a429e6d0c904754f2e420924a8817102c14d8406a6eb014405c913b006e04849ba53c99c9e19629e3c00d0b694f162218e6aa7871c5c42b516f8f9a45ba837c17f20dd4e4e0899392a4c30b1493082a8a783477411a533585da41ec99a80b6a77f1a142d0526f807a49ba9dec57119214eee2f284a8a7730ad438b834382d60d0a2e1c5a30b8617729dbc201058a0d3411953b58da21b4c83453b38a5235629d8c72b0cd504e601280cb02714ebe8058658a75b035401353ab866e0cec11853a98982130c76553a7800a4a9a1a8c21f07260ffc1a853a580a240929d1c371036d09ce140827306f9284627d939088530c0417b8a1081fb03f421453a1858a416a862c4af1a8d3ba633886751dd1430e15a90c2a09b06b48628148822b053408a4139a09a04e29cdc52d2735215e0e788570a8d4e7e39c868520f54e3e9c78658a73b004c073539b82a615029ccc2f1272f06c405b4f5b840a3d6a150c44b0b02072a141c201054109d613a8282a72b03540a4539382c6073a150c3b3058a0a829c8c1830a5e154a9c7c3111fee1ffa214c429027e06da9c6c051006e40b29c5c15502c205bc6f9538982ce05cc73151a580b246929c3c52d02ba150a9c2c46508150b7602d82dca70706640a24e5382de05b4729538188ca11c429a537f8982130c66351b1a362134a64bcc970b12323a73cc5710b1239e29bec6d30951353e0b48d4ea6f714b42948e1ea6f314bc09ac183026937ae71d815d1bd54dde2bf85951e894cd60bf872b0aad0f9e04e933507cd4dd61408084a6e7055404b52458afe49129b8c83f256d4dbe36d8526a5b3486c04b5011834a02d21a9c6c306a54036808900ca5a31b54081837c864f0c9c194839905294afe9ac883ca55303dc0924f0b817e3c2a229c38708a52fd60a98bf4a117054c8454a03898a280a951c15d257d467e26392a8a2b713248cf43cfa2b606d21e2c3cf07894a7e26091c4a28f14bc8a3413782aa04da8dac02b236946de15e91b689bb11fc26e5033812240ca917c67f25b12b360a992d08e7b165c39e49a189922682438c02b2545203615b8acc8b5304244384483890616a2240c4811019202e240880a8833132491742c1858a4a7a13fc2c104fd0eb620c83aca21306744c5500582b2442211cc5f504713f7607d8fe492d71b5480249698d6a3f721a7c6a5069e08ca4a3c969128e1d7c4b5536d9fce04c29b5c83f26d316449315367850a02329b2c5290aa54d8e0bf8148a6c30b6c194521585b64aba7bfcf7f0cc147562c484d4a29f173c80450db84b21e740334f878056223a7bec6730ca53c36260929c9e173c2c04390db01113c2e02a80531dfa09dc0464eff833a3bfa784c2c3075e0b5c1504eff82ea050a762c5292475396642f8d892425370e00687db0f8203826acc57b09f6131c2a94cc1806e3df229ac5351dfd2ffe1d186ea97f74c1c7fd932294a700e42588f868a6b3b1472c85351982356441f8a531b8602e47844a539ab220fc75c8bfb14a63c325fdcd59107e3ae43368535198200e47628e5917fe2fec05f914f1e1612c41458f81811e02240908f811de5453e6ac883f1d7219c47864f0980a247547844f078096461a6accd591e0d3bd626292289ab348546ac4ec59dea3b1429a8cc10176370c262926b25d2356277ad14f107e164429a8cc12562134478584c1095e3bd28a7d14f1ab14d7e2c892fca6bb16449584043808620842275349827a155a0f6c03f03d9468e261857109a13c261d48f08a327130c9a45159807e455a458c5290a851c6e3cd88b10e35406e0a691928f8f406c3d387c723293a5e0a6915897fb41cc7fb8541097a194a4a9d1330f39237e00782128a6b3c346ac802b0142254c7628a532536435c41f853524963c2229acd591e1a254c76288df1dea018c29a80c300ba0adc0508a530192069405b82cb1f46409c78549539e1a3564015895317fa3e4a4a9c0a11e1a14d446f8ef521ae20fc3d68ff912a619c47859027007a216a4a9ceb909b2370c2c880bd1cb1237e6ac802b11be) (q (ReplayFast.packedGroup 6 0x4ba63d48c08a3e700ac86b8c0891c3165c470518d8b1619e4983883f20e63fdc9dc5169856e4c8c3d887af20163e5c45184bd282d40060ae91009eab00ac04e4ef980a202da2d7c2430b5e17b24e8c1812341188604d87b10f5e402c7cb81fd83fa195a1e5c4cb09f63be493243c98d6e46321e2c6211f4d0f0e1e583c5079227241e189ca87930f4c1e489d09d8b3b147aa8aaf0eae2c2a7aac7550eda2b0a762c7690ece1d3c55940f981ee03e40584cc19aa2056468349458e8e2512622c0b3085a02c261ec03722d2022a604c15d012d2fde26091e897d716349ff44e389c603fc06c4be3807e4d0a48ec6b70dd5246e492891d05fe246a5eac03328592f1e8f98f0c973b139c8044b8d895a33025bdc67100660af48db84b723612cde02e84a4911f13148654405a9d62e2a032c33b067a4c42014c06527da027c0148c3d080a2cdc5bd92130f523db44648c08880b01949f6802d022e4002032d4eb173900a6a758b9d005200ec01c81c306720cdc2628b7b166e2f549f690cb0f6e435c8a48a1f22022fac155814b08ca1012014d4eb00522f8c0328b3d022e4fb4800406597c653ac01d806517122f1c262816d188a4402032cbe329d600a45fb8f930f621eb43f68ff90f86223c5c6834702da216c0078064911f223c5fbc2b917ed223e5f1803f0052223a622c7a91eda4fb48654be380722cda5c3c25928152d0e2b88ec4838b3d5441f41c3a9d64fb45f194cf055607145bd8bbb173a13140e1867f188a2d0c3db90d726612d0e5ce8c09219612bc59b41c597c6533c1558679168607145a38b86940720fc41e90d71eda280a5a3d203000250b20e2c591038a2f8c33c84d8838b4ba45a141c3898a071450180a90f62435c810883f061a070c26a41c58f6e1ef47b690d7204220f404d830d038a13525a1cbe30cf22d1c59e84c5168602a47b6883d25ed2d0e59e8181168501e603c8071004d53de2f6866aa9eb0aaca6754f3829a4d7aa78c67925b953be01694ed8cfe099c96e54eb86720cec89253ed85964fb2a74c4bd0a892f8ea328be2a4a700ac9295219907e486441e52ad80564ab20e0c02b0381539e19d833929be3e32a4dc03529355386a70883d2689539683984c50126162c0a9852d260e12fc3208542a9c713140c090f51eda20f43db9073007e024c2c581530a5a2fd49838543002a190425f546586760ce4a3254e19eda3da44614b4382fe0ce419e8149168546ae8d587a8a9bf0b2c1544d9586760cdc6ca54dd883608dc1c694db81d6300aa6cc59125e152f626094bca9af1644a6b528580624a12a6bcffd2201232619d833d11914b4e260804525a647125f1cbe323ca2d4aa6ac9dd079a2742a69c057294d534601e8026a6174c2c42054cf86760ce415354cd80a2529a65dc11904c201b265cccbb19711f7e3ef806ca99716cca64c4e7091d52be0b594aea8bf05fca2f54c79e6615d479c54c59f32151a428c77510a2210a9b8d23326e14b5602292d4a98706b405b54c1835a1592a5fc58b257552f601593c0a97705bc94751d38ada474a418c83126a952e68e88f92a96f0e9c0a4515182fe45429e0c591278152d60d68142890714b40a9907483f707ec2415181a3022242a44c711291144460179110a9670ecc0be54b182e252be38b8546a33f14a48cf5111846a0af423541158f9a045221ec43d22214cc60189330a95b435c41f83a8a4471ebc2c89222a4db405486b883f24d952ae0b7911329533e6490e54a7807240b20adc15b245700cc91554a590864adaa51c59509a94f2e9358f92906320c49e554a1806a058c1a380dea93f13ec578549d81f61432a4dc347042948de2c892369ec305b41a38f6101395266304884b90962102a4bd301011938460aa8e10a8ef05a4a3b543b82d237aaa17c2d9287501ee03d942ea92b058404b41b781ee06da9bbc58b26ed524e2c68f2c9bdf05840aa8deea9230b0c151548f87ae2702a46d21b1f2551fea3f8d9902ce36fa63bcc7702d2053c640548b943a2b7c56d85fb1435522622283eaa6df163c9b748c38302230c9534e579cae059c0b98e709caf395c0b48f04a90f07dc3c74065841e003403280dea90b0ecc0a45483a8c2268265fc16d197d52060ae88c4939b0f5c4e6547f82d205cc6c9547d8306362a8e8c4c123a151ee10282a8a8f31c4c2a35477829e38aa6fbce7102ba37da935d0d7107e49aa9b5d0d726d551d609791a0a8e71fcc1684c7798ee323aa38c18923411a462ea8690a8df14449325467a22e1bac35a823085bf0b7ca33546d82fe0502a35c6d30d9e18d2a34c1ad0161115e16b84570645519e170837ca8cb0b6c1545177849645daa31c68911b507067c990d7107e1ea47b684c5286243d40e09262a06340c440d5461905a1ea2345c68b28b5517e16c8ff0a8b3516440d545da5d2464aa2dc4670649516617182a920f60b0c37f83bca8af05cc0ad8e1ca8ab092c191545385b24042706c2ab1c1951462f28bef1d6a19847bf85090d3e1d0aa27c2db05860c92a26c2c310354ebe9d787b0a897008c00f80869937437464d45e39f2e15122e4c69f0e41081e2e485e3040d51264ec875f13ed511e0b68f02a88b05b405054438da2198aa20c5290a7d50fe15e82bf1b4550f625e853ea8770b0c19154398e22258a65dc529197550de33a942ca6c3) (ReplayFast.packedGroup 6 0xe42578c2706760ce415494eb05961a7c5888b5b23ea2cf2588ca1f0f523db45888b8b16273dcc5eb4b118f523db419d833d16222e3ca68925c962313043d490d71eda20fc7b99247174216245cc469f97b62d846008bcb20d62e4a287c5610862040c3a1869f0a1d27ae656816f18a126b602a80888c0726b44f6860313d526b64d689fb0ec227da4d6c767135928fe2138742829b4e2c51f8d0d029a348256ecd4b0e1e352256dc1531a2528fe0b28fd8944f056468249b3a8ee37da4d4c031147d14f64d58e868a7737b47154539898a439a29bc5390a7a14ec29b89a88a73289c51a8539136526aea838d75056234ca29ec53d13550de67e883791a2205a46fa437995b63f4216ec37905b92b6e0a9815d1a492b666288d4704c234aa56ace6d1ae2053c7134a3f82de484c8a680e8815f01440574a378eba1d2c4fe4a239fbe17f62fe8a36910b15dc44249ff8282009415449f59a7a05cc0af8d048a7b288c29e8a3493e71d444ff49b193da27bc3a389f0935b1d744fc46038eb6180a403c807135a05bc70849ad900e3302415cd5502de3c0a301c9fb0ece27ba2fbc82b0c0626b42fb89ae8c07180c4f9482b936227dc2fc89f48bfb20ac56e85fd15b5201e0b68157100d28de56c8ad50bee2b5a300c601147e2c4c51b8b109433286c2fa8ada942f286450b85f915a9285e50b8a198be217fc50c54f9857e1c5c31054e580563ffa981c39f251a01f498153e7805a13c49f354e182de46d28e1c89323864992a43c4c5246d1f667b487d929f51f4601587d0a6e753e442f4ec180663ffa320c641116134f60508ec11a794ca62c2870f270d46fe3879084a33706b47f851618fc253ca895c18d2255370e0c491611b8653ea760d1e51d814276265919a9fc713247f14c45a3c605a484e4015898a06045fa80a5002a1edc7b6883d29c903e602882ef010e022462280f9265145bea4382a89f830b6c1524b0fa2c625ac0a442178ae648ea108c58b237e4712003c217000e0842508ca111d0e4dcc6504a1194223b7412c8cd89423096c1308cac90cb15ec2978183098e28444328863001a45ba51ec6951f8128ee54783c1156107f68398ff703f928de2fc8a3a8c0328dc3008a390be628f2300c6010bf62c3a44bc8970dc528de30185f70bfa28da24fc96b004e127c082850ca90b1314a7053d7857a3ffa93cd0d7107e473e2c184d8a32b435c9eb512b8aee473a0dbd27d036d028e01580a29dc344ac90e4ed9819a14b40169538951305fca424a598e4a2572528c5a11291292e7708ed923ca352a1f2c1650f8d0f8e022927887bf0aa4012814885e30bc405b43d99ff21f0c8ca43d587aa0f641f283df15110f661ea8a5907c6292a1eac3d907ba0f545284897912e1a0a22ac23f29fd114619b839306f90d6e22a835b08a154063ab8b0c9f6b1d3c7da9501157d550e8c991cd22ad55068ab91cd24891f7e08c87deaa7f017490593e501913e460178f90aa7b00e42568057011553f612c937384ce34da3a7c72b0e9d40c63a994fc9eb700c49b94ee985da40c222bc2c308ad39e61738f5a9c1f19e47744aed8b1639e2572c67115d916a62d48ae489bb14a426e4d958076365234ed4cd0d3903fe07f8e0e975b070c5d64c278052309a053c4c9014d083601a820ca02f017c80b412b812a04aa8cac02d232945fe3cb87a480cf1f0c8bf8066aa77161c91c532d8db64cb26abcd5701411f463e891e2aa7313c48528f6b27cd42962c190a4a3fb00e42e78285091e08b499f88b6a337466c97287a923f954de86b883f245154d686b883f25613c160168583022e49ea529c0bf14a5355e7828d56aa671e7442d4f05a3ca3c12a98c02b23a244029e0c4c1278151be416946e9fc7012c39c86670cc20b2c2ea8fe2a7ff13149ff552f898e01149eec57727b9004626580931eda1f940089156a01b0bbc8aa900caa5b0adc33c952ba086026a9a6cffb1de944ee2cb868c9e030bb40d68ef89aa73c049a68d529873014489d80b9187154a6018942c90db21b49595527855e46c284dc16521354bde41f92f71079439e26991bb21cd3dde2558f76aa4b435c41f92b4aa4700ac8e851ed9f160bbc8f6552184ce548296ac67925a9548633f9280a9e30964a785279898249e23e3c02d0b06045c3e3551f8d46174aa8ec2b10425546e4b08fa9124954662258534aa2f1a8c34b84f29f8f012c3d54eb59d6a3f1a7d5c41b1f5548561619214a7eb0adc9fa5061858a4182a33d4670c6d545656f95138a362612a88c6db15bd543e0b9922aaa1b13ec3398af0aa1713ec3958550879706341e54987803a0084044480d901a261aa84c023003e0222835d06b2291541e15782b71d615416a808fb52a075404a82474f8e9e3ed4a8095028e9f1d3c3ab8749158154163b18b1eaa031da43a99500aa071d3c3a38abcaa031d7c58e54ff885a4b42a7ec7470ea22ac23fec7fd1f1953ee2bd92fca2bf05948af4f67831a36f47b391a0a953484c0b794a8a6b701149ad9354a313353c0b4918910be0004a7ccd8923c1505e294857724914f769ee84d09fcf00c48538fe726e521964c688651ab14a0e7fc9282a81705847eb9014a7ff15dc2689343a3862682434cf8d10d215428eec59123ba16d2998c66b0cca1ce4346531182fa05123e3c4f10f8d4bde3e68f6d1185))))) (q (q (q (ReplayFast.packedGroup 6 0x201c70e803901062ea45d38f0b0a762dec6fd82011e112c363388e2a8107020c2588e2881072c3470380bf01052c36018867f095a38548d982b71c55020e01880bb08ca36342628b0d0ada13447ff883d05563db42568e1523423dcc0bf82cb03d6020c1914b0d8176363423281f102fe12b470a834f1c55128636a86d309412a86550815502de3872550c15502de00c429d8ba9174e201c0b08b9b02962a8433a86790ce238b47038e2908ce3ddc0cf8e151b1a13047138fff0ada2c32713c2bd1c1b43746fd4aa182aa05bc018853b02c22e6c5508e0d1bea3632706c0bd1c1a46cc8d88e1509864a447134aa182aa05bc0188e07056e46c4a1684c31b1a2a847134b0d9f261ea47b684c5007e50c497680a496172c2c586875f15652a860b08155173605bc703811721f637ec17693e5007a4c645504df7857a00cc7c987ad1ff216ec1308df684630e441cc8230a05b0dc41b282969fc3131405291cd26893f6601793c09fa3011403585f91e193e06343828b017e3e027adc2b11a793b0e176953e9cc302e434e42d787720b5c154434fa34247349a041ff807607fc1a74e4f84ce4b7a5ddd041248d12ee92b818d0a5e12ea4fecd2709af0abc15b82b31aae390426b8bbb13fa0554096803720720a1473d8e690cfe4a3c7308057115a12b45dfc4e309452eee15b8c9505560acc6ab82af1c82135c5dd8e61008a00ec81c8e6904964b5c2a782f90f3a3db482d925d1b3d2eee727820117762efc83083af007612ac9db903900be09d408284a29c9f0bcc3e2803b276e4c1481c49fd85822e6a26bc2af056e390473489fd0b9e135c73d49fd856e0acc6ab82af1c8227c45dd8bbf03fd27c61da906089af19fc01d82011ce2135c01389f1297639824f8c8ad00ba32549178d9e89af39c406b8b9b136614b426b8f5a93db15c495d49df8b0a3bea4edc9ed13b6277c3a889d693db27c44fe875913d927c63a9876b13e13846100849e9bef3d8c6f9c00f0e6117ae52e90d51435018603085eb094937c682084ce9b2b4d3c2694d4b898213ec2bb85529a0314a45f8870f0ae6476c4464c1f967a3e4a600c5831ffd2ffe92f81248a734b7c90184d30a72093412e883d1eda029420d94da97d319c49844b9b97363402135d1ff04d52e6e5cd8df088d700cc2358f8e97b70af47e54bd7807e3e524a9c04512a601aa5e5c2a9292243225e1c5f911252e6e8f28df2973341740584b8f8a5a05742c1809108fe134441f90d720e612fc04d8649270d2e2e38b8efa97130984720460b80da146c30546b98eee4802216c1bf24110406216810086971abc1eb834a86ab1adc5ff42218d720d5210cc1dd26064a3410c822124bd04160828ec296eb2dd402a805327a92dd6043808904f63bf25a9c47111c12d36066908a95230d1c5484b3da2661ea259ac52d24752cae2969248965306644534b138a5215c477d48c983c22af2202c02b067730243d687c3067303349f34337a8ca01965a9840517862f6c01d8339165601945eb804506de0d8c19b8be9052e44dc1558b2880cb019419d8b8a80cb10140328bc2867710145e188c906722cac01f8b5316262fa42028bc300360cde19d83371b2a173c12582330556440a589cbdb005217bc2028bc306c60dbc19c829716520aac3388b2b16a600aca168b8b00cb00ec03248c9807640b219cc40517860cec19c803711922f5c1548bdb005253345c5840517860b2ca6782ab16a6280c9a08b9917d1101620294cd171600e45a98033299e0aac19d83391f261ea47b682a911920b2c589440597b62cac01794cf05560cec19c8b35055210143d482cb167300fc6fb4b359f262d4a598c74f2a0a2b121eed4f507b92ca619d8337007608aa457c8af1f952c8e2ba93648ffb100c0fa469f90ee21842e244d78f5e3e5c85243dd89ae19b4a758d4b0d3e2c8c1ee8b930f7a534c5c747bd89824fba1eec66d09ae53ac6a5869f16460cf45948c1f27da533c1ee8c01115a118c5e543dd8cda0cec19b804b09923dcc3fe87b70f7a092c12d90d71fee40846138bcb061a00dc1628231013602842d983dd0cb12ca633684d729d6352c34f8e4f16470cf45b08b75167a13149f691f516b62c8c4229021061622b45a64b23a4aa00a234fd4eb09ae0cec19c869f16c22c8c5ba8b3d0052537c572469f9a96135c3368b2900521a7c7088c1e9653352c26b866d1652307c9f68fa316612ca626b94eb1a960cec19c8b29166a2e6c879803f16721ea2594c66d09ae53ac6a5836306de0bcc14b8b891652393e9f68b46971343cc015922f0f6246c45c4900b23f5352ea75866d1c9e51945ed8b8b1a962d4a727d4eb0cda519419d833917b62e2ca698bd729be47d25a6c25b169938469f68fa2971316cc5cd85bb171200ec9d5469f80522cc226bc66d0d0e1a7c34284d69bef3db492e4df5822e14e26f6c4c30afa13547f0855296733db459c44d7984e53ac26b8bdb16c230bc5988b931f9600fc3d887a920163db4a7384b71146303a26bc4d717062cf4591803f1bda3db441e94149bdb0cec19c8b3889af135c5c58d4b965633062628ba09673537c92e44d786760ce415482cb19822ca459c84c51406135a660cfcb0f621ea48108f6d0616092c12c888f1b2a2e225d0c02b23611a7e34f8b99850a3652588ce4f248d1a7e33686870d0a) (ReplayFast.packedGroup 6 0x1f8c0c594211c09021601c82c3204636c47638bdf00ca0aac042811f02424964768911329561ea4769882d28464cc21c3c3f304de0b0c50882c5070e32645bd8cb2870f0e1c1f9826f058a0b0c1558a85178613046db8e8d1b7200cc5ea8f930bf242da6dbc67127dd2f0e02b8b5596aa3b3a542ca850ce22f0c260934123622dec41e80011b423db4416925d092a125c16585d5266213ec7444bc396f63e747414a859d1a36e40198f930f52435c416883f150a3e747674a85978610621c3c3f314220b1416182ab150a32cc746805100660e1c8118ecf017213049e58e4c950b0b0c1f9826f14220b141558a8516aa2dec1c38c9896ab2dec7414a858ce21ef21f9c26f058a0b0c1558d4915b234ac6a0825f049e16ec33883831a7e13045428b5519de408c81280b902fe134c68c8039107e20f47fb87cd105a20e432984bd07e635646a24b559a7e35246a08b5516a32d444ffc67113fd2a166a4867116aa2d440288cef13ff0d3c8e191f501e238d21f9cd3f07e633bc17690251e024cc40bf8d0512f316bc09cc139004d0fce6a48d410ce210642ea9331059647d21c6c3b3055109be1618d47058a34dc0198a1119623b9c155838d1b6e09bc3d491fe871b3b9c176805120463b5405c8f931c96435c41f83871d9a130426991930cda383c14c8ee2870f12b493f426f85862844658826f1d9a0e0e02b8f9c84df3db40258491058628446588f7323420b2c11b817f08360b443fa87f104de0e1c1c6838307e63b8c8ab818d1c96382449bc3b302ea27fa1f9c2c327160aa41f983f112f224dc03f8a84a71716bc9984a1180c60b0c16294fd15b2284476a82ab1f96435c41f87a9105a4e2c76688931e1a19b42ea91330cca0bb46db538b85860b14a7e8a1105563b9c03194fd15b23b547e590d7107e4eac9c591a31db94eae76a8fcb0f523db401580631d8636dc262942d007e3e3433690af1c1d284603182c3058a53f456c802b055609847468a111d0a19c489b942d1d0646c46d0805d098640940d293449c6b106c6014a1180c6284413094fd00c62b640158e351f26435c41f8e850ce2403a9c5d4fd1dc64d1613382611d110fce15483f305454b961eb86ae961b2c343c650b7a8c210627adc1430105260e78694611f95254e01589528f330aec7ad477f82ce0afc04d447780964b92213c427073a1dfc23b47199aba106467b46af8d5e0d2c3cc871886db0d8c1b689829feb3fd495443fb85fe0fea4c1c33705e611ea406cd57101a260c85b46f586d20ddc14b440d8dea10341e383aa889b10341e3844ca667348438b8d1a9ec300d47b04e53829e394a5a9c68916a51fe621a93328eaf1d5c3fc4ed982b23b62053c4c7281d01ee01580a680e701cc03d4f6185723d829a1c031280947f625891fca6671d3ca8247f98cda540a3ebc18d173509c63eb87f884db09c41ae826ca64302cc0ec80b686970e041a54871a24e21c298fc1670f654c162b6923e86b31b141ac530382fe4092845c58b21154bbe899883c841f004c10747cfa26a1f3c4d04e538026003c7b48f6d1ca53fbe1b48feea31f463c2925017a686492a4e9cd0b02b2359a4dbd46504ed0f06a6a83c107ae274a215cd37057a0aec6aa433d867a077c0eb92ef004a4c7c271842b0ad510be4db948f13750cf6012833d034e159c215c42b085d0cf65d9833d1dfa405c0ea856500c203fa80bcbb3067a008408f8121007202245ba901704e603fc90f80d90d321a8c27085d3091d4bbe19e8021023e048401c81e701123d74977856b25ce03fa977c11f067a048401c802103ce02247ae86d11dfa3c2c5ba823f266110be21782a8a5db14b40ac90a48d370b6c34d529782ea06740a24e5383024cca404c67b1495058e729816310114a468a28fcf0cc14a360b78efa9cb339642a2525f8ce22f1a50cca1915ad490e02b82470bd90b8617089e6a4130bac15482a3075e0b22513c4c10a4a4bbc268487989562fba3bbcff720e61624387943d11450d7e2d18879103e0d7c41b47238df61acc3bb87228847020c5138d428627108c18981e5210d47ee21a866d060e246a8edc201058a4c82729ce53101205c469051cd9c8e160c722505182ca350a1b2c36506ce0d8c1b5836920a12026404816102ca3542404ce531a35109602993ac873f109421180b4824f03ac208880880f30e7c92f8079024d0c561cc831508e50fee207844c87230e441fd84728f671ecc04d516da2da02da7c1c1e51f050cc60758330a29b346433c8d26a28b19841228666a1cf00cc92150d58b5e009a845c4c525ee13523f7c40f046e0e1c3f74e078cf21c3c2c48e06a0d71634a3c505d8b2a19ec26a4ffb8566355a7cfc7b513453c2622081671f3d2c462c48b1117e138b68a292b69c4f14b40af82bb27c6150a34dc2a92922432434d4e15898a5232703d29702a932065818b050ebe2ab25d4d0dd18f12e9e90d9148961b196c3c34aa1a1ae20fc2c792b08a7719e415b91b082ab4a6c7fd9246810705540b78e1d0106381c29d86791c55020e0b78155161a38a40a581611736201c5508c811c3a020c5d48ba7017e0a2c01c845788ae3c2a29dc16f02aa2c347148aa119023874018853b2536435c41f84af11263852586c15502de38740188b0d1c4e38ac70395252535389e0b78aa102aa32040a581611736)) (q (ReplayFast.packedGroup 6 0x36446ce8b7b1b3d2d1605d82f316922d146928ceb1a2e012c6938671268216ec9018383108a175411e8797278234a44ff86db04be18329a3c4c1180103be1c2825101de31345c7cc9321ba321c5bd8c94870b094486e82510d0e0e1405d934725d22e3ca078033183e5012a07cd911c764bbe9778ef4971f130415582bd057e3f0471d8e3707662e3c5cd5405898230046cc52e99b3e39040198c1f05560ae47e08d57076644cc5cd92e91ce1496e33a925a870b094486e80ef268e321c64a82bd07094ff60bb8bf4a68f09440778c4d017633ac3439133268e34829f3c73926cf168491f525b8b124b624b7c17f059625ba1c2c4c1190e4d9c6474251a4b609441c253678b063b0292dc38527ce479473851cd8c2619927b8c667015a159a5ffc61327a5209e2e79412870b03bc6268d27070a33ac0628826872b00e425885cf050a3dc49b3950924ee0e545ff48279a32012c33c882723ea0e0c16585d52399209e6908d190cf212c42c18527929e1a1452843859a4e03bc62685271a4a4d0441f87cd070a014401c820105da40941548027258605fc1d380cb027e05440988b9a8a4f0e1498c80511a3219e401c84c10962173c142808b1a42042498d883f108221242934385813e346433c8d170562496c69285bb04b64d049d68387107e21142ec8ff70fce40843cb80071ab20c2c188860d070a103c3af82d5889e209c16a525b9a32345c15884c100a240940bf82ed0cf2134c41e8839107e3fdc2588d210b06496c95984e70eee34a4342907b15a21ce42cd525b8cf216cc3078b110ca61cac69484bd0aae1ce469145278b0612c495984e70a4e1ddc36b925b1a513dc62588f70902f092c13d828d0616437c40b53ed907a4ada9f3c67909ae1ef28e6d331239939ce5768e72a7cb130491453d5a58a525a7afc6711ebd4f063448f9aa76f437471d53ad8ce24d042dd93c8879714bc1e553ab8cf213049cec4d3107e4e2e83992eca6af3db49a3c83d1de9418e1659062a6671a147f15271918a20f28f6d20305960e0c831c5d526613f46449883f107a41cc2a2946f0a8535662dd825b1ab1393629485710a85260e29485710a863e5ca5246118b76184246dc2e3016a3e2c0118981055201643438f5711aa516419586ff035a47b451f469190b21f0c07145a58baa418a077cd1d098203bc46d802f0b4a46f47e88d25057a47fc4c191b11ffe1ea42ea866d0cea3db44168e7d2422418c6ce869123421ce472651cda7fe348a8a6c093225b130485bcfaf24513f4668e80ef11b6169485b82bd1fa142de68e80ef1a42130482cd22917732ee441e4fd1a866260a5dcc82d17713ebe017804508fe20f4199825d907a097441686cb1e193eb636994429c9b152c73a4bbd9fce2e6a5dcd4331e1916960778d1d0b4a349c73d91b51cae48544d945a591b603bc68e84c10bde2ef45dc8e710b4a349c01794b905560b8c69382b9268e355c95785d517363c34a3090008b4b367c914825d812600bc02284c108fe20fc41e88411eda20b47fc8f7323423c34908806b047a106c078825d0fc620443ea887d0bba169425f92330a5a064a46dce4d11b5390e41e8841105a3fe47e84deb95ca0d3c20d8bc70bb2224c4208ff9108a1e5c36589ff05a209a43fa806d0d8e183246dcd1d11b634dc68b9137236a03bc72082bf1c6e48546f548db81de09fc0778d1d0d0e39047d686751c8654bc46d8e3c9f5b44b45e34691808a3db4416925d0d223c327ced3ff1c79394639c92909c9b437407744379ca245b220ad30b24090fa6221831084c705b488040ef9a3a1304077802f04c6346472682bd239a3ffa131c02f20fe09648a692dc81df03bc68c8251a3ca391a077cf9d240a20fc86b90f31a2e00b401d9205107e435c8798b45098220f4416921110823fe4422902110323fdc33c8bc70d960114a7692dd00d23494125825104c603bc2e78201207242341178d1b26660cfc1558659047221f44088437061a10541f44f9d8982349c4fe8e71005630027c9cff91d293b8e0168e8d8b06045c1f14e5da6ae3e42725d1bb23451afe0b986be9a3b34748f28e5c9c6b19d482c4e278e2e195439693da8a7300fc262802f0a7138260bf81ad1b7a2e6a6dbc40f071201047d64d598cb2001c1eb831097eb030447f4bc385da40947f6802327f90cd69ad8d5a815f02e4057433386660cd43c746138482184c7e74a858f864e72508c18d099605747b749678a5a1c22308c7171c4d0fce95d84b524750e4e27392b286a73c3c2b78f1081d31d343a9896681c703a400280e2848f012c2648bf5000a454a112c393044a0d4a121c243048e009a1c6c6111f9d0e1e2dd949926810e0e260927084df3a2c7e7948a849f00c4041809c810b09bc50882c505860fcc1c38ed719563a1412f824f0706021472291ff05863b1c3d48f6d071a3b5c01c88391ed22f741628e8517b22a146d882ed204a05fc5e185af26621994769866d236e12f46ac4bc385520e9c01382a901960ecc702814f02612a16264804723423dcc0c38c02871b008c01e80511b6213248e38f731c0a0b2c1c6408585863b1c76b82c51d0a093c12f824b150a02140288db117ba2f648ff87a91eda20b48d08f7324ca106c16884ff1f5d2a165ee8bd9017247fc6d887a90992012c7b680a51ee605fc20d82d10fea) (q (ReplayFast.packedGroup 6 0x19a234fc9571a8e1a7c67d8ef522b620f46bc8f6d105a3dcc83184188d3f255c260869f1afd255e86e839522c20312172c0370b9e0a14720423981de3f840c282e5009608e462e929f2a8620f46bc8f6d105a3dcc78682cb0baa43749984239830a0b940778fe112ae08e486e804b002a4b34625423981de3f8494f883d05ca061404f80c10b1620b478682392265255e62f804b09824a7c8e49543107a05fc416921109ea459c6bd42e59fc203bc17292d318b91a7e8c693a11aa90b960778fe10982471407788411ff23f640c290dd01de06147f082e509821a7c628918d2742314a34fc8411ff2433c07742398b9e082434285a11292255c313862b0b46256c49186a90d3e08e2172c8411ff203bc7ec883d105a0b9462f8f0d0baa074a172c8470fc221047fc883d105a03bc7f081850982070c06485cf18be2dfc6a492111e1a13d42ea811926aa01b46bd824b234a2b6c34287390c5e198c37282e495b7360c2d08beb29822b6a7f0c1851fc2499c62c8d7321ba03141ca52679fc233dc077936919ee03bc02595431ae2130441e8f6d105a4684908817f09ea459a7f0c1851ae63f848b0c037050a01442e78e41896239027f0c18501de35d486e8c5925aa350a7ecd0cf18913e76141842505c93906959808b16df40e499f908c94b7164452d8cf8814f029c8ad89d11a1d2a76395866294e705fc3958558814f33e40538ce894b713ec0898a2691e318747bf90a8902f00bca7845279f3a292c2228d3c8357044c478418581de06ac02588171c82162c00a91611fb2149c93392ef0b360b6c90a915b1fc2316c5b78b6d1aa6061415d8d79096229cc179828b096228544a48a5b0fde0c6c54e52ef8a4e0b6c4f385a1264e3bd2933cac91a21149e8b08fd90096027c06285270b364bbc933915b1af1499e2c584b11291149e0259161013e162c00a8fd90a4e130496693491a8e463492392671aa94d2604f80c509624ccc52845279a22312c68284b10a4d4bbe6288c5b0cf25502966c58b098231448c6924718a6499e41e83b31eda06c28b1c4bd20e9458669b915b1dea34d49b3883c83fb0aec38b816b03f944be16183b3259939060d580ef22b64da46b8883d1eda20b48d0926502fe13d49f3856a902f06ac6ba8d7f102e3524564c68725dd205e0778d391aea3f6462f84b10b16012c04f82f3018a456c77a8a511fc235ec41e873902fe20b4933856a836346847b9817f05960f7a0d5c4c101de458c40b858b035634dc67d8fd918ba02ec0288d47231a491c6aa883f107a20e4176902502fe06c478083b31af20aa429485af2762155a0d8c7cd1b7a34420d5c0ef102e162c8b184c1159212c40d58ced0362471441f90730a4e33bc90a82db19e20aec1a192a50cea390467c452785e619e406285269c83279c67f41b1896213040778ce902a614b40d88cef0d0e471441f883d20e620e483a80a719fe0b6c14c8cf89773279c83a8cfe8363130429681530b160bcc33c9247018a20fc839907519fe1a144a741ab959203bc40b858b098202ec02881ab238a20f441c81b1204a3c040bf8d451c7e4d920d8c4c1238a211c3f0883d107202ec2c581c31a0a029c0d88d4483572b2402884b101de205c2c591630982070c92388470fc22ee49da902502fe06a40d590a9116e04240b281c89773162c2609247108e1f8441e8839105a20fc3e6907300a2070c812817f03622ee40a9939b254e0724006851509292ee69d98d0e8543340c1508d3483630144812817f276a12c40d781b1215222dc084814d03912b260778ac918923f646764ac981de205c2c5916309823904564868705c62ee48e2883f107a20b441c9161189644bc62d8529131a00f499a512f85c606b405b803d225d458683981530a5a029c83a8c5b05323182720c58b09820bcc8c692470192390441f87cd25aa0bb4811905f004605fc15483a70766312c832c1530d592ee65dc929e959331447ec8d2a902f458c07781c319ee35cc5b5934918b202ec0288d43135619e4258859120ca211481091611a1a205c78088b7159235c28b0c051204a05fc8329161108d205e0288816a6933f64699516381de070c67e8d7516fe35fc69c858b1fb2317c02884b122c6409478081ab035235ec85488b7159352742cd8ac8a2c703bc6ba8d391fb2317c25880510b16070c6898153204a4d246bd859b22c62b229a4c051204a05fc258858b16fe13040d881af215222dc08481c920ce4d229dfc0cb21354e4e08488b686871c5c2c59307107e41cc7fb8342a693210c8e242a18982162c923883f0a52211c3f0883d10721f348c6815303064de41509348973301445cc5367a2664efc91f52e98026526a8fec17f1fd946ce1718faca0af1c5c82b51a98d961b34249401d803a46a28d7c17f274939066298d3d1c8234b28b2c34701c542d62209392a0d705ac8354f9d88825462720d29f23763e4231ed07302a614b46cf863d0a85367e04a91ae9a3b42d48fe40ef81de34725a4c5292669094615e8f5e81df094486e80ee968b45942b54385858e516a077c25101de02ec1c284c1168a2d248d98e4116f6367c9744e41a366012c7208f9d0ce24d041c1883d0baa4f049b351b39a6e39ec01982bd1cff46cc60fc66d183d367e16d8e71006619b43448bd51cfe0aac15c85891aae4b6495789b29693) (ReplayFast.packedGroup 6 0x3bc15e82b91dca34f476f94292002382a505d1e51d0d07b640b841103da13046d0803314163ffc2c18db294170af46dc48178822282c40b4adb8a5e04dc83790f89417282c157907f006613042488a731ffe164489c80ee94e7130429d8fff0b06336a505c4c10922282c89c8ada9417282c5398bc1a3ca3282539c491005652f460f91d101de3ac475b9001034a2f0c7004a0b898254bc7f080010a76329240bc41103da10b401982af098214ec7ff85831bbd10b68f28da8882307b42488185082233bc695913918a200bc7468d42882312440c2841119f634dc6b984c10b06134441e884110723fe47c88c5d227a41546bc817f230510462488185082244e42168a0b14e613045e286790562205c62c8c6126362a7e41f84f10eed29ce84f84c11ae2397462d4a0b94162f0433c881718b2318427d8fe10a5200f49818dec94171a145e084c10cf213ec2bb8fe1249600f441e883914e510b62488185098234cc2c184d1107a210441688391ff210b469a913d1d2a313a216c52926aa352c627817f20a9104667b8b3b167e33b4260858309a221047fc8f91189212c467e86790562228c67f868515a2253c52e859703ce078c0ed81e9059233e44c289e314162a7c1df8fe101d60e242168411009e3ef28b7c675294529ce83d8a732049392e125830725ea022a68ac68123a9307e260802b0a752f162608c5f1af609647c8802f25ba1e74340882d1b064f3c94e4bc19aea317c7258f90970b0bb42a486650cd61a143958fcd23fa155a56dd23701dd1ef633c82b70f792a064c68d7a83db07b45408adb1dba34dc01982af1cfd2b6e54081ed0096130456d8edf1d0e0af401991ff0f523db44168f8d23420b2c0bf93ff286e3b6c46e8a4a970719d42be8e1495b726ac56d8eb115d300cc60f8bd495b719e44d587bc91bb1a1439c86630baa23742b54a81a3ca07b2538c2cb26ae3dca4c4c2af00661a042c48e14902314b41a2c137019a0e9c8b741ed83da012c2608491030a0d140328d471a862d5c01c84b11a924ffc6a285831dea211441e88531eda20b47c68419059617547488add149619d433585a70e822dd40f3923e8b4f20b420c85d524ca13d425891330cd61cac39f876f0a3620445408988868b12440c281ed0096024c04f84c108fe0d146b98d3316ce2dac5b48b65007212c46ba867927fe35c42699203107e20f416582cd059e1f9c7b6882d2266468493287190d0a05fc07884f90baa35dc335858f0e822dd491f81e303ce00d45388d0d019a1e442d385dd10ee21f412b863b0a66472a1a2c1ed068a35fc248818527fe2a7677a883d105a10642ea8f6d234205fc260804b1f1a0b2c41f9073005200e42588d7b16fe19ac3a08b75247e078c0f392ed1a2629c60a192c7215200721afc82f10c60d7a4b7c04b1eda20b47c6896f2341228e2c492470a0320fc5888777072716cc1c9435f893615442ea8a9c868b19e402580930982134c901883f107a0b2c16682cf0fce3db441691a1083249942ea86cb01e20d1469b8b73266235e456d85010c7218ec2ee887704ae21f21a2c6790982134c41e882d08321b2c2ea9265108a214c41f8ff70096480c1678491030a07b42c189a109f20d1415885bf0e1e1ddc58888a309de144c31d835f0ede22f439a45bf8cf21304269883d105a26842c1926509ea10642ea883f1fee41cc0259203059600e425885bf17062e146be91330cd61d0439f8b75247e079c40884e714e250a49d58d14902312c495985cd0c46007427245bf8d0a253c3318ad10efa079ca8a43458b060b2c33c8d351d2219ac69d872b0e1e1dbc3b8851305ee1dda12bc2b110ce20441a285bf04ae001a0f6cae903da336c5e092171de92f0657481ed18bd2ba65e081ed15d23b7c83f8eb095d32ba477a8bf70056012c04984c108fe20fc41e88411f5e435c7b683331ff22f149164ae980962ba496acef5229b20fc42090d71ff23f2c18187309fa3468c2b8883d1ffe3db417c8f8c95d300ac26092d7112646c441e82f515d12f060f68d75092206140de914d1a7107b60f68bc11fa24b546568c99269a47fa96ac1ed17823f440a5929f898244b615b86790f653f46248818518b231449d58fd1189605d46294bc1829654c40498491030a06f45e08817253d07b604f80c303da44b2966d3ff18b544b6260912d23d2479465651e9806214ea896c04b09823164628867927563f4426992031896314c41e82cb07663db415491a1004a51b20f6c4c1092207b40de823923d20704015853b057a3a1a5e0cd2b225a350a0f6c49101de130401692cd0a762f0415e81ed23fd2f067438bc51782484c86b807aa59b4a7c40b92bf9e0a350a94fcf051a6507b67ff90d703d94a1e2dd858b268220fc33882b102ca4a1a8e4c5ef26613f46260867909a63f4441f51298966286a3d2d1290f4937ae2fa8dea8f3334f43cc91c8a50f13c45fe52718b1603ba933c583250e4bb27e8cff702e21c5c86184bd1fa1472638b93aca34b49c48d1516185fa268a867cddd01763362599cb33033e31ba7f0c4c127b93f66338867f1dbd3c3633f89249c831d040d3856a95b74afc8d14a718cf2160c9ff895b0a6a3a446a9495b8e2e50f486141ed8ada07b234fc2f514e108e60c280ef1fc208e486e869e92af48fc7b984190b420b2c2ea86698d12)))) (q (q (ReplayFast.packedGroup 6 0x4bc12f8c51025e023c9a0883f04be33bc3cc87cd0bde124401c80512272021212fc6710b764d0441f8ff7108a40843f384c104b60ac49438b111ab20e1c18583110bb2103c16a4085a74a0bb4077817f010a351478093311a0a04e62d7852d027102162c59341107a20e433885ef098212442948b230aae13d4395866b0baa16bc1c380850545033e09780cf1aea0bcc097808f092219c49a085bb108a20f43cb882d041631645b28b69017633dc38c85d913fd082e12f86e10c19033e0978d43025e023c6ba825b0cfe4d042dd82b1275a0e1c41f88450d96175c7fb87e720421e5c6ac8653000e183425e863b065e1aac36d871b09f213ac0678480825f023c105842d025e46d40ae8bf70056011404884c108fe54bc2c1922907c620f4721811d021e3db419992d7178e47d48d082550d963eaa097c42d011e082c01594ed025e2f44758867125ae37ac5e3442d811e082ca70808f025e082c89b853d085a1244105812f297a03bc8d68da8885b082c097952f1d59082e8f284ff011e082c025842d05e604bc5e98bd11d5a3ac416d867126820d3c90189e723860e0c422841b1d6613e42ea85d70bb2214c2c786db0cd60b4439587f50ede1c0c385881e89ff4ffc105c42d025e082a216d1e50859115e1769330885b04bc743812f011e37fc41f90d70a7a287a1adc83f05e3435c878412f892204bc0478b7b098244dc1308f8f0f3a4b5c7fc884109a2018c2f784b305560ae44169211253a175417894bd01de15b427a866d011e17bc6ab84651036513c10282950742488429142f18bde0a4c50e8a170d6a264c28c897284e30b441388192825f4794019808f16f60244260847f05e2336c05d8ddf00964ffc7a182db13ce3d2c33d92a10b1e46c441f883d25b20aac15c8f6d10363f046ab91a103ee0ecc3c8812f1c550cb64c8832c85e31304047819f16f63b7a16bce5f0f1d097605e835a83db48546ab41d78a5a3f9a0cfc0330cfe549a0c2c43105e1023e260849103da075c0c281bd011e067c69b8b7305ae35cc914825d235a33ea16bc1d7033e0b5c6bc435b914e2b8c8aa82ef0332008c34d419f833e023c02281ed0d0e115a0cfc42d033e075c16b8d3482af03340ab80e6833f023c0cf81ed05e60d6c336804508af44cca99419f833e10b604781ed0922075c0c291ad0982416467b419f833e024c047849103ae06140de84c127fe42dc6b8435b812600bc022847f178e224c365883d066614e216bd52f011d09b62cc8958833f023c02281ed05e612440eb8185066e09b47f08b71033d09b60eb808f008a3f8467c408f84da075c6bf826d03ae317c0f681d70922061413680bf05e60cdc26084b114a6023c7c4805516fe35d477e926705ae344a136c1ed05e612440eb8185066e09b405d8b27033e3172136c1d703da09b467d8d731dea20f47b68f73105a106411e85d524ca13fc8d0841b05962114429858327fe35e45b98b7705e60b4433589e722661fd43958d810cda1f8c38786df0edd09b60eb81ed04da31245648c5884db12c424881d7030a3e040f641d7a4da075a105cda9017632820ebc20b085a075c01591d104da484c758426d805647445fc81ed057e00ac04b92130106485474941d7978a07b469b849101de2f0414584b1017e0d6c4c3808f057e09b40eb81df1eb6241a1add3ff06b6287c26090d723a6115a1add1e51d5909b6179828b096202fc48f894904da163c3f89381104a0d6c49f4457a47e1ea221bc4b11f0110b60f6849101de082c69b8437113200ac5fc91d10556440422b842d1d6205cc8ea445785560afc32191ad08ad226621680bb017a514c6514643857e00ac04884c108fe36ac6d48da3285236140ae8c090a5a226432187a8886f124407784371fc254bc01e8ae318c910de529803d1fc1082e1058437057a254e8f28f4688af354c05e91ca886f07b40198e7f268e2fe4867420b886e49b40f6849101de082c705845716663bd222bc2ab057a0ae422b80331aae4ffc77a8ce1107e50a486b8e5c88af0a2c05f8d5708ca29c4191420b892203bc0f68ae9057a0ae422b8cdb05720af40198d5727fe47442328f43012e50a4715820b0cda254a105c04b00660244260847f09a6082c96e445785e60cdc1458039096202fc61f84571aad3ef62c486751c293ebe9b591e092a7513c1258952966702447d7443783da10dc59990c31f7a2fe415582b923ab12445fb80ef017a355c8e5c46505b250bc194824b0cda4b5a861cfbd092252f4a9780ef235a3d0a599d1e517f20af46ef4437886e47945994e5d98123212599c0bb05e60cdc66d803309220af472e8b3301dd10de8f28033092231bc2588ddf057a39747c080ee851309e41448436a0df4ed40cf5001a8e62252105c83d1082082c7b694750f253e0634382f3066e0a2c01c946b1f013ef615e8bf89f23020c96c4ee585fe0faa74ad41120f53a360bf85689cbb13049e545dd8bba20dc31c86529c1700cc9a34bc5a3ca3ac2505d4290105205e2c5816925b10ba638b94e92065068e27d8954815f00e425880b916ea0ba40d180ae88233fdc8398717218605c4a7441ed8822205c0f68a0b098212445e28033227203bc2c88fff09a20af441f8edf21ae47826f6d1e51db92f1601984c1178a32b42c18fff057a32ca5e2c033092252f4a978bf923a2) (q (ReplayFast.packedGroup 6 0x97e12f82a1a1ba023a12fc25f008a0a8477184151a850a867718d7484bf023c15085cf04be0b440328b571a8631442c18ef5050a12c495993ff108a20f46a288531eda20b48998f73083219b434282cb0baa292c56e863306aa169a168c2d104be012c04782a10b9e00ec260867927fe480c26982cb107a3db441691a1083205fc2ea82f718b235c446e82850962423488b863285ef19e426084d3107a20b420c85d5108a214c02592030596023c2e7849101de160c1a78285096216fc319870f11461b5c17b8774869f023c966866b1d224b0c3958c61264a314a168c25f054235d424880ef27fe2a7462f425f85421244077808f098210b412f8583069e173c01d8679263620fc8398ff70f9a20641688c49050a12c495984e712b640e467842d1869e19e412f80f105a10a861c380630542027c06183b71ae6350c7ec8dff238621047fc8448876f018c04f80c3092212cc07783b708ae351c33891c30b06253c71f913b1291115e1db8063013e030c02284c10cf248145e39203107a21042ea82cb105a3fe4908844910624cc46bc44498922018c259808f0076099c48f806d1f76146c4a842a1870e0a846b994ef1a850a8602284490542351c98593408543112433c8bc70baa0a8467d883108ae35e2150c4490982481441e882d242221047fc826700da19e45e3883f1fee41cc2ea808f0b0620c428a895b09024cc417682a0890333e49d08d52889335fca778d48870f0e1c02584491ae6350c33f93df23da35c2224c04b09220edc2248d47268219c48e191f50706160c4228e3f05961754429866b0e561ce45258add22451126260867909a620f441684190baa20fc7fb90730096480c165808f25864cc433c858327fe0f8c6a943b79a92012c6bf867f27fe47d41c190631af50e1e24880ef011e0e1c1db842d80ca2d5c677937518a10ede047849101de097c260867909a620fc1db91390b0610b49338ce8885b3fdc83982c119e20f8e278895a876f3fdc83986790076312425985832742314c9ec94cb12b50e1e24880ef011e0d3e0148cfd18be2dfc9ba432f8ae2510216ad3a10a69097e5b58b6704bd0b4610093a105da0aa44438c53074e1c5c0b8900513064b2c6258c5b22123182150ccfb29de33ba12fccf726ea31620dfc52d27a1064e2868201020904be0ba83b7028903c62589408811f02140978193189e01140478d39268221047fc90cd01e1064e078808f025e021469c9341107a20b44228853107e3fdc8398671032634d412f8ced00960d3c90191c3083205fc16584f50baa19ac2b2872b0e7215b469d8d330e1e1dbc3b885f3037e458c328425f810a04bc6998085025e02ec0c98d35011e34e49a0883f0bde097c68181ad1785097e01c805101761f34248852d274a0bb40bf89792661064e09780851a660214097808f1a724d0441e8f6d01e251c467680bb1a5615fc2a48839107e41cc2f784c109224a9429482a1274a0bb4696817f0766155c84b947b0e5653da078c08f025e021469c9341108a214c338849101de03c46278045178e17540c98d3505a233b490182cb0cd634cc39587391a76162412f4193810a04bc0478d390ce203c44188c4e81e3023c09780851a724d0441e882d108a214c41f8ff70ce22d2c5a781931a6a44f4676804b069e480c8e18419083603c416585d50bb219ac39587391a6634ec2c4870f0ede1dc42f986dd0cb21f8c17b8b1685a346b4a778d2a854b13bc274886683270214097913927fe33b2042c08f010a3e3c7fc8841098248a48de812f1ae9033e33d904a814f1b5c3c34085825e023c26080cf010a317c05380bb19fa3bd49ff883d1af63db441691a11ee6499420c80f10596106c27c85d50bae1764335872b0e72360c36d867b017633f477a884510a6160c5be8b790ede1dcc386870510ce1f24224858316fa2de43b78705103e1f549338192814f04bc04785ef1a9219fc6ff883d105a029c67e804b23ea106416585d526622a02053c08f025e35246ff883d107221143cb825b0cfe17bc2608583054a18242ea80a6854b023c2de85b7025e352433f8dff108a408412d8491098220f441c8583054a03bc9558d57105a20fc5be8b790bde11fc17680a70baa16bc24982a909f20ecc31e8d12854b415489e817f230635ea053d3a505da05fc998866b1af61cac7bd4085819e04bc0478671268216ec422883d0f2e214c41685830416021417980a700960d3c90193ff2386106420d82cb0d9a176416889ff0ff61a3c5b688c113ce1cd45c0825f8e1e448a053c08f0b764d0441f85830f9a04bc2f78491014e312416d825d01de07f462982c3242a0a947748c4b074e05fc83240a78b06023c2dd9341107e20f441c8f6d20e604bc24880bb05b6097c07781fd19e2485467480a70a5a054c5dc425f811e19c42dd9341025e02ec16d88450f2e082c2c18853017e097c67f870f0db64eb43ba860d055610d4a2a425f967e2cec179868913ce11c449a8cf912824f7c207804f009a3ec2042c08f268221143cb86710b76082c067883d105a04bc04291c308321b342ec8b51268220f441684190bae19c48e184f90d9a012c901834f083621143cb85bb0416408441f87e71fee130412d82b1250e2c446ac860d275a0c4400386d90e0e113c197911e810b023c9a088450f2e19c42dd820b019e) (ReplayFast.packedGroup 6 0x46ec5024795998e44246654791a42a32d23c7cd6b0db635ba3b9c0c50d1f12bc34747718ac219aa2a9c4c5031215fc2a94131826200348e34735801a3dba398c2af1c291c66a3f922b1b251c2e08985248e0f3bd40c492188e07044c5a646e180661b7e1578ffe8d9b13c436646dd8cfe2022107c34702da083a36cc2b328591aae15c86aa8daf54f414883690a111b362b8852920824ada357cb431d951aae1578d3c8d1f12b475f911500c23e12334c15d2349194626184c51b91190e41f9073065d18f629481711be1023e0478c5c8c6713bc88e45fb8a5a04da2fcc34721ce3d8454287ac8be3439c86b883f0f5220b4260898d09f6492c00784930be23d822ebc2cb249a15a22dfd1d70a8100667cb8018841f083c07345bd999a14a488d45b789f60d7a2d3cfe51c8114f60af8d0a8a4f06243eb44818096120228ccdf90de63a9227fc1050a1913ae0d3909289d3112c2c681ca89031ee43794449819a40143ca879287d33b844d043b7809601a48ab89d11c3d0bd6225858d15590b560b4953a811f023c12d8c4e8543285c50c42638cfa0fa211cd14b1b7903c611c80a081c7038c0788cd08473149c9e28e4481e3038c655825b193d038ea7e8ed504c23a12047d4fd15b101ee1b88fcf1efd01a6047826304fe023c07180f100d208e4880807b1f95098e04780e301e20edc03490dd183e3b748da913700f7020c160845680d303c4071826300f60edc7e584c100d2134c17a82a11dbd098e07880e305aa355c11c826285ab023c1db93a11bbd08e6071952301e30a8411c80f108920b5444986791dea32b216ac239107a3db47b982cb107e435c07182d5011d112622488930cda1304268823901e2336c8d1858919ce3f8c6704449907e435c22443c5857e287a11cc2a101e2130411c90d7107e224c26884e901c603c424083c509d632b40188a7289d71304a9b82388903130411c90d7107e134444980f1090213a633c85831959120604780f1274231d211cc0e3089208e450f8457857e0adc69e4239890208e4071444981e2038c2248cbf22f5112607880e3011e4fcc24043c59ff632ca17ac30305f2153c3da8f7280f7038c01580450122023c10484c108fe1ea43d690d71eda20b41998ff9107e3dcc8d4929d0e62134c17e85f900f501a60718fcb0056011404884c108fe20f44208f6d105a0ccc7fc8f73234246a4398806905ea53721dbc0e3242e4f9218fd1e70efd03c615080e301e211240b68d3d0473020c160808e81e3038c260845701e200c404b87a9076e4ffc94293051db503c611c808f08ae038c1e280f1063d0f1611c808f0b9e0a1401b80e309821244077926b078908e622b823901c613a49a08dec89d3038c8be883e890345ec071445784724a7c071444984721ef4071442d8e2241b220ac5cf1a390f1681b809a870705bc6ef42e582e634f211cc2a105ca038c047816d04710b961c182e51dbe0ede071928f242619b459e42e587060edc0718d570566026c3d490d7107e20b4025808f09820f142e784b1050a0b9495992770d8a088480186330c6e1754336849b09aa13d42b68522878b37fc77a8f46876f0e0c071808f0062025c3d48f6d262e3dca1c1c3831b721244047802917da4dd4077926d01c50e1e1608082870700a4071808f09820e0c6ab82b3070e026c1db90d705ca20fc02892291bbd0e1e6ab8e5702e60e1a1dbc0e3056600a404784c10922026c86b883f1bfe3d1c6238de726ea47140774383811e00dc41380e3011e12441c1802902c205bc07783879bbe30fc9ba43838052038c04784c1092200c4947867f1e8e311c6f391c126ea03ba1a7c16f288d0c7e8f28db285ab1f141558a1e84bf0acc98f423981060b046ab421185964bfa071c08f21ba038c025849104be06f411c82111aea19c41c185d524060b2caa191c91ae1084604790dd0922097c0de823901c613048e2883d105a10642ea8f6d1ee60b2c02595430bde08449988d448423038c248825f037a08e426091c5107a20b47b68f730596106441f8ff720e6012c2c594852a86023c33f82111af6343c9dc82c11aa508462ea91c881c7038c67b8cfd04be13048e288470fc22104424883f20e616440b2811309e24d7c8cc852514b605fc8c58cfe81c7097c0718591092206f411c85ef05aa316425980452a42350c1718d751fc219c492f8d710baa19a42d08a5104222b4216ac25f01c6164424881bd0472023c05d8d4325620b4441f87cd037a0d3a071c25f25a6038a108c31f142a17d42fd8acf078a2b4a0d5c4b30192253a071c25f092206f411c84c1238a210442485ef01c602ec62f84b3024619c408984f1130a4dbc3448c6081c7097c24881bd047217bc04781ab05a2124412f81bd0472038c10841ab837a12cc09180c90355084612f84c1238a211c3f0883f20e6162c6a49051022613c49af9199144e05fc8c58a4a81c719fc260825f238a2104424883f1fee41cc2c5808f0412038c9dc84f127360e1c08981ad26de289c8c582d481c7471442387e11082212441f87c120e6162c089816509e242d49b781cf01c64294108852b0d5d0e1e9d08d06869f00dc0288201004e032c05d8f01274a4e8482d8d0d02fe054477b8a7684cb0994223831085a302ec028803704024e949d0905b05a2009a17bc6c90d9a481a168c0fd14ed))) (q (ReplayFast.packedGroup 6 0x45243d48f6d1ee64684165817f126e204470f43fd850e44e478890a1199d0ede01d941283633cb46b48ed31cca3cdc15b93230f5e419c0b482250362354c22083b7018a0ff41ca854d199d0ff67698e651aa611047968d6902d23cdc15b93230f62207438b83ef068e3a921dbced31cca354c2208f2d1ad205a479b82b726461ec440e871707d60e9c2238a7720b63a920d8cf2d1ad23b4c7328f37056e4c8c3d48f6d02d208941fe86e31ba606c466783b71d4a0b1416093fc876f00fc3d68ff9261d06c62578f11076e0ecc0d846e39e5a399415b93230f5e3e5c83387ad1ff205a41438f11088e3a9437190b9199d1b8e2e7803b1cca3cb41428051096240242cd84e70b0e151c725864b145d111e1438f111e5a399415b93230f5e419c0b484472222333a223c7791cc90ff61df8f2d1ad239940b48ed31e6e0adc11285ef1e721c8c062892f121a100c1fe83f512c6250449e8715088e04f42068965102a22a437189610efa161c4ac47239e6e1c8c7528f2d1ad23b4c73282b726461eb47fc82871e221e246678259008a4b6a3c4cf2d1ad23b4c7328f37056e4c8c3d7906702d21de69d2817f0b0e4bf2391cd690f123b4a2d4c0c314a90fe69d7929a844b08947968ed31e6e3cd43398f3907f2354c15a85a91d4a3f0c2dd82c914cd16a679689bf1cca35a401d8f371aa60ad43398173146e333c879826721763e8c3d887ad0f5e3c44165900b1ff23e5c332866727b20ba439187790b66139c247849d0b5201b251bc173056a306c4e58dd301361ec43d487af20163e5c9ec82e90b66139c95984ad22663c424dfcd531e5a3cdc6b482b50ce64c8c81987af097a3e5c2c3905687f328dc7698f350ce635a415b82c520c20b041fc8e1f02ba26fa3c4c2b72742296a112cf2d1da63cdc79a867314a6354c38b87891d4a096c2dd8a43162a089454847899da63cdc79a867314a63cb453187891e6e354c38b8d6902e627e40f189628f133b4c79b8f350ce6354c15a87171ad21e2466790bb1f463c4416589630476199c061883121911e2638b8f350ce605cc4fc8b0500760ad460d8c171e72272c6e989632066026c0f084b7097a1ea43d78789105a3e5c7888f070a89298e79b8f2d1aa61c5c76986731cca166c2c38b0494a73cdc7968ed314a635a415b906105820e9c70f937b026d1e263c4873b0f1a12b47dd834c94b7031452ac2c5125d294e79b8f2d146f3b4c79a8ea51ad216c62dd825b0ce600cc158929b1ec6118c3d4801303ee0b2c7b482a9074e0ecc2d88e1e8e8f1d3c0f4874687b70f6ca808ab0944f03144ac4a1d896a3bea509c15d1d5927669bd852f1c3924d62c7873180661cc2499c0c30526038c49247539d8a1d4c499876b0eb22c6a499c7531d8a2afc3a88aba828b05d40a2491b923624d48fd8932926b250417d8934939b258c49dc94107ae24ea13ac27500b23d4a216c2b5085909be2f7826e91b70694704489da76a236a3a4cfa7113910563b0874887b71d8c1ed436f850a105212ed0e504b90b761b782dc93974e349ba465189821942042c20901091fbe17d87ee93930acc78447df8b221f7a093c389024d086618b821885bb0ddc16e494783c6077c046493385fa24ca34fc16f128d10a6214869f1425271e0418946938b16242be8f18934f03bc72d49a59abe356c6ae8cf3234a3422172cd3f05ca3b224a3cd5d02b23422357cec71a7e1abc7644595a5f215422c0c9470b2a1604a498e64874b149ca3e8d96869b015c52780611dfa022a140c281069a118409083a492872c0c4a18b04913b22747d4822c8eb71d843ad4947943a531c73545818b0215cc73145958b2a2bb42be8e6c928b0b040bb474792c225943a389628e9b2c1c582874d1559250e3a38b069253385c05049279252249c498482b92d6128a3b6c061144d0d3e415834f02e235ca3b3c4e3004d1d6e3b3876d15810bfe17f89d9135e0bec4e342ff8eb60bfc17e89a68eb7269418389c48eab32043aa8b090ed22ac23aac7630ec21d6c55747498eda1d5456243db8e921d8455943c793ca27344ea43c1878227244e783c7139503a64a380e9128a250a1e8c3d107b62a4a4f9ca6514c61d7c52a49b1936228dc4f989fa94a32c2c8188b090e9a2aba527c6d526f928ee4ba8a690a3629823c5c58f0b063d221e6c3cd14762a5a1e6c78b07ae0f34549478b95060f1c543453d8142515c29e8d668eaf1ce42cb878a8ea73b147dc8b030ea62ab23a7c74f16623ed43ab875b15850f8652783e1151e0f4c55843e187c20f6c5434a4f949e29941eb8a54944f4b4402f84a2943b4ddc73947b5807e132c4d187b51f191fd601687f4943321047fc8cba942f162c64b4a1594961b6c76e46438c86468a4ffc0c70b3622144a449d1898a31c24c3c58f149525e62c593bc92e7066481248dd88624802453c7450b312266007863e91270bb4418488785964ae2418c05d241643bc06448258f5a3fe44d148198f520bf459c4809a9fa3c323fdc57726a11fd633f8e4e8fe30a1c7a046e1859600f492e46df8ab61672138c4c30dc103ae26280330dbe00cc262803f24f6498c41f883d1082435c7b68ff9181202947c689a301d6106c12682708fc7158425447d782ba14b409547d5897a15423e2c4c326691ef676c8ce88f732a8ca00479d886a0c223ccc4c52452) (q (ReplayFast.packedGroup 6 0x287a14fc2b729550a363d4882d092626842ea93d318d909ee165817f126d070627d8dc4832f13ec74c41258b36087207ac883095e03d2090c16d0bf103d60e0805f01ea35bc0928d670ade14a46ad913919ea012c04984fb098e11fc5b18b6109e23d9c685808d0242047c92c835f20e650ac25f408d807212c40cb808b011a007401180532412143477986e50a46251c0ed8142832f12c413d828d032e496422f90a90e760e920cbc03900a6065c21280d5020e47e4587848f053e4732092c0f51ab6017c27d81c116c62d8468f857b024a33d423b8d66824b00e425880f90b3623c4a4e807d14520bf41768a7881eb03d402f80eb00624a6c3d48125015d0e960cd81bb877210ca092c82d1eda44e43fa84cb09f6012c7b991310935021e02880b9010d03d602f81c10c4a12c407a949d0072166c1d280c50112542402981251242248c2a581bb12250e9602f81c10c4a12c407a949d299a01441d285e7091a0496183859b024a0e6c28bc3a30a2d179e258946b0c624acc31b85e70d6e0e8c9fb86ea891b189402f80f500a20e942cd949d024a0e8c246851c874b03dc81240f580fa01c4811828d024a03d407b83a5272a52cc0a143a5874a05dc0a688fa8c4b017c51c84b10072031404380530a1a0234146944b0b36189427388a90a461b3c49d4625807212c424786250a4528e6a6688f1896200e402880870116166c51c91f90a461b3c30e86b711e21994056913f020d28e6258803900a2022c5ff848e9427004c7b1493ba4123bca454cb93175a4624607410382064e92441c4b10b9e4acc142803916de12c42e782850c6e00e461e90390441070625781c0894b015c258861d09491fd6a558dd0815f02bc78741c18962017c0e08d5b09f62b2c8fc8ac70f4313c46b341c180be07043d0425f9d46097ca3091fe8f4300c494d87a9105a52a412fcf0f134237420e0c1c1096202e44a7421d9cc63c3c2bd949e8383070473184b100be166c2bd8ad08383017c2b7859b09622b42075c2b1056e34c2057cd5b27ea52aa02fc05f015e3b6c8f28d44815f017c05781c1043a33847a780eb04be01a47918f4d1af648bc6f2849f80ba0ef212fcce11af63d34917867f1886310475b82af08c61e848868db72181087e9ec82e90b662e720e0c25f0382087402f849f0186087c62d87f519f1087e33c82b7125e0b146a988a904ce00ac86089250a7610d410f893b110522a6a948c70893f017c034821d0382097c24f80eb00ba22a41de8d7c9153017445449d1a1ee43ca454c8a9077a3d12454c2b70cf24e846a9882ba06605cc404c4b70f65127e6af849f198d097e02f821d015e097c6bc43bda0b64e8483d82ed204a29dc39b90ef0779097e66f90f321ae20fc33c91cf1e81070610e80af00be19e412f81c10526286c4048d350b76121c51c480996f6328c24fc02b035603b429d425f9af2337c87d8d36843b017c03480eb015e08747918d7b02aa01a47918e611bca13147a6819f1d6d087624f806904be202410e882b02ab12b402b8154905719e46af82b72a51087633c803900d233e46e482b700ae12b452e882b12d6009c7a9821d2a7a3a2c99792b2905701a42518dc8901301a47308c071395127e034825f101219e401c882b098a1e2402b84ad0fee128c2ea849f0c6a34d415b912d14ba052c8708a131bf91e260348788905733e45bd8daa901301a473087899abe2dec74e425f9e4235e402b84ad02aa39846f186791a6e40a439841c1a68a096c6514155905622b2075c05f015e03ac7a6867f1af6536473b40eb80be03ac0578154835754d4879415581921e240d581c10b2205520e0ce751b3648bc64841558cf20adc49781c102aa202426282c504be354a404d52118e105561498155101227420e0cde30382337a3c4cd231af2548462d41ab819219e482981aa81d7017c05780eb013e03143c4884b8072015c2568ebf2526128a3c4c4c500d203bc91b8d5e8ef30adc12d91f681d703ac2568679115118d633c825b0b76182442592b481d701a47908d5f1b922dec1688e9c815f02bc02f86350ef236d46a281bd0f1232bc0348ecb1486232c2e78e891db6160c0754a63856e3302521c4ab0bca3ad443c40af80be02bc5218f4319c235ec0348f2309560a1c6f280c3007e3bd48a6894e9487290c02f8679015e12ac52dc28714ab030c4a74a53807638420aac679174e05540158ca29487017c05780690cf23c646638d5f146f49e487940af80be02bc03484af1e4502be257805f0c6a19e40348c051abe3c6460380af0ca24b82513c123022623d24dfd2e9294122a62cd888515a11df609189988c6b017c31a8d450ef21df46da478980d212bc765477d80d23b2c72484af255a32ba3bcc069050e3b2a31ac05f0c6a39dc6bd87791bca01a479184af255a33823bcc069050e3c8a391d045264518d602f86790dc6017c14386348dc7166c4428a268c6b19e407780691e32357c93882b70a9b410c9914447808a3e1a1fec11111e908960df91870a8906c67b5854480bf3cb40d88f371da635a41128f3907fa111c66790f300561eb47fc805f1f263c4202fcdd3007e306c60b85e50956409c7bf805f0dca441431a44479da635a411283fd1ba63cdc15b84af1e22111c6a98173167a026a223c039088e209c7524447809611fc15b80910066) (ReplayFast.packedGroup 6 0x7403d81c1007602bc05082b50326099c0cb871709662b8450d85eb21223eec511419380be03d400e807b0076330c25984fb03262b2a057c1c1007612cc057826714361bd47dd850d1596066c15b835683372b7c50d85eb0bfa09047d99512832f359c0698f0e815f315c6618ccd056e444c3d48f6d25864e841658f7318d901f60b9821e80f703d402f807b0ce635ac69b82b1081501ee03d80f5003a049402f893300ba038c03e80af0ade178406bc2ed257102be6b38ccd1d4643cc3d687791ff237ca03ec0e31a6e35ac79789330ade01747d288870bc101ee07a801d01c60a4c894401d81ea017c00e80758ce617e46b5407182e6066a00ec0f5003a01be0aa8053895a015c01c84a30fee25ac121805309be015495940539eb21b5a00ec05f01ea049400e805300de01f401c807100f60804117823300ea1b148a0407b80f6356c15b80ae80f713ec53082b700f501c602f8053055601c46ad8f0f06a614a416280a102e6068a038c0f500be049400e805300de01f406b84e709f62bdc03882c50142065c6b389cb051a33d4a138854832f139c155821d1e5e14a42b78173247101c636986cf00e2308a06bc2ab01ae01fc0cb40d78556035c05741a39ab6066e95e86be81af13ec0cd8397043501f624585d100fa068c15b80d68347298452f851512ea01fc497407d80fa01fc1558197834602be2128d5a80fb08a42d980af1f4e1bb423782c5014201f427d899515ce2a34553851f07ae2bc43c08afc815f0b14050819b00fb356c78783530a524f6481786be80df00e40c94053803a03d402f806f00a608ac07580af00fa102c17894ab1d4501f66b58d310b7613ec57b407195f617cc57c40538072141c286896b0d320da41bb805321aa1bb4148860100f901be00e8039024a03d402f848b00aa141c037807f00e101be02f80550a0e08ac0f283970d6a1bb41ce85d306d202bc03d80af00aa03ac018840b032e0b240d185b300de4a6c2d687b101b2402c1d98175080e19620f2c05f01d6015428381e5032e02bc111807a832f283c530825b032d088e02f82c9227200c405780550a0e07942d980eb2536097c3d887a90a52402c41c86590e02088c36183ff0ba616ac0b785f68447131c11184690f1a1e142b6950a8457020403842239e2e13ec10dc99515ce037454641e59e26066e27d899515f614845734071834602ba02ac6992a3d007601c80f500be01540cd801d256647e45b78c3d072e0ec200ec05f01ea049402a819b0072174400e899300e213cc270821b03ca35aa10dc2b709e6102c27081e5a916090c1374071a93a17442e5803900e2035e6ad807b8f4213ec573407193260adc205948b04de126c038824503ca283c52382fb14ad01c67e7924321aa01ec9488245058a29bc7e486ff01ae413a00ec5d10b9616cc01c808b003a189401184ff07f21b3c1cb8fa70dda08ac1b1821b00e20aac16280a11252026c3d8900b27b23cbc10e8f0e843700e427f85cb0ba213941fe86a4838335ac14f8f2e833700e47dd819b0446086c27f8071056e2972038d1851ab5015601c80f500be01c495981c10a4601549978e8b0bcd01568fc808b00aa0a84a8b85ec87633a2c1d842a180be0a841d841c181ea00e47dd805f00e2066e95991f9076217f4a8b8fde80e303d402f819b0d461a5c2d5850700e207044c983f88383066c3518507024a070402f45239ad634c412d8a1a838316aca8b81c087f3522c1d8d1851e25070601c8087038202bc56387a100624a6c3d48f6d23e101c60cd951700e10d5e27d8d5a80e300e409280f51f76066c35185070b6603ac1ab8ac700e21e84380803107f1066e07a8a3d01d600e4092805f0ba61aec34c86c30d6a141c038819b0762522c6b5840ba9563cba1d8c49b00f64a440f281e70f1a1d0a0cdc625291601f62f38d6a80e303ac3098071033628ea038c07100fa4894332419b8592148c2cc84690336078c4a7419b881619920a2c19b07620512312d2431fbe22da2f0c29301c628c21fec737252107060e08aca85e316ec2f0412581ea017c09282f1019218946b58c570ce6099c49286f51a3e315c80383fc8c4b0324312812311ea044c08b8c8c8c4b19cc7338cd121e61ea47b6915920a63752178c12501ea017c1788d1f1ace15d42cd84ad1ad619cc56842f181ea017c17885f98ce6179ea548f2e8927031442542f1824a12b402f859b15a215ec2b78e62843b131c27d8acb12aa122c0408af7145617d424982f1105d049607a805f043a166c8fc81250ade179c6b5950d1ab5179e8fc81250ade14a4273859b056e179c3398af106be13ec4d345e785aa399a092cf2f0ce6049210ec0f500be166c10e856f053e35ac33984f115d508762cd8f2f1cc619cc10e857b022652744cc454b83ee1de224dcfcf0c2626b2246c94502f90a36294856f0e2e14fa07ac28d01ea11de25585cf14864022219c4ab24fe294c59b4335856e0cd21afc52905a903d6146805f01ea359c25585290ade2fbc96090270bca13d467a803d21d2198426582cb0e5621a207ac28d00be03d4075828721e61ea47b690e9059644843fa40f581ea017c66680eb29550cd6a558ccc851b03d402f828d066a017c07a828d21e61ea415b835f084b52ac78743a58e024e1a1afc82d26aa017a146cc5719860adc26384fb051a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c255800b003a010c62f8d75050e290c67e914f0f3234e2021c00b0086355c00e812500be130c159819329ca336a0c9cd5709863ff498e4043803a010c0cb800b024a0a1c061819318be35d467e8a4311961e642e78d3883270074005805f0326290c46585cf04e232920c9c4ab098600ac23b819308d23ffc182893e832709c475e4043832e12ac00e800b024a017c26184d5107e211441e90d7204220e40218d57044629546ab84ab09864c7406b8c5f059610cc40693131a71010e00e805f001604940cb84ab14aa130c0218d7508662e9c7584043895649fc27a83bf098613544208ff9107a20e44229021037a14a406b93650aa20b2c364841f03262de462f84331a7200bc12c806d00860c3a0c9cba7095649fc02e81930335065e005801d0436049402f8d570986065c33f8d7f19c60acca7241979aae130c26a883f1082435c7fc8197044735d466d82b31f95065e6ab931d032d086e092801d0016017c10d8223045108ae6938c5f22b233f2111c4c3044619fc6bf8ce31bce00ac01f8fd08447130c26a88411ff2088a114cd7519b63d1c9178dde8447130c95d819684370074005821b0cfe254c6bf421b803a017c261812509aa21047fc800b032e2e9c9d0819ba5763ac20cbcc5f213235fa0c9c03b0325049600e857700bd023e15a8d588007000c0049370811b36a42dd8ddc809f34dc1a38f028017007433c805f0986023c0058197009e03bc2bf924500d220f441c808d1a5e0ac409280c519e624bc0c482c9122e0efc0da83b3127a357409e8f7a824b014407780690cf2491441e88390afe130c5a48d5c811b03bc33c8069007202340628cf30312550448b803d04020f3c013408d81de19e492288470fc220fc3e680690afe070c85a8d4d16be00e410091db20363e74684404f809e066c047404f811e002c00e867905a21b8a005c08f003a017c09281c1001601360348d5c8017017c00e808f043644e409286790ae214a4046847f202e13ec92582f719da2cec903883f107a1f9c4168839131a352c005800d009e013420f93710c7618e439788bb117a2304319880b04ad023602f801d011e04940e0821b227215c40de80390cf235945af8b5b19e634bc95b82b1107e21147fb87e720421e5c10584b1011a24bc5ba82c90e760ebc1df8965027a24f2046c4b1003a017c95b883f20e635942b88ad116b62d7c0f3808d25da3422105c2b10cf2358412d85bb1ebe35641058c3b0616182431c840f059a21d42ef421f84b616eca8e421b80be007404781c1024a01a42bb86792496086c41f8ff720e6357410e83e31a99087616089c71349086e5af89ca838305540cdc4af00a5023e00e867900be023c0648069032e066c07790d318a9066e33c80c90336289c626419b898615dc92388411ff2032433c819b0cf20324869419b929e12ac84c8d24811f007433c805f011e01a40cd819718c234ec6b282b1005e096492581c1107e21046c087e71ff216ec46f8f9483370074047806900be065c6308d650336360413387fa832f017c092801c811f007402f81970cf20494047821b249620f47b6806918aa0a1c62490270dc243a210dc0690cf2086c697924b04b24d3a10dc08f038312ac33c8a5a81af49fc9f08ff0811f19e4149808f124a030c50d84b300ba19e42bb80d71461065e0cb801d00be01a40cd81251aba19e4925883f20e601a462a85cf0382086c7828cf2843714a433c924b107a20e42bb806916b62d7c261821b170a4034176861f08de246a10dc6790436078c0ed93a1077a3a5401081428437492c41f857711ce23a457f92330c8a13c432141c1a01223944718ad709ce4dc4322832e833719e4255843314a9065e00e805f032e12cc01d867900d2049462a8d6104ce15dc4a78a1b15a2079c37a8fbb130a143456f851b1595065e00e805f0986065c2b6924710823fe40e0819b0ada07042619247107e41cc33c821b0a52130c27890a525da0cbc31e814b18961c0462983b308d2102210dc4c30cf215b492388411ff2127c061821d11a2086a10ed099069e1f1a10dc529098615b492388411ff220fc33c8469058a127c06188cf125e250425f86470c920c044af864300da24947e292508383130c0d1c35b248d065e00e867900be130c26988411ff204940cb819b98b242646b941978cf215c44ac849f0185049626191e8811f53f404740f58e2e02be0b8898280f7137c91a4075a6aa20d43d390d080cf52a4798401d803a019c798406b84ce43dc7aa4067803a017ca548d6c803b017c07a807500f6007409280f500be02bc03580a1056a019c62b8ccd0e2e05cc04d87af1f2e16f2033c05f01ea049400e807b015e01ac0e081970142359c29482670ade359c38b8e170f42150c08b802d082221643cf8066832f017c07a8125003a01ec0e08267015e01ac05082b5005643cc7d187ad05963fe40cb819b134637420cdcff1106205fc4ec853d025638720cbd0f30f5e3e5c294856f0d7d01ae0e081bd077e065c133819b1ace304460682b7218200ac8798fa30f5a103c7fc806d008701ac08e80428337065c294819b056e15bc1608d0b13a61e8485e8338833716a40cb81c10ade045c0cd82cb0345079611c83388347099c3d2908e8337017495c920b1fe207544cc4197866a315a0c9c20105821d9a057c05f01ea) (ReplayFast.packedGroup 6 0x360a1fec43d00ae113c1fe83f31e95113e02b8a4f045d10f60348039227a3cac6058dcd0b2e00c4262843d0cfe3c9c39c910909621cf42b3808316ea05fc0d081d51ede42a401e88b6887b01a4219c3f31e39102e36c8d5687ff01f402183ff0866102c89e8cff098a1fdc2ea84ad00ae128c33c90271b02495431a883f1a7641cc7fb88ad09c635dca14858309e2256c29a443380d244f46798d65098a01a48848d091aba1096034858309e21a7c2968bba87ff01f433c8043227a0ffc21283f31bc11096021807d07fe101c205c057149e529c11744098cf20fca203c0690cf244f46e383f389e2160c1f943ff856e19e4a9443fd8cfe409c7a843f988c211641be439782ba4a8c002873486af0ad433c882a83df0564711412789e2476491d407d80fa3504093816f1da1049e021807d024e292a03fc4690b2e3bfc0ce839703de01fc19e42258e2e11fc2968d9f0fca20bc42a8224824f3b445ef8065024e08be2cb84ad045e01842758efc824f4424702852d1a82049c23488e10e0213c472c41279d8e44247028d411dae028422b835680fb010c03e81271add0ec6a1489d2824f049c88489d2824f049c5b18b61095e0ec4234875711c21c7c4c9822e876335b409384af1ad619cc88480a11ada359c3d0817b0e2e27a499c89f8845f12bc39c80570b2e12b4a9e84a300c22644282845e824f35b489e8cf51ab613242cb87392212342c6b387a10a5a049c050846911c225bc38093e8824f1324047c52d0e2e13c42a2896f10a901f6021807d02da282c050407d808608bc79f82b701361ec4810807d011e00e425687f70bd23ccc2788127028a069c8498e250ada2cd2093c057094614140308f3f095e3cf433983bf227a376415b8c2f185a30c461981bd069a3bf41be824b04e60dfc1858311158e3aac36082cd059e113c8db85bb2852208425e899f1c4a049c44f408f808608bc89e8dd91e7e0adc04d87a922663c5a03ec22f008644f479f82b701361ec481087af1f2e1fb480580a1076212bc79e8673011e3aac256807d1e650ec60508dd91e7e0adc04d87b10f523db440e8f17009613247b982cb04763ccc1d3824f0e2e3b921cbc19d03e305d40f84387894a3eea127c17301361ebc7cb87a9105a40cc17484bd230e01c2117c22f1e6208bc02187390b2e0ec4257839700860adc88483870f62093a1c3c22f00860ec415b91090e72165c5d9902100ae529c1c343cf9ba2020c19a43b1a27a0ec46e843bda212020a1d8d10901060d6e15b83351e1d08be02187390b2e08bc257835b072f11a43ab88e113221c7c4c9953c870f12bc182914505960bac77e953d04961e744c8435b8086442411784af00ae1ce42cb830505d600e425694a709460d342b3845507322642117d1090e72165c89e835b1bae3c54711815d066a0aac15982af01423aa401c8469110608047288991045d0d6e88482b706b611a44708701072e0d8c709852d02ba0e1a1cbc2b7221244f46c5815d0a5a11a44708701070f13c42a2880f10bd0d8e15b816f06690d6e15b9109014214f438b835b1c26026c29690830f5d0d6e05091090a7a0adc89e83351b160d5e39c85970cc217542968717013601c43d487af105a3e5c2a2851109320034951817f0acd0cd639c859709920c3c04d432f94963cfc78b8d6f1bb2389415b847f012200c4889804b0f523db48f78810861f25bc3d44305932e08ea14fc0330ded017e8d5809a8087010c0058ed700be3b7c2b8852924923522054ced700d23b3a024c4cb0aea062429492a502d6215442f8f6d107200443f09157008e02a42ab863b03960124906841d0879095e0348e8284370a1c65841c18ce22b42001c1690afe130c5fd92d913061924001404384ae017c261800b03820a7c0218577060a017410d8d43099e14a441e88390f890c1662892bf19dd010e0e0825700be010c00584c3282e32b4015857707523ffc41f82bd21ae3a1c1c39100853f095c00582f700be095c0058069282e3b220e0c1c1053d0bee33890c4853f017c0058257053e0bde0348d3e85430af4a55429f851a52a403785ef04890a360348ec909e21aba138c64d270d09be15e8a132545095e005805f1da214a412b8d4084bf52a476842578ade4922021c00b0086017a10dc671050e351a057c6d3094d010e12f80af0436350c0348d3f050e01a469f84c319de48a441e8f6d1072010a10dc25f04de115c69e8257043632b2137c0af04be17bc69e806904ae091476440af84be34f41378d431a8e1c5c33880ae84df130c69e845704ae3b743388ba1195a34f412b806900de3b2212fcd4108ae34f476885290ade01c212bc457048509162578edc848714a42b88070847301a469e8ec905ca1c5c4c1423385da4f3483d422984e60d320cfc06919e5065e2578f3a832719cc04740438a5215c426190e90bca0b2c330925d0e5600f42ca401d9ac63a7c0cf8f268017065c02f801d0016010c0c984c300d23c746b18e9f0ae2088e9fa8ec08327064c258914f09ce01a478e8b431ac5064e26180691e3a358c79385710325086ea568fca832f010c005805f003a130c0348f1d1ac633242b8802b2576065c9fa8ffe832f01a401584c307524534600803f0556416c6e641938cfe4aea092c1131929010e02184af00de010e02181970956007414389fe8087)) (q (ReplayFast.packedGroup 6 0x19f479d87450b5202047988f1503ce00e40408c2700ca089c33e8f3b096230ac5ba83730b0a3aa478a91391bae13240258d6d055e00cc8a492090f62435c0fb95090fda0bac1258213010e16cc79b85a7091d079e04081e71d51089e0408f1501023cc403287451ada089c0b782810b5216142888f3a8503020479880650e8a355c392871308861182113c0811d52079c11384b1129d089e03280810e8a3cec12d86db2a35079e6b680b922922cf46eb4081810200e40328745050216a41d8867503ce12fc113870f142a2582113c0650e8a02040f383b10cea258c392857f044e44522bfc0650e8a00e404085a903ce12fc14083b10cea01a44b086db1d99079e14080650e8a0ec44c38675010216a403481e70e1e285476484ad0afe2b420f3c3b100d20a040328745130e19d404081e70b5a01a43a289870cea16520f3c0650e8a1c94582845503ce0b9402b84ad2a7a0e1c2db43b180ca1d1404085a9050200e46a08ed11daa1c3c2c2866f0db605bc1d884bf1632148e2918724876311543738b0303c627da140c081007201943a282810b520ec4380870f0e2216ac25f85bd095a16b43a2932d1e0516f603287450cee163c227913d0b32250c36889ca889f01a422745ab8e221c3c3a285a90cee02e4034844f0b5a16aa279ca2109e516de3a285990e8e156c25145ad895a015c0aa88ad28522efa2d5c4ad0e221c3c781858f0db607042bfcadf03ce13ce1c3953c889f3bb46ae8dc7056e13ca1d8c0650102113c2bf83b0889f0ec40328745010219dc22785aa844f12b402b933b2566174411384a30e4225ac27186fd252d113e291844e8b570a0403483b100ca1d1404086770b1e16522d4c4b106a916562918b0508aa1664a1489c68763019433b87450e4a258c03286770e8a1c9414083b1089f12b457043b180d21d1439286770b1e034458284d503d220fc55e90d7088643c46a6428180ca19dc04080390e8a0ec422785a90e1e359c15b85ab096212fc14082c50b2916ae3a28355265642b479745a9889e0ec403280810aff1d14291867712c512fe51091171f523e9c934444f897e0ec603280810e8a113c2918065089e0ec40404355850a173c8a78637222e0d5461e43b18cee1d1410091db058a0ec43878d67056e1654258857e8b2b1d143778fe91e5d15fe01c82850b9e519a1d8c2c50cee1d1453582b71ace1614582845507621662227c6770e8a1c940508711088624a422744bf80ca19dc25f452393e2148c34987208a47080416294cf13e21c8434c869703fd0cf6713872d097a3bbc267425780660af433a806923fe435ca1b883f1b5e492c89e8eca8103019419e80810e8a095c4c3857f1cc233bc262867509aa21143cb84af1a5612b433a8d470db616ec29186048aff0cf404080650e8a261c12b8e610cea15fc7438da1098a4aea2bfce610cea0af40198e151b66155e387840180660af48ff8bb72435095e19e808105ee0cf40408257067a02040328745130e19d415e80331c2a01943a2898700d236bc05c913d04d90cf60408d411d0a3b4403285850e1e47fc067c7af1f2e05bc88540878a5216da040c0870102019433b80cf1a661c3c19e84ad095e1002291c5d525cd10063a28d370db62b7c3738ae0867b01a469740cf810e0204032833d1cc20ac433b80cf19ee13142c784d5108a1e5c20084af1ae5100633b825b0db616ec30640cf895a228c17884c5107e12bc0678cfa867b0ac4043808100ca0cf425882b100d235746b08e350b762fcc41f433d810e020406d806485e33fdc200877681b700e40348d5d16b62d7c61c80da810f01940408677056e0bc419e80571cc212b40438da9098a163c26a8a030596128c257866700a6146e2ad8ad0810f0cf4256808700c90cf603280810cee0bc403483f31d350bc68a490d7107e19dc82541dd898a130c67c40db80d2228c2628cf2810f0adc29e408180ca148c04384b10cee1d147518f2f0db60bc45168080810f148c07580650cee29741648d670cee1d14751808701b60cf477f808313c607744a740dba03216645684087806219dc01c808701b6374494d87b10f5240843cb851b22663c3a291c0eb00ca19dc29180650e1e03ac33b87450a7a1e84570933b158d148e258849f0a45036e4c28a5d01b62b8229ec67709c2444c27387b12566402c2d98bf08a4703ac33b87451a6235ac3c7825b0b7618344408bf085e3096c1788fa71481147e2c28402870f00e41c344038e1e19dc0199149206a1ec43d784bd20163e5c29f840187262fc206dc4030802036c4f1451b8cee015ca9e902725ce092c79785d5062216ec3af860686030aac3a48adf16060c044b040818102258228cd2592585144636d82c50e9225845348adf16060c0604081e914820c0455d4507806250da279d2c305962d1a272c58f0db6214406744e182de1c3c88993430f5e12f42f144bf8e8a02843929438894f268479b44a58a32012c74c449f8b0a4d0c25e924889374af4994446f9e5a451c70e4461889e258a216c23b074e10b222ac9f903c62c12227c8c913f10ff633f86791bcd08be33f86791e8d01f633f86791e4d01961fe807d0086292c0328069089e2d5c1178d3e889f0194525844f07ff01a401891090106380c04b87af1f2e4bb476443fd80fa010c1ff8c2700d20ff46b18b7f045e) (q (ReplayFast.packedGroup 6 0x3b4c76885970e722f7c043803900ca0f740cd8e8502034b0c8ed820105ce040428c81050ad1066e76b84c9057a0c3c889419180ce097a0c7cf671a15049e6b68d6b1ace33d40758d310096096c2dd87a109f615bc4c683e9105e20cc3f3884d2166001a033d139010e0194346866d00ce066c16081ef024e375c6e88d8b056e14b444f817f1315049e02584c9031e0adc7988e230a5a049a0c7c18f032107be79b8f2d1c3e0adc9bd82eb026d066e1df826d00620b9488481910336375c6ea8b91283e369c6c585bb053e096c29680cd026e227c27888a10f621eb420b863b0fda1e5c3e183ab04261834070881503f21b1a0cdc26d031d064688483ce831f442419a836303dd019e04380650cda063c0c8819b056e019a0cdc7f5090252ac70e41918582021a0c7c4c70a920efc13682e913b20a140c78dd71ba22e445ca941f1b4e362c2dd829f026e43e445087b11b12105c37c83ab0c72402c26e88150cb21c5440f418f8a922764018826d098e024423f8491009602043d887a91b12402c81087ed1eda1f94199819b0de646847b9825b1c3a388c5d28191031e0b3418884dd0b7618e431d8659000e1c548f542e984da1fd413dc0810f523db48d0827b1ee50b9679b8f351e5a16c475242859baa3cbc7108155831a0e5a043d13902aa12bc032868d02aa021c69e83dd0fee196c1424257949608e60348d3f04ae3a0a0eaccef202e35120aac08700ca05543428a4b0472261c04380650cda02a40348ec91a7a01a40ea8d3e84733b442c28ed71a7a019433681d51a81055604380650d1a34f433680a902aa442411c853b05ca350c682931b0e2e27d42c1852d1ddd0b9622b80691a7a3b24172833c84730194346808702aa1ce48848597015234f46d88ed11d8e24a46a08e0500961c5c26484570a5a0d6c3d48855013a15149c38005230e20bc2b387cd232d055604380a900ca19b411c8065010e19b40348154847334f47688ed71da635042b781d588ae10b20aac2391d95021e043806507ba12bc34687f70cb6197414281550e8a015c52784ad0946018425781bd0d1e014c45a82c90a92165c88485050ace201c0bd845f03aa270c4da89bb12da107439983891fe50a160aa87f700ae293c25684a300c212bc01c80530592165c88485050ace05ec39e845f069a11441c383c322862c32127c1730566026c3d887af20163e5c2be4229870e1e1a0aac155011f12b402b84a30a0a1cf4114408780ca19b404780d10d0a021c12782e90cda12c41428cf719fe33f42c182b5099e0bc441f428580d237341ab8dc6849f021c04780650cda03443428069049e14d42c78eed25763532127c0650d0a19b4034824f1ac612c415a80da849f01a4288843300d20d5c2838f1e810f01940478685096202840438dd71bb20ad46e8853d19e9021e047808700ca1a140508e1700721e846b68d671ade0ad438883010886161414285cf06de151c945885d067e32da043c0a11c2e01940478685096214440438f171e2a14f478740878a22026c3d78f970f523db43d8881d01421a1433680d100963dcc165840b014219b412782830b0a13c4043442da06612f4038440b9e6210b479942e980d236ea047c0650cda0ba4047840b033d129e78e939d1c350cf638b85830679102e0348d5d1a9a358c77a8583107e41cc7fb83e286b73db4416841924ca175427a85d72661023e1748d6d01420ba470b8d5b19ea019433682e9014203443468d6707d235a42cb91090e72023c68542e980ca19b4068851105d201a4205835b1b75102e336816d0f650d6e018840a85d3028428880650d1a0ba46e88e171e1e3cc404d835b0f52509c79642e981421444032868d0cda05cc04d87a90f5e20b47cb84a709e20ba2253cdd71e2a0cd4253457d82e64f64a6582e881b701a46b280db1ac50c0605083010e4a35b46b7892905921c5c22190eb1261079e0f38f2a8a771304920451b8e221c4c76f451185660adc6ab440b898a14ec205422980ae293c01b822889e701a46b040df868e05b406f44bf8cda50b2075c0eb04da35b2252c8011b7d11860348f1f1d3627145d343b1a03a355c15b8d4c86ab1a140324301855a0ad475442eb874e4182141c6851e7d09b607582af1d51066e2528da6832f402c9ec4087814224a4a3c40818062452404b816f1d4501960328081010e3b5c0cb84af095a1d1477382810dba54420cbc0810152021e03281970d02021c0408e61095a1d140cd835505020a0c13695111afd0a0ea888de684db01940408087095a065c340874503360d54140826d2a223d1a140c4ad09e509b6340858f098a135441f90d703364c742d68d56833712bc34084ad033634e46bf825b2a220e1c50d419b9cc2066c6d68de7154245220cdc58f0d021314398819a844f16242be8f42832f089c0328081010e065c6b68f3102de16b4140422780ca02040438227032f19f40cb4227810e12bc04380811ada3aa40328f310b0a12b402b8f3b00a6118c16584a30a36199a043c22700ca021c340808100721d142d4826d097e258403486db1e4d09b62c786810e8a02e40348d631b9a3c7479384c51a2a1b6c41f83010f66435c50183bb02e60b2c70d82831aad089e03280870d0202043a2822703ce44f42c7826c844f02e40f3c0691ac6373474f89891e39021e0408065044e) (ReplayFast.packedGroup 6 0x5a410e423981de49c40348d6305c600ac0b491e304531eb47fc87af20ce087608c85b524de0722106c2611f2a49bc3eb420b898615c49b241ef866e0566837825c81cb3c140724127824e05620f3cd371e520af47de41d582ba3bea0d3c6751ac9056625584a102b1049e34384ab10f2179425085050a0619847bf873f1eae173431840e5824e03948f28cfc81cb0cdc8f280e482b31a1c2558f7728a101c615f807081cb01a46798b410b06039467d81590d0e12ac43c85e51eee19d456886610ab65142072c671239e20fc83987c110823fe4424802d25da1f1c42d908f022e13c4674814b02e2003413080e526de33c4676833f19fe0b1c9c291090e02190c67c419b8b121c3c50e925a8323437469c41279e0a049a0c7d0dd1a2d05665a08cfb1eee33fa093c7c702de059467541058e2619ec22284e481d74e6c06dcf6b1d2d02a66f194631bd102960b28691295d023e15d8342802314a4008408782b212ea03fc6870bca1f8c331406fa3fe435c41f87b1201619c42dd9299260d019e0d6931105363be2032c2b3056a35b2029c25b0b764e3a00ec01d095e014c03282f71a81019600e80870072209c033806500a601fc00e406786aa0072032c0531a6203ac02980871ace00746b6806500ce12bc6ad86851ade1c3c89e8cf50096024c23f94291a16274c29680cd0f42161429f885d10aa216480587c3041a01ba029c01d00a6173c1db808680a7014c0478065003a1a1452584af047202a2047c053003a12c401c80650cda3a1476b8ed100660af40b7809d0f621ebc8058f9701021c3c3428a4a8103196432a85b3097a41242474053803a021c01c8827003a12bc029806927ea019c89e84b100ca19b434281e700d2020474d8dc7126a3c7a040c069010236946e780331c0d020603484c51146160c5d38ea080a7007425780870072014c7878827003a12bc78a82b70962019474c86850a3e3c5a029c01d010e00e4413801d00ce44f4258806501d6014c00e80810f523db47b982cb0f5a1f0c7b487b1201600c4025808701d611fc0488067096200e4032866d011e3cc4751942901063874066879303ee0aa41d39107097a194c2d994c90419023e032801d0d0a021c04782830b0a13c491d94290a5a388a047d13d003a12bc258808700720194336806f0b66123c273942909c20cba037cbf128520cba029c68500a5019e00e80870072209c00e84af00ca19b489c806700de023c0ea8d3e811f01bc0338065003a1a1403fc4af096201fa037c01d227212bc033865100ca1a140378257015101be336806e80cf019400e86850b32406489c84af0962021c01c80671ade35046b68d5b1ace35a467a870f01d613ec3d0818f1a020ecc2d98b0f091e4cec57a406780ca00743429139095e12c42f7808700ce3b5c7428ed105423b4a033d01901d6014c033827b08de4dec924407f80d2358c69782b101b501be23080a500d216242b88f2480cf3a9c78a8f0f1e223c5c2b9840280a7375c6e8853d1bb10076032866d010e019c00e806f227a1a3403f810507ba023c029410580d235746798d09014f13149ce406f80de029a080d39d19d1029e00e806700ca19b40538d431a7e35149d49017273a33bc83e8d04814f44e40538087003a019c034821c814f44e403280670d1a00743a2866d037a07740348d5f1ac634bc67984d30aee20fc4228ff70fce40843cb820a814b01a4053401d810e00742d680650d1a029403383ff014a0a3403340a5803a021c2d6913900ca021c3468067003a01a43a283bf00720f7433692c30582197c0528597087a040422784071746131421240a580d2271c328912d094d007604380650d1a014c00e806700d22d54766405380ae293c029401da272019c03493f500ca19b4052801d020a101c26292e0820b3a6c5ea8dc6803b493c00e40a580d2194400e80a50aee029e5d392bb1d35029603487891e41019e052808700ce356c032868d16c616b4029c7f70bd2196c2568057094611a401c83dd00a6165c28185670e3a13ac3b68b0d07420d32052d139014a019434680671d8e0f74053808f00ce01bc76340a780ce029476387f700ca196c76b8ed51b621a343368e8500a60af42cb91090ace46dc7028ed102fe12dc1cb40a5814a019c043806525860b04830865d074e1fdc78a8f0f1c260adc2fd40a5810e029c17280650d1a1ce42cb806708d200e41ee80a5179e041474c40a5810e029c172812700ca1a3439c91090b2e096c0528dd71ba2362c2dd856702fe09ba052c12700ca1a3439c91090b2e019c043846900720f74336846305964cc4740898b034e02947878057095a128c2f4834d0a061c7411440a582fe45243d48f6900ca19b407580a5096e46dc6de8e22814b45243d48f6d072e0294711800f0ef1049e032868d0e72165c033808708d200e41ee8f131846041602b84ad09461fdc28185e909d61c74114834c814f019c03280870cda15240298f131b8a3a6478a80331e1e118c3bc82cb001e07dc50882a90766384a033d13900ce021c67a8b6300ca1a3401c83dd020a35a42cb87390202021c03380650d1a1ce42cb8d6d1ad63504234866d1a6203ac12d85bb06b6222443f86590c1a1c040534105810e019c67a81050582342c4e980cd262e21ca082c067024e3502033d13900ca1a340c880671b62)))) (q (q (ReplayFast.packedGroup 6 0x3cc5bd867105d236a2079c02b1bba34dc26282bd1ffe518c3c5404180120cd40348d5d050e35d46b9867105c60cdc0ac8d2100d235747f8817f16ca2da404f859102321364420884710863fe43f0806d0392073412a8269067a35c42cd84c3051a01049678a7b12ee1a245108d770db629f2020c04109fa03ca19ec2e31fe206b40a64335866e013467b8d75024e35cc5f490dd1a650cbe27d918e864f01a46b1430f86ee4e8a180c11702c2488c88042f1a5061eb2175c2bd057e3a3a174c02b1be90b9e2bb93d685cb0af415f8e92815f1b54057421ba6a6086a163c5770b2239da150cddf1e8644ac71540e59eda20f407284d88437020c88040e58aee35ea00ac57718690026072801500120a846288cb300d232a410d8671058e3b0c65742c798f614b465984c30ae201c47c88d3d00664e8464c400998a20a8463d815d1966319c0348ca9058e0ba42628c7b0b063e4426a8009107e435c83982e4858f32cc657818f118a4fb2150c2a100d2224c65442a198a232cc63384c500d232a416382e719120a84174c66d0cea19c452590ff19610a862c5825f054234f2173cc51058e32cc88489eb149600c40cd42c798ce13146598caf031e27b2150d429297e3222072c01501ca01a48f28d3e851b001400691dc81cb005407282ed1062108c3e340e5802a0392142c4c50ae24adc0c6883c850713142a485710a5206340c793ec84e325242ad866a84a3160c96c421d9496082e342804283af13d40c6418f8cda19d4021418d9eda20e47c6855105964ec2072d1e51e0a33ba00ac0e5002a01a40c6833718aa0564077927102d2063c65a879118fa075c9bf8cc921ba518c1058c9d0aae332a0ebc18f0f2231f465a816903ae082e66486751996119c33682e321ba0b0ca278299193a3ba41258cc7006605fc137864b1625063e66480710efe12d48f3404982d60874024418d831e01a462a8c6b031a16242b882511995063663e852d098a33240388cb5031a331c0eb867528c6332a0ebcc7d02ba4b6401990dd19390636262818d290209c4173418f80d2063c2c492710ae21e520c7ccc918d604940c786751996075c077820b04a3518c663420b99922cbc59680490f21075e664818f0cea332c8848cc70a5201c43c8418f9992097c3c8412580d2315200ac0e5002a017419b82e321ca0a1c05b817f0416160c092818f04a219c40eb8c82831f312c141818e84a343945c7858300ba0b8c05b817f04a208e461b4251990601bc5d44239a1ae1f349d391e08417005419b921505c6439402e80b7035a0a34143820b096a32e42948251050a3382105d0e512f2082c11c8ce1232a4052146cc5b189a0a0c0b286cc847301c414680031aa5082e64580711929049662f8c95024a502a0c8c1ad277e050a0c7d04725d9005619b818f047203040c8812704160a843388c9318e6162c0b484c5242a320c2968015030200041cb864d1df50a86336812718ea325467184c50cf6339c2339215190a0604a0c83968417082c1508c6318e601bc17442a1898a485416d90dd289a0b0c10283270d12285c26a8f91107e00cc8398c79190e120c653420ba42a082a008c641002106460c78c4905063134845819084730cdc0c782c70506049c11c8127054219c433a8ce505d6518c66f42eb8ce213142b8921505d6320a150c12705e20a8467042f1a42a19a464242eb831a5204138c39710aa09c2163c3f3058d0ba686e8c6485cf4adc41f883d21ae52048ff921517510b969c383bb0c92367a163c337031e31242629215273a312a0c8d2151895063e0c78191051a0a0c16386710cea049c142946319c90b1e1468c75192a049c671867b19ce518c26281730e0e33820c8c19118a631a464584c5102e00cc64d4191858e064481982bf096e2fec121842d1922518c50b419198ea13140c842c79892317c62684c506860aec86e8c4e847331d43388c72831f08e4146818f0506049c16382a118e90b1e0b982bf0ce219d404d8ce50f5e44242c18f97037e320a150cce30cf6160c77a8ce7107e44245a99073074a3212141c12705050a366ab8671024e32f20c7c1270506063c142c2bf0ce2090c66f428398be19c462e4239847231246348c7504f705cc81982bf1011057e62f8c5b18961c5c0af898284a309440b9826d057e1c5c121809b0f62506c8058cdf0cb216ec86e8ca284db27b4670425198be03d462d4239898a160c26a883f21ae08e46298d5723fe326a11cc4c50b06135441f8ff721ae4374093823902e6439c04d82bf194908e662f8c4f18ba1c5c15d8fea841731d464a908b190907be01982bd230209420c8d4bf1929063ea548ce081cb03940f78191047247941f282871a4a19c41058d23239e21143cb818f0ce209842dd860d28c61b6c694420b850e0174692867105c63fc40bf91a3108a20f4420879710723fe410584f5095217543058261031d097e15f842c84af437469b423981ca07bc11c4133823207243ed87dd0f9a3fe49e3813284730f94077421d8e1e19d44c1419185c607bc11c8287043a349c6bf81911fe205fc13082571af606b468981530fbd095e50c9192843b0b8c0f7823924261eb43d791951ff2419c86e8ff102fe0a1c12b8583136600ac12f87d7043a2e2473d425f843a2e6a106cf4d1d6e0834718425780563fc40d68e770b16) (ReplayFast.packedGroup 6 0xa400494fd04050a0e14280290016002433c82a1050634945318d9c850700a4004800b050620fc86b90f31ae60a3467d42a180120bcca03428d898a00a4005800929c60a848c6802b05190a8626280290012002c33c881729c64634146cd1105823552142c00905e60324014800b0cf2414c69b802f29fa4b7c9408d9c850700a4004800b0cf2134c80784c51bb908ae01690a300d908361588f5e81cb002413380e484070024072c00b0cf20392014c029045601a4142800b0012080c014822b03ba083492388411ff220fc7fb883d0cf20bcc25585e5204e21e4521914f007a13d446585b3051a0a840c68283097a26ac32942a18c7e33b2146ccf91a6a1e646b8422b80d200a41438d5d0016080c004806900520a1c13682f3045609c61058d6484d32264109420384d20024034800b0cf20bcc138828d0186082425584a1129e0f741014271851a09a443c9027007a179400482f3018612ac014800b0cf24ad441e88411eda3fe431f8ced1a6613147c68583059609c2146c26900ba17949dd82ed0ee24092134c269005201a4142ccf31e0a3572134c02900d23574005800900d200a4134826d85560ac482d8d2e84d301a4014822b273e3592115c009001619e454f91ce841b0024179857904164062014c009001643cc86b883f0cf24ad2005c029058e002403480291ac608340058f2700fa48bc6e693a101a20ba2005c009005208342e7803b00d2358c0058dcd04560b0481c89c722ed08ae01f84c500d20ec41748fcb1032440a005c0691ac600ac78e82ed27424bfc04c8fff05d2002c2c4866d05323caa106c00900d200a46b193f51f96435c41f87ad1ff23a7c78e82f3221a28148d1803d1b9a1ee479140298052336c62f8029041a338c004867f07e50836004820d005231d481388790bca00f427a822b19c20b9c142422b805200247758ce70d020fca113c5e50d0a3a44021420d805207fc67084c300120b9c62f826d19b507fe00482f31d8500a60ff8d75001200a46bf82670cfe03920ffc00903fe00a4015820d1bea47946ef420d87fa08bc01f92d4840f0bcca7e8293124907fe014800905e6017417690252a7e20c40bf82e703fe4e8428895251f9507fea7e81ff055e26ac3eb8e0083ff0b9c7e58ba10f5a130c7fc820d1e8503969a791ce8053002417982f9013e131401f80c304d207fc01482e71af6039487a925d0456495c0bf82cb126e344a014c1ff16fe12440148d750f32080c69c41ff84d207fc17384ab013e081c1508f7908ee0ecc7588b870551081e173802b098a002c70a8ba709aa4b64155883d02ba3db444782cb255e11dc700400b85e6089c2b8800b0d0a3d3a0ffc4ab00520c0425082ab055e0a34758820713e208042e7900910f2137c0ff428d851a0c0415782ab09561284014802b007e131440b89fd2852171c43c8f79054e140c15183b5059607fc92e8e0123e61eda146c301005613141464269807e09a418182e71af6179443c8d7509ea0a162948284860709a46ab84ab1aea1794748872525d6360a134c02b0a2209a2180c02b04d33f2c3d487ad1eda3fe413442f980120bcc14380c319fa00ac18082e71bca130c17c4301a04e00f41438b9f092200a488682031b590be66ef857107064b62174c02b0a2246c2173c2f30cda1a04005428d85f20c0c7cf90ca84d350b48b0888e84530b8ca614211898a08420f6c58303d908462618c7083af260434d407f807a075a020c2e300ba01fc7f84009842201040048cac8423084402080091a8601a476482871dbe3b745bd8e8704523b6c261931924a508a60048041042201a47618ec8843b031c09188ee8423010403480c3001236cc7648d43098a3b7c114821d1d0e11dc108421d9db63b7c6a1802b17d20af476e8b83043908a676f84c504523a1c13482119dba494c1088ae484d33a1c0348ec917ce0cdc10142299dbe2f945f08228840717bc25588790bca173c1018503129a252c2d185db10ee21842e286a70d521ac4352895112721cfc81e9116845314e45ed866d0cea1ea45258f6d04d10106020800904520a32163c06919910a360348cc484ab0604a7942298082002419b8c5919b6049c66c90dd16f632820f6c57719ad04ce15d8f5e81e719c426c404181e60b8c020833702b204cc07781610b2200ac114910082670cdc004804101e605641718ff102fe095409981ed09860c0473b41ed85c63fc409982c709a220fc86b9101010639c40b381ec826705fc0d6828d096a2ef401589b3026638aa146ce711366535a12ac0f3066e00240208159051a0a1c44282e70ce2136441f90d722023f2c1748ad509860952174d0dd242a0b92173c2870fe25174737428d85c63fc40d6817f050e00ac12a84b5051a19c45bd93b70b22136441f90d7067a4402146ce6f06f238a4099c5910265095612a867116f6134c41f90d722024edc0a78e0c84ab39bc1bc94d681e70024020825500d2371c78e80f30d0e0a3415e90dd1d350a3603484c51e3a00ac7e58fff286e1ea42bb8f1f1eda09a478c4255866e049c079c0f31bbe3d1c01f82551e860ea44208ff91f2a437475842559e8e437412a4269a15e223a12aceb1261219eca318f4a81e703cc86e802b04aa2dec3388da91d5a3ae4a16883d05ca3db492b92151bf509566ee8f411a6e131417340f3a1ba)) (q (ReplayFast.packedGroup 6 0x280467f4133898a133c2938d2325ee343a095d4630a0a16840d98ad10cb6159a08fc049242a002408087f70baa015c25684a309ea041400580bb1ae633dc6998d211a1a19c495a84c50b76211441e8797107218149c886db1ae2518c6bb4101820a03bc02684f30ce2012490a80090176041c67984c10201041e84580691a11041600480bf0092519408284ad00ae018475f80af011e3bf2082c0090092119405f946505860b6ca26941d1f8216bc34492e3010b0b6c7408084814f12b4785808f85860ebc7e0408588ca02fc16182db289a3f041918025004616bc10283af04ee19ac77e81a1020e156c0f94049a1ba029c00494650176023c09380ef009a0214193806916b22d746798d2f098a012415d8d5f0686518c0d3408f814e002405d808f1aea35fc6ab8d2719fa4da40348105107a358c6c184ad28c64d2c6bd408f814e002405d808f095a015c25187f709ea175408f81331a5a04ac6aa8cf11a3616ec77a8845107a1e5c9a586051aa61b6ca3185348267029c004808f095a00240478057094613d408f87170016058c0be8132814b13c41a38113014904ce4f289e10e4a518c2cd411f801202ec6b98cf71aa234cc690867126d20aec2dd883f107a3fdc41c865902661c4425e8d770aa6518c6b8408f801202ec077804d010a01a46798d611a5e1314338808e810b34b40428d4c814f002405f81a3171a10dc75f9465095a015c05780611dfa116c01c8365023e0b7c9809115037e07740bd8807014e0f1c6ab40a78012519405f81a3222a2e3421b84ad00ae02bc75f80611dfa00e41b2811f05be07740df845b2602128c05d81ab03da04ac67880a71a0d07b638b807883bb42ac1dc83de80f305ec40384e3078227744e78079053a0f4c4e041bf9f861c94a318014835735cc6a88d330ce20aec1a38a8b063229320d1c069001210dc6ae8d630b0643746a687171ac219c400480bb19e6131469782bb0b764f6c32c415f8d1211c439c8597065904ae6ab86711aa9048687387ad0f861ea441687b10fda05b41a382b90066048410780e70bea4fea092c009003a03bc69f8d4d231a358a07acdc12a1e34da076d0b51a9903966a691ff1d1d00a60e4803d2725005602b84ad10d9002e2c185911a410026005801500d20024662400b81ca131400a800b03da03b4455815e80170394014801501ea002c108812b024a020a005c0f501ca131400a8009115631ba004c00900521024005412b801200a4a96800a81eb0394004801505e6032407a9053042103d600482f301920394262801501ea414c63740f581ca1314004802900160adc00a867901ea153463140f58052002417980c900160adc00a867900ba51a463b952a81cb04ac0728029002a07b407a85830b1e0ef466e412b81da0392092c05d12e503d60148009225a002a072c0090052068c0054029805200540924029802a3164095801518b600240058679005203d46294029805204ac00a800b1892002462d867901ca4b0c16082cb1c5a312a072c0290256005410880091892316c2948571001619e495b883d00fe31744228797204220fc7fb8b21164a124462782b101ca16ec12d81aa80ff21e42f2807f204d06ae18586590c7218ec16582cd0e2a002c00486790c1217542ef866b10ee1cac43384f7240d04ae00580090052005462484c518b2160c923883f1fee41cc33c812b189e06ac1f18c528357005416092ed189504ae0148015001631240048c590b06131492388450f2e408441f82b1025631742f28e9118c22c443bb85b309ce232a0afc0150b0631ba014c01518b200a40ff801518b6130c00580090cf20bcc2b892b7107e211441e8ff7204220e482980c90356005400580090cf20bcc17693a11062057c62941ab8bde01741798293189e0ac42dd825b0cb20c2c38082cb2572035c81f8a2f091614da095c5ef0016002433c82f3056216ec12d860920c60c2a076c0150b06164464740e5801208340054029802a0a1c62e4015802a00240058679005203b400a80691aba0054072802980520024034800b0cf23584a9290f2802b00240df8267001627440df800904ce002c33c812b002a07746ca412b80120bcc00a80c3037e099c005867904060adc87990c1174248bc0d587ad086a12d42b68ff900da042414181f303ea05fc0ce814b0256160c6c642838b22160c6cc420380120bcc00a80c3037e00a41018283050a0f7434687390b2e0a34014800905e61bd4816800b0cf2131457284d3059620f43358f6d1eba48c40bf8a24851b06fc00a8203005200241798283050a1a3488487bd19ed0a1600482f30186002c33c82850532165c165895915ca22fa142c00905e6030c014800b0cf23ea44b086db1aee3c1467f428380120bcc06182670052002c33c8925123e1a3439c8597124622fc2628ae509a60b2c41e866b1eda1274746923084070024a908ceb1e0a348200ac1bf0012002c33c801501db0adc5d080ed035500560ff8015001206fc1339350837f06fc101800b001243cc86b883f00560adc0148679285a13642c18ddc840706fc0148cfb1e0a35ca0dfc1bf0012002c33c90f321ae20fc26c802b056e46c4261828300521e2c101909f1e81080e00580090cf228dc0dfc0291ae6080c004800b0cf20bcc8e78583107e41cc17693a1106235540df8d108407) (q (ReplayFast.packedGroup 6 0x1240048003003a03bc0348d63013e031476784c50b22020403e839504463a7a040c009000600740778591009201a46b184c525f5012602494870119012604f808f0092002402b84ad0946000c00e8080811f029c047808d0b2201a426280031a7e491c42382c10fc2095468440a7811e02342c88069098a000c69f8d2f0cf2491c41f88470f821f8402681070766059401a909b22a24d7a047c08d0b2201a426280031a7e491c42387e101d902068ae80fb0101023604f80090006007424980ee810300e4062901280930024001801d0ee5000e00191e5009101be01c80a6809f13c40904003a1ba000c00480bb1bbe013c00180491ce23ac40199369107e435ca4a404f801202fc00194650072013c2568057015e3c2c758808f27aa49cc6ab404f80d2000c78e40298d1211945a9875702661c7c4c9401183025032001c01100920024a3280bb007243741619215289a023c7e08023074e000c01484ad095e128c0578d3709ea3c2c0198379012e435c41f804f1bba36748c9819b0151013e00484af06f2437469b8033012e1ea47b48f6d057a13140278fbd00de230c84e8e3328c638ba037cb9b1cfa23140cf404f9c5239bc0c081308053000c0088009017600a40378069009e372a037c029000600441618fc1074e485486e80490012519405d8437010a34dc6c78de3057a500a014c0030022485486e8049098a01a401480ef009e34dc70c8f1b057a06041cb404f81de01a4a268023242a012400484b105161a1c45b944f0b22042421a8def1fa900a60248003002243740048437017e119469b941d00660af425f400380225134011808f242a4374024800928ca02ec01c86710052020402784ad094602bc3fb8f0b050602340378003025636aa046cb7b1b21013e027808180520044a268023011e4854024800928ca00e404084ad094602bc3fb8f0b16f6131433890dd287652fc5cd90dd001202ec2c1812b234a38f2040c049098a00a433885ef00220204a5f80ee8103012426282c305b60024a3280bf08ca0214194868920324aea014d0dd0092002405d80290119013e86e8049001202ec034815e805319c4008944d0046023c90a80490012519401c8101095a02bc7858b7b21ba01242628e3b1bf6053c0c0921920ba13540728eb28023058c0148009002212bc2568049017600e486e842b009e370407a81730e2e1ec43d7900b1f2e020472686750151013e02481630012004425790dd1a6e00cc014804f03423ebc72a41a1809e00a402481630012004425790dd1a6e00cc2158fbd098a0c7c1218e7d033f518c73a404f805201240b18009002212bc86e8d37006610ac7de82db095a015c05784a328ca00e405f8f0b009e3afc88a845b27aa19b40df81dd11aa07b439d853482c7058c33880290092002405d90dd287e067c3918d930e2e50fc6c885bb275e1c620cfc011001212bc86e82db02c619c401484ad00ae02bc251804928ca02ec01c80bf1e163afc88a93d508b606fc0ee81ed0106361c6d181ef096e4e720b1c4c50ce200a402490dd009e058c0cf8bfb1c6e00cc7de8e1501ca14d20cfc67102c6013c86e8049098a00a415e94bf1c6d058e024827b0051013e008800905b601242628029095a015c0579465007202fc785911503ba020c01882508053004400484af017600a46ee8049098a00a4008800900ae12b425184f5095e519486e82db1a6e47fc3d490d7107220fc0278e6f22de3d24344946301ca23547a0872b03121562027c4ad00ae02bc01c80bf1e1644541a7804f27aa07740bd8900805300a4004804901764374046cb7b1b5100a602490dd00522dec74940298012004486e804905ca1314338946500524c7c04640e5a8c62212046cb7b276d00a625790dd095a015c0578039017e3c2c75f911508b64f540df89cd0632249a008c0690052012400480bb21ba02340088dbb1b4a372c0b9922b086e1ebc07792711f2e1f2c18f4011811a012403490dd05d600a400481631de23a3c072843700661ea43d780ef1f7a3e5c0b487230a6a0044a318d5282c7012426290dd00120c7c12180ef086e34dc790803328c6079a046c04900d200a433890dd05d620ac5bd8e8e805301a400480bb1b8e0404024808d01de01a486e82eb00123c6c74d8eed09620a2c01991ff0b2250dc0b387a90f5e3c7c7b6906728c63c640c4802922ad040602490dd0201057e5bd8da4811b0024031843702be433c0af80090176371c86e8009009202ec04694631b7e36a42f88dda811b1304024800901764374a1f8671086e378404684a5279250d20afc009086e0124262806902be3bc415f8031286e3ca47ff857728c63c820afd0dd0ce2012403484c505d64fba080c06916f63a6a024c009009204046ba80bb19fa057c6939485242a344a0afc15f0012015c25684a309ea01240808d750b062dfca328039017e3c2c75f810909e205142928d132716213a0afc101064d04ce0af846516a6165c3fe410180120404a3281270176067c0048101086e0124a328127009a03bc034800905160b0c16d92150d16069c0834101a1ba040208fc3a32a790416278870a8203002402481050176485408f81011a4a33eca428d108203047c02482c31f820ebc90a800902021fdc02b84ad0946041400580bb0ce204ac2cd81b515a2282434482810266) (ReplayFast.packedGroup 6 0x3dac2a343e58e2e13c40b8800b0a8a15b42968567033a07ca0c6c4cb0319081e031820680a70ac402943d587aa10ba1f1c4c723050f3ea75889c85bb0d9c16e43478a5215bc038432f90b6054a15cc0bf1719083e26b94aa82af1c3c0a3c9610dce258a085c16f07d1039e9aa84f1022e15bc19740e38bde12cc07140ab8a8a461c2a1400d845e13c4194816f00660d0c19a80a1079e05f415c83470f621ea43d687ed103a3db43e1820f078e055c073810b1736032c006814702860e9c0bf83ed07ce02ac389845287bb13c40b780a1079e0ae41a387b10f5a52ac40e87c3078e055c073811703e6032c180826d0e2e0674a5b83ec87a704148768114879f0eec91580a0878f0eec8b280a081c7038c88740dfa5d200cc06f43c3857e02721e0c189040508ae066822a877b16ec032c2bb0091000e00180648777000c49440e38006038a078c00301e10ede001937a876b000c3c7435380060d4a1d8c00313a50ebe00188968757000ca2243a980064e221d2c00317490e8e0018c28872f000c6104387800630aa1c1c0031825028600180a086f3000c5b0436f800635b21b1c00318310d6e0018c1486af000c6084355800630321a7c00318490d360018bc88687000c5d5433d80062f3219ac003175d0cb60018c568653000c68f43278006342a191c0031add0c7e0018bb08633000c5cb430b80061a0a181c0031e750c060018cd285f7000c75442f980063c5217bc0031e6d0bae0018f3e85d3000c73442e780063b5a172c0031da10b1e0018bdc854f000c5ec42a180062f7a14cc0031acd0a360018f30850b000c607428380063cba140c0031e6509ee0018f2c84ef000c6b4427380063ce2138c0031cc909b60018cce84ab000c769425180063912122c0031c41090e0018e6a845f000c73142238006362a108c0031c4508360018df88407000c70f41ff800638720fac0031c4907ce0018c7e83df000c70941e7800638120e2c0031da9070e0018cd08383000c79a41bf8006399a0d9c0031e7906ae0018c1c834f000c78841a38006330a0d0c0031d31067e0018f128337000c6ad418f80063c3a0b1c0031d8d057e0018f1682a7000c666413380063352098c003191904ae0018caa824b000c752412180063a1208fc0031d5504560018c9e820f000c71c410580063a8a080c0031a6103ee0018d4081eb000c6b540f380062d8a077c0031b2d03b60018dd281cb000c6ea40db8006369a06bc0031ba103460018b92815f000c6e240a9800631b2053c00319e902160018dd68103000c6ec407d800636c203dc003003a3912034cd3d0a36292a026c2c31f81012608989be801713c4a58400988ca0bcc19b93610109000e00191e50099000e026800b0012000c00e8069009201446b184ad095e128c2c18d7f09ea3524693935d10822124082404d80160024001804d00f601f42578edf045e536203ec06900163c72024c00b009233f203dc00b1ae90136005800900060074738400b8012000c00e808100160b44004804d0102002c030c057095a128c257807b014d002e040800300120134257800b0cda3f4c707400b80160fcc004804d00ae12b425185050102140c054800b00fa0adc0e280090006007402684af0016034403e82b701b619e40798d37229210043d7870120ce002402684ad095e1fdc001801d0386015c2518505015e0184040939906fa035c34e93a51e0205fc2ae856106f2072c7b88435161a1a3206dce6f038a03ca03ec0d10012000c00e804d0016391c03e824481af12b401c8fbb023d03460018009003a01340408057095a128c2828503001612bc2c88e6f16f602a471d400b80120204001801d00160b44004804d0102002c02b84ad0946140c28280a9915a3c0406c400b80120134257808100f6015c25684a30016029e081850880f712b402a807b2565002e004804d095e000c00e87f70baa02a400580d701a2029c420884900ae12b425184f50209029e0048003003a013425787f70baa02a400580d101ae03cc69b8009009a02042578035014e3c0468840d18cf234940688d1681af19e46998d7301a3096c2dd949901e502a6004804d0102000c0548d2b003a34640e18d430b1612bc6a387f7095a03cc41e8841107221240688d450b36130c0e0865d01ad034602b84ad094613d405793990a0a09cc979953c8153002402684af0102000c6a385bb003a34646a1858b05f61fdc2ea80f3108a211c3cb87e10c12092c9d2953d02fe042482881c8811b18cc45e408180120134001801d092501360048003003a03bc02680810b2219e49784081800601340348009003a03bc0248daf01024fe4391866d031e19d47e98a4a8103000c0348ec880fb19c4978404d80fa01a433c804919e601340468081274234ba047c1ad168a5302040c00900060074026807d01de01a40248cf304da19e404084b1011e357c13884c30a024912047c0090102000c00e804d009203bc0348cf30b22070c04740a789e2044c06d92ec811f01449cc84b116be4e94780817f035e342485481530a5a22dc08481c9022a1f6a046c00300d2034409240818012000c00e804d00fa03bc034804919e609b433c85911ac2403c2dd825b107e211461d8ff720421e5c21c8f5f0616182431c823d1536177a03ec00305ed012600480490006007404f84928093))))) (q (q (q (ReplayFast.packedGroup 6 0xd2e1a2800d05e60cdc13b856f0696049c21b819b065a4d541e5882f064e41cc90a800b01410d2e1a2827706960cb42b78087022e0c9c1aac4f121ba485408080a1078e3dac005434b868a09dc2b7800d017e00540cd83cb064e48541dd83e8868b0a6400682f3066e0d5c1aa827b09960d142f78127086e063c1358152868b0d140a990dd08650d1613d800d017e00540c789a10f9e20bc1a281fe84d74d54417883521ae1e9c3df826a86930afc2044345a1ae0f142044333857a060218fd0dd02490bc6018834484d709ac7e5427daa1e3e6435f422b80560bc494d4187805643cc133882480bf13c408b822a802320b47cb80aa801b00441178329001a43b4098400d802208bc194816f04fa027c0c380c504a2212c90984d7134e1ea402f84c900963db4416817f1f1a0b2c18f84b1072a041c006833302ee241a199c3b307bd0c7e4699330830f0044117832902de09f4174831f175a0ccc0938187134e041c26482bd001a518c90a82c3048616840bb858513790cce008822f09e209f419482e9037e4374a31810704860af4170c66f09c109f6008822f04fa09c200ac057095a2e3475f84a3002a01547ac427da9520ca210dc03f0435091e41790d7043b47fc0fdd0dd020d073e09e8902831305a4024414982d6161c08984f1048d014e339805280d7067c12d81a0802301ac0898011051a161c5a6821106de13c40b28587022649244d4921307fa14ac3d7820920ce3e5c5f581cf25ca151a035c0110226052409182f3013e031c0c4806b0b0e23cc2d0873911f21d14278816511d605dc12380a1027a0ecc10e406b8226054c14c827d02c243c415b806b0f5e0a0c83385e525123a4414041498312004408982f3013e0314425827d0b0e059427882470142052447988eb0b4205dc3a2873911f204f4215414984fa161c278816505e6027c062814902ee3fd4484890b1fba2d120a4c11304fa05942c384f1048e02841d9828b033607ec0bf814901fe459a145c16500621004878427d82260a640c7816121e20adc264805f0f521ebc0bf8f6d105a419c7b9928905960a0439c856b0cd613d49f5418983120a341e082f684df166c47981b58af6161c13d4189802206d41e08189053106d6179809f018a09ec13b858702d200c490984010369091e22093c2842b112c387885683fb164c3aa4147a1ba0bea052c70f0cde1b6c0a34011814a004407d40a580220a64008836f21ba02920fdc7bb2341061e13e803909621a1c8a785cf0b5218dc39c83c90dca0b842b592a91d5d02960088587020202940508113169a48541934181a1ba045206fc5bb1f2a07f43cf40658b7609ba024cfd70135011e19b81268023004417390dd07fa08440c0896705190046008804721ba0b92023c011041205a42c38113202a13c44d487af20ce3e5c0e781c9001646642a383810696061c40240118062037c04f8011018a1a3c0b0901502c61eb43d791530f86419c7cb81e707fe0b92009c66f0389004606f8031066e01940098247008e00c40b0810503fe0a0c1aa83570fee025c15e81810b76044c2ea87b10f521eb43d78d890e12402c3f68e530f86419c25e85310a66012410a80110cae07ec1a485930e35091e06f806505160eac123820d085a0af421e428b806247843d78f970f523da40bb81690b0e12b41c9934b01420b6c1618fc1074e2b341068203057a279c2d089bc802700c40098127008f063c8a981fe80270a2c2f7803100c6024c2c3816923c205dc3d487ad0f5e3db43e190671f2e12bc34383ab08fe132402582471ee60ccc02383a5041a044c278909b057a073c2a380130fde3d8c32589ae8757161c38181ee80cb037c1f9921500ca00c405083ab0786102c3d44065807200c42568161020a025c08987b10f5a1fb43e1921500c90fce19b80df080e00c48f083f3081348540504407880e049c90a83ab0812041221ec1692646017c3d4817f105a48fc932918b0b41102e4168f6d0816255c0c7442d83de456c10143f38f5e3e5c3d481690b0e0e4ca7c825f095a19b489981a10b76067a1c9c1670b0e53e41c994ae81bf037c86e90810255037e216843d01be0c04876843281bf044c091809f018242040e18115202a16ec15e87b10f5a23b43f687c301be0fca216c0310226048c04f80c1066e10b4173812b024205845ed88eb0f5a1ebc3e190671f2e0b941ff8176885b00c40898123013e03042168301022a049c0b082bd23fe068c8a988eb11da1eb43d781f30f86419c0a9909b0196114a216c42d0fa20a32216c1270fa210b408244538b0e05f40e483f526c5113e3378132887b0b9c0958121085e0712219c28d020a0a0c217cbdb21b22f5a216d111031d0f0627881650226457c00081131b8506d604f859b036a24540c083c088570ecc47744238896108a0c4c161202a06243d78425a0ce53ea211c1190b0e31121fec3fd05f510762c985870501105e0b38fd707850ff6019828d23c21ebc83387ad0f86161c0b4811309e2426c0e483fd078d102e0c7947104f5019605083c729960192204d1ff0f5e3e5c83387ad0f861ea47b682bd0066044c1ff818f00be3dcc0bf82cb225e02840be94a10196050a203c1690062100e8f084018f5a1ebc3e190671f2e0ffe2c381130016426c0e480a107fb032c54443f3858602821f3c4f10672) (ReplayFast.packedGroup 6 0xadc02f81a300e607cc041809b0f521ebc7b68f971ee64ca41659071026501ce15b910900f219dc099405f856e1794748805e808f0034002801d0002005419680fb007e0a64023819b00e64ccc191870f0b0a002a039d109064613c442d86770f3e1044a1480a0808f0054000800d000a007404f80c3065a0a6481385e500423a44191870f0b0a002c14c83230b0a067477f81430e4a045c4ae81df11ed00160008015001a0bcc21b804700e6001403f821a814b10140f7407f8056003488480a501420eec15f83c30f5a3fe403f87171f8e00442c2815e814b50a4006407f807e0cba002c00500e7003421b832d0666054ca31805f82661c3c2c2801182de13c4a6291128003005404f800100c60044061805f00e61a3403f81c5050606cc33b870f12c6148c103407f8d1a061c17280a5149501ce00691090435017e04f8063018603d407d86730532017c19183b50d1a055a02fc0f501f6099c0069109064e0a641d8805e80af1a642e4401180020054002801100ae0a0c0d992130e1e161406740578002018c21790dd07a50046a318014800b0a64a3183230e1e1614002800b864e0a641d883e6800b161408b83548003003404f80570002007418f80c3065a070c25982b70ce624ac07181530076093c16280a08003015c00a800d00fe00040e1833302a600140f99463026619bc387932910ba402c32c85bb03010016884844f00f1000600a9463001603840508001050606cc12285850a5a09f412b4001802a518c00580e101420afc403809300e61c5c86e80110cde1b6c2c2872d021600040028033069a0cf410681a12652089442e88550c7218ec80588531ed220b432c87750ede48f424a84190b7210fc209818b09f2176425c410b8e2e0afc1e1902b0f5e12f47cb86be8023057c0fa811f0992012c296815b0f5200443d74073857e07fc86e810500e63d940ad40e1801a02fc00440d58db627ea005c00d002a518c01280a107760afc86e803107861ec43d487af201620b47cb80d5050606cc2c2800a81ab01cc38b800d09e2002c2a2856d0b0a12d490f815f09ea22e2039c281020a19bc3888fea804b06745da80bf00720bcc19b84651dfe05d40a28021004a035407f81eb1e160d944db856b00e60b7c124865b065501fe02b8015001a0cb407a8299017e01fc1939463064619bc2c290dd0012040430880a080ff02fc884832309e219bc387858521ba002408080a10b760aec9f194b080af0054006809f00fe015c00e831f0186070c15b867302a601e40f9808301361eb43d787c31f2e4ca40998739265204cc2cb852d006213c4066889f07ca03840bf80a102124fc203cd109093e04ca02bc00d002a01fc085946300f2015c19981f30106126c0994057817e12b415c805680f3054c05f84ad00f1015e25082f3066e00e488a8ebf00ae01bc78584a301421c949ea845b03d901e625082f3066e054c01c91151d7e015c15c806f1e16128ca3180a10e4a4f5422d82810e2201e2085d1090156070c1998153026613c417040ab833a2ed41798337007212b478582db08b61d040dd407f865a03cc1bc801d007202fc25691151d7e015c15c806f1e164b14251946305b60284392845b053207740f64015802a01fc1b78087a1da0a3200ac07f060201fc006801d086e005417c82f706de042c146407f815601fc0aa80870bde045411381a704aa0d8c1ad84c9056e43cc93a88af0f621ea43d6811d021e0b3c166900b105a3fe41b084190a9e21ec17e85dc822b045403f80ab02aa021c0c690f30f523db45f1817f105a4d5492b84cb056e22bc165800d03de24dc0508353031e14a4038418d8bde132c0b182a7058e09aa08ac07f01560d1415b8155001a027c00e80c303460d1c0c68114868f068c27d803b040213fc49682c501420d1c0a94345801a0c7e00e812a844f003400e826c831b520c8a4415580fe02ac006801d010e290c46585b302aa0954136827b056e43cc3d8900b17e2089c13941559486232c2d988790956453c813803d09ea1794006801d0996063415b815521e622bc3d482cb107243a4335866d0d0a1cac8dc90190fa905560a981150a5215bc0aa9148831b04ac17281210a5215bc5ed8155831a1ea2043c00d0156007403f808704aa07040c3826c810f02ac03f94a9001a00741728153030e0a0a03fc0ab001a09dc07d801d065a0a64294856f010e00fc13b84cb005a045c9ad819b08ee01fc86d8100810f09dc055800d003a0cb407d829901ea099c339803f0996003401684f1010e216c52487b5064e1e7c0bf82cb082224dc05040ab86960d1400682f3066e02ac093843729520d8c1ad831f034e09b47e584c90f5222bc93a8f6d105a047408790f50832106c11e8c0281570d2c1a28155072a0edc101839302ba0c7c00680bf002a069c264804b21ba0494019809d0f521ebc4168f97265202ac139871708e21a24a0e80a0874b057401884f1222603343d487ad0f5e20b43e18f970b7d0e560aa834506960e540d383a503810c7e15e831e874b132486e8125009e10221cac00d002a0e4e876826c82ab0d2c1a285290ade055401f802b142201c40509215048a10bc1abd0dd041905561a2834b02aa0d5c0b7921d10aa3da489a83e903dd055600680150666132c1ab815503e50d5e2b7852900e2102200ac0bf0029)) (q (ReplayFast.packedGroup 6 0x2ec00e80eb000e01ec0df82e904b601943398b9b049e0354050400781d6005c01c848f00aa001c007406182724cc2003c039091e001402881170b0e0014028803323c21ebc7cb90670f621fb40b48039091e16cc9d2817f05da01840e481090116092c0038d4f27360374157821303ee009c154813f01b1037600280bb04aa06b40f34007800200140288169006647843d79067274a05fc0e481090116092c0e583890f621fb417680bb000e0a9c16382e7057a1484086821314ea07e49674007800a05a401991e10f5e419c9d2817f03921ec43f682af01ba001a075c039091e16cc00293a502fe003c00b80bb003a0d34083833d1a6e048417d81690ce60adc04d87b10f5e402c810879720ce3df413284bd0c7218ec2c382d50396072415284390a4204343e482530c19005e0078061000a533401c80bb003a12c424780eb020e048417d810102d20adc00b809a81d70634258800501760074a66803901e62e64194805105da4e94143860f030a022485480eb0a1e022c73c85a11f06145c1be418d89620014a66803901760144019818d054201ec0b491e10f5e419c17693a50c1e05fc0c280892152292c045858522e906368a482af002f1ec43d7900b20ce16cc00280bb003a014417693a5276a183c0bf84312152022c0848089002e090c5f882e881131ce400a401782d24672007c061000a533401c80bb003a0144117829905ca0e0c08282ed274a0a340bf91ff0f5e419c00782830962123c04484312152022c084816129f64a2413d87390501003e14691ff0f621fb4810900b0f520abc04886730ef246dc0c9800f002e07dc25e80a105520bc407cc3b303fd03de95383268113533401c80510c1e02b407c80f70111045e01c8fbb0d6a264c0454103800a02ec00e8283072e06ac0df819f01ea07040b4811681ef188c75d4061800a0644002818d01ee0ddc1b48039017600742cd8103131e01847e291190521018600280bb003a166c0c68061020603dc4c7837706d2067425886ed0dde1a5c3a285ed00861dec834419d86f60dcc1b494cd00723abc07bc0f7274906360c68005032306bc9d2418d800a02ec00e82d083174e940024187838206b41224181826a0c0c33b81c4826b19f433782e681d703ec2258322800b0004002801d01de029c06b858701a22cac11140d1800203bc06b8001014e01f41458084817f1f6480d405f8b0e044c01a802989e203aa004c2b502d6017c40e903b10ba22349dc40058002021400080090002035c0008029014e00cc15e800502d202743d887af20163e5c05f80a10e2e4a940769463010241ac83a84e7097a509495940bf8002029c15e8033000a05a404e87af1f2e1ea47b4921500de088c241808080df000490a804d28c6088c1db83a7026a03b2014c001000a029c25680af005202840008033057a4854111814f10ca027407687af28c63e5c040848301ad00a600080a709620394019800502ce0f0c3d887ad0fda1f0c1de400580020014004d0dd01b5001600080ef005202140008081017e0c6406880d7000a029c15e911302de1ebc7cb91bf01da01bc00440058142000406b8181000a03920c0c00105761c3c2dd866f0cb222446c4950f014d00a600080ef0002021401480a10576029c00080d72956518c07640298002021405382bd0002029c06b80bf086e52ac01480ec82b702ec049836f0056478c3d68ff9046a050ca2f82f882af09dca3183228287478c3d790670285054e20688230899024e0a9809304da52a419641338046449208bc091011a0272070c2ed098e13ec2b78529105a20e41f1855102fe1cac05b866b007a2362046c4c709f615bc29487a90f5e20e49ac8f9707c6154431c863b119a46fc2a1841f011a1bc2049c00102a602a419680e10266045c049909f0191024e04980e189e20c043878585009e03840084117800202a40ab82ed016a40440d6811682af0b8c4f3411782ee053408b4155851a0adc14c41278076049a0a3c6390c7620ea0a2c0d7014e00c41ee827f01b5029601591e30f5a477c05241438b0e3dd2098c58709e2044c01880eb03ce0594201412b8062161c80a94a924921eb412a852d0f8606440f341178192048c4758113022e04c2025c02b0095049e2e7908c822b09640178ff90fd209a2071c5bb02010386199812a81ab0ba490a82c10766094408380cf8a960aa2055c2af05f5027e0b394888027004c021405388821c5c0294093a8c604ca043c55f11a9013e15b804e80ff163410a407988f21c944ee405f88821c5c1f54013804a004a027c67709c1011e27881b1067100963368677008500563a2820a801b1c4438b8280800b10dc00e4001802a0034000836f000a0a34012801d060200ac023804b86760842023d10905d642840b784f12426161417c87af204e3e5c01085471dfe00fe38980a0804b00041468005184e0dbc0068437024e0c047e382f8800b00041b7800d000a00740438300800b0004181836f002a0034049828d21da0c04a31800505d60be42c284c900960094108815d0a5a11fc01884f1019a0e942a082ab05ae2152012c2f9004a02840278146800b0a341818c27070e02fc055806f28c612b499580a1100e1c940bd82eb0e260352000c01500020014023805f007e1eac11582e480e7057438789de80bf003400e831f02a6) (q (ReplayFast.packedGroup 6 0x31c15a8441121e23fc48282c90f06080448690950ce60e4418a812700f5011e00e802f000201f4294804700690266000807d0142026401a8529008e014a04cc01d0056014a01bc0370102000403e85730a5200d4387801d005a4a340294037806e163401a870f003a014c0b4916900563bec00b852d242a021201bc58d003a0284222803700a5022e01a82bb21ba01aa039c169028501268b485750306489c1af823900921ea44318f6926f204f428a855480cf06640f8405591160fdc892404782e615bc5c5401d800a0152000c04700ce0074061808b00ce0004042852d006a007402a946300a600cc01580728003019c0458035003a50a488480330b0a027433b866f0002005a023c067011600d400e8099002e518c019870f0b0a011c0429215013a19bc000c00100f5011e00e805500a6057402340998116019c01a801d013215b42cb80330e1e19dc04e809b01090276033808b006a007402a9429014200b40b8810b00a50266033808b006a0264019870f0b0a0274042942914b102760198585006a1c3c00e809b8a5a0154029802b03a9026604580672212026404240478a5a011a04cc035003a015419c87290f5e43cc029408b80ce019203fc07f155e0e3c4be407f87120e2c4cd406981160a62033c1a513160bb48088aa30046222c033913d034a3fb41d3805900b6017400d8021235a01fc1dc901f03c6159427a82c50e4a0eec0508093055653ac17693b51fca026c259848704ea423419f80c1005602743d887a9103a20b41f68069001a0be404c921081830a6457783228137453c2478fcf266101fe55180231116019c16282ed034a3fb402c805d235a498418290c90d1a185c8a78fe50ad5019e17681a5235a2a8c011888b059224dc89e80930556017401e909f00fe019c02585850017026c005404b8e1e012c1b740bf8d661c82057c68d030251244fc408381060ec204dc0110117111c0c7407f82be0c8c08f907f1495019e14c82e5221a0412018c0c50062030202fc183017d00e69918f99116100de0888c44803b0074018c0bb000900269b98d4e800f024c0048161000e00dc00280390f5e419c089818b02fe06b40da81c8800f00dc0de814d000a001c2738113006200e43d687c31d2e08440ff82b70b0e46bc0c440398136484c0aa4037800a02ec173813105c90026049800709ce001405d800901f60dbc0808113006e0a640b2805f00fe0c9c1918f01002900de08080f506de16ec00280bb01f619cc1588113000e139c14c81650b0e2ff43ed91912749002604980370012001201bc093000a01448118005017600dc00182e7057e03ea01bc037000a02ec07d829902920dba01bc3bf037a00140be80bb006e04ac1724037807202bc01b8005037a0b4201bc0cb01361ec48108441077e06f40be8039015e019c01b8007000a014405d89bb03720354045848b0459019e0028051000e11f49cc820100ce413c892408b80a202ec06a808b06264e5c84340d584960e6418480d508e502be0828005017604840a482fa8073024c0de80390b36001405d8209077e032c05782c902fa06d44de4039800a01449cc81bd007202ec00383bf01b211cc8438399090a022a06cc007077e4ce40de80050176001c10483bf06b205f405782c907a9035e16c82dd21c63e2c1e780b50046075a06ac2cb272d032e0b3816b053102be1df86ab055a03ea000c001028902a600092ce814f00040ca408d80020b4a042c0010445020600080ee80fb0004076407b80020392035c00101b5019600080d680c300040574055800202a2029c001014d00d60008084806700040404017800201f2004d3a10141001e0028007007202ec00e8051001216cc24784ad05a24e8482d820105da4e9401a8f01014208ec155802702fe0c140a890c9019603fc3368563002e15b4019844105ce097c07d4009800e00e400480358532001405d82e5003a055402882d12742080417693a51e0208ec0a8802702fe07fc1d3809b01964db2004c005000e00e405d801d00a20b449d0905b04020bb49d28f01014208ec0a882ab004e05fc18283a7019619b400b803501f60dbc2c38008806b026c95187b103ce065c1084033802e072c3ed90d70f9a026c07b401786524a8c5cd400f865215d413b4007802e003c0038101006a00cc193403586de001405d80fb0202007419480f500a602849d2817f035a0ecc13b912502ca07dc01a821f084a1faa019c0050176007402f8328800f00149d2817f001e005c05d8091000e12b402a816900660a9c16381c505ce04840b185bb23fe0af42c386210f521ebc04680490e1e3da483380dd0236072c0a986ac806701540b48091000a4e940bf805105da00e405d8033069a0cf417d81a1056e4c8c3d4808d1ed204940d6933102720832019c05502d2024400293a502fe01441768039017600cc14f82af0f621ea43cb8f6900f6019412d806b072e06ac046810300c2061a03dcf69000a4e940bf82ed00a202ec17c80e105ee06b49988139042101961578033000a4e940bf82ed0072014405d8065020606b49988139048901960028051274a0bb405d801d0b761de433981f70c12009c15485d5266203f202ac005274a05fc05d801d00f606fc1748107134e452412d80650f522e6c07081ad04e1001e00293a502fe0bb400b800f0072) (ReplayFast.packedGroup 6 0x1d140ab8005006602f4004800e80370da48b8400f86520c9c0a6805e801300145948009001e006c2c0400f800a4854050800f001202ec0498047009a009414081b3064601c401b82e30a52057c8cd8272804b001405d80930012003c90a80a1004a011c026800d0e4a111402480f50cde16845588321160901260029215014202ec0498009001e0134222804900560afc1e187b10f5e2074833809f03960e9c0bf9310808f001490a80a10092011c1744025a42a002439280a1004a014c175916b051900960028009004a1602029c0050012014c012859c80a7002490a80a1001a2962026c049048606fc194822f0cde00ac08540498752032c194400f800a0bcc19b906f001d00e63aa875b00721d943ae8aba80731d6c55e876b1631003e00d8005001e1a1c83d80091f9a00e418d8fc080730f3c002402787b61d32007c005001216042ce85ef05e60cdc05d82e30d0e3eb401c800f222e0134013920f0091009e002800905c61a1c007804d017616742c082f3066e3eb401c9117004e024c08c810f06860cd4117824305d21c3c53f8ab1015208dc11e8a350c3a2c02024c99912ee25f44bd80491339013605f86fb0ccd012620783d70ec60182013c09306fe0474094897d070225ea007c00505e60cdc34382e31f5a00e400485810b3a17bc05d8093004e090c08c8049001e0dfc094807e8093001434380bb0ef9009e3aa875300ae480437d850924fa1c8435e898e801f001417180090b02167405d809305e60a04121827305d60c2c2948119112a1fcc00783af0e2a13bc29f885f1b12478c191400f800a02ec179899b155e29f4803840f11ae28ca004c00505e60cdc3a2801b0092166c17186891f5a00e4029921520ee00242f7800f08ba422439d8f57009a0dfc37280650f1a14347df87270a3a1a9c0138aaf14fa2c0c207823720020c2a013c3af15e2144c575400f800a09e402d8e7880130014171868920ee437490a80a10036012402982f3066e3eb401c859b017600248038fb7001e0c5c18e802704823e6a013c039009a11441d083e11f7e1c9c34c89b8801f001402490dd0d12006c0074009800a485402482f3066e1a241718fad0072006c0378027017641dc2cd800928f611743c68fbf0e4e1a6409189b880df001434482e31f5a0bcc19b832508ba081440d4027800a0b8c34492150092009c192842700d5009e90a90dd266e0124050801b00a61a242cd88d50e76109c35c83cd0013001490a829d0556006c024805305c6166c004805d1fe204ec07e8027077612244f04009800a43743448049003602ec004809280d741ec0024065a0f21794372862f10d61e32030c30b112a226c3f98829011a0d741fd400fa1c60bbc0074059850603d403981be80a706d4117856f04e101265948004807300141b48373035245b2007c00500920b8c01c82f3066e02ec049804d08da014c155800980c2003c00280bb012601647e587a90f5e20b47cb8009024a068402284c70b4a125a004c82d00560244130824d037e0a0c0d583970382067c0b4800911624d6402284c7092e484438a84db028d01861b7830305f211ac17d4053800a0b8c05d8093064a092c0298059001f0a64194819b01ea003c080804501be102202cc0050176024c1a48fcb0f5a3fe42a7819f21fa0682029c36f051a0ba417c912723c5013600290df22d901264018004808f056c1464039a366001201bc16b00560afc08588710bfe53e201ac00500b206a40584033a1c60012018c00102ee0014000904d2966431a00ec005003600040d690b0803700140d680010176024c00e8021007a017402c94b502960b8c04780b509ea142c00d84b30d0e199c2ad873900ae3ba47cd831b0baa186c018401b800a007402c805d0002023c28586a30d323f9400d8033091e43742e94033800a007402c805d0002023c28581ad05c602d47f284f5004252d40a5805b007a008c00d80bb01261a1c247860f03a6279c36f85d5071a015c151831b006300c401580970f521eb44168ff9006612644d3403383fa08d40af4031865207f41914025835a229200ec2290009005e119800580ca02240268047091a009401b803300a6011c040801d006a01ac0028e910bca44440304005806e00cc002803900a6011c0408169003a478c3d48f6900de005c035825901120134018803500f60a4c339877912323e8c0fb83f529bd009601b80330072014c023808102d200748f187a91ed201bc00b8089077e00d403e8015004a14a403d8fa300920b2c04292c30766033c035408980a60074023808123c61ea47b48169007200dc0198035056e01bc00b404d80a60074023808123c61ea47b48169000a00c401c83bf006e00cc5fa806f058a005c035825911fa0a4c00a808920e2244414d81ce808f011c00b8053003a00d415b8001004a00dc019801500f63e8c16590f30f5a00e4961806b0b760452023c00100fa14a40298039006a485486e804d010a01ac1d382bd026d00a62c380288073026486e80a10132022c04d814b006a1c5c01b803300d6014c02380390101026601b8033013201ec00a8001013603440bc4099802e00d4050801d04ce19cc04c80811392014a04dc0a1013202040b580350e2e00dc019809b0116014c01cc03928c601f204dc0a1013202040b58005006a1c5c01b8033002e)))) (q (q (ReplayFast.packedGroup 6 0x2782039c03d000a00d4031806b82fe001c117807301124b2404c40358e8a00d403580ec807b005c0028063013200f415b802880d70004033c081018100f6002806101f500d63a2803380d600ec30a808c804f0e7406e401b84020b14059400d81e219b420a8026800b001400d80230179001615580e1001a00cc7aa87a91ed21eb407e88c70056001400b8745006a02f404080eb00d600f402f8fcd0846036c03940358556038400680331eaa1ebc83387a91ed21ec440e8005002e1d1404680bd010203ac011805f074e05fc96586ad09d2028403983f107ee4c347e6861501d100ce00680fd002e1d14079836f06f203dc33b803501421c9403d844313f2080403c89dd011a03442e78032806b03dc00680fd01d60fdc487400d800a03f41dd8083001a059419483b3017100360b780058e8a03f41468299001a02841c182850146019c0418161013e00d411783f90b320012033c0e101fa005c3a280e5000208bc2258111120a019c47540e5851a0a6400680a1055609ec07580e501f100361df816d001a1c9448740fd81fa05ec0be80570102017a07ec3f501d703ac05e40fb800e09c404c94ab045d03de14c870f06dd01f61b5837500f903c607880270eca1d6458e40f1804e2afc3a58abc81db3f3404e40e780c20382065c23f00e101d613b807503350026065800881bf018c04cc0070651018e03180988127018c091407180c601c2037c06300dd01b6031806c80ef01dc049406180c2024a028c0510125036e04a844881a73e8c00b40a58ade467a047c065211d022e04080a4811303b400b40038006005a043c0d3002d021602b812e80e7000402c8b9a80cb099c00b404d80360fc406d4029800e0ba200bc08b0052021c0008089002e021402680e5009a023c01b82bd00c9005e01480870002022406f801701ce01ca00bc029010e015c00b4029800e00b4088808b02ca13c40148085003a022490e83d910b1038604980510179010e02b8936802719b400983030cda038402140ef856e02aa076c4d70651030e165809080cf030c1cd807c802f012402340098012005a002c067000902be00480ae81d704cc00240e595b6001202ac05500090386004813480f3002403c40138012004a00ac0090029037e004831e81bb00247ed40dba24a0012021c00900850366004818081af061400240d5a6420012068d00d0009033e00480f081974e8400240c991b60012063c0091fdd03168b6800481870e7c00240c1800a002482f40bfa1de001205ed023000902ee7f8800481734e0c00240b7a416001205ad2c1000902ce98a800481634ae400240ad91660012054d03f00090296004823a81470bbc002409fa18e001204ecfed0009026e0598004813300240644091816e001202dc05b0009023e00482e6811b0024346408b80120b92044c00904a9021e0048250810b00240f3408185da001203fc00908f101f6004847a80f7002416440738012058a038c009052d01be004828e80a30144002406d80120a4a032c0090241018605c800480bf02d4002405d8162001202cc1ad0009015e0cc800480a702b4002404d801203ea024c05d0009011e812800480830a1c002403ba0d2001201bd319000900ce01d8230805f00241b3837108f5006e4458004801f2944007875d0ea21dac562400f801e1d643b28b1e801f2b043a58ac2801300140198005008e00bc00489a7050e014a004c02f0036063c002800f0176024c00480a48037001405d80930232003c02382e30056006c0a780970f5e419c1438ff102fe050c0e481c70ada10d40da841d00b21a2483b8739009a264484483850209006e0028047005e006c004820303de0104122804d06ad00be002800f001202ec049802f17364a540ff402f801e011c024821d008e003c024801b04e2518c12187af1f2e4ca4117401b800a02ec0498057008a00dc00d800f008e00bc123898c80af00dc02b801b005e269a02bc00521ca00140238287003600bc029c1bf03f60136002800f017637dc049401b800a152402380bb0126003c0158009009a07bc02e8053173615ec08c82e3050e02dc122817f061e006c0db841701424374161820d052a0af4130897080a70014004804d21ca07ba026c00500120bcc19b800f0176024c05181591735012600280bb0126003c015814f22f1011e002800f0012084402390e505d2053c05d809305c6017405b817f02860a32023c0050176024c007804705f20bdc00082e9252a0a32023c005001e02ec04982f3066e0be4051815905d100be8b9800e804b0edc13d852f03fd003e002800f0d0e097419480050176024c007868701ea00940cd90dd02021a24191836f00120c9c7c7879f20e6120c14c4025800a437408080bb0126003c34380f504c20dbc2dd86890cda439419480f5076a0464306917f00d9003e002800f006e0b8c05d8093065204640cd80f305e60cdc00490dd11aa00940808bcb005e469c011823504ee055c9cc80b70f46164c144817f20ce07340e48435289e054201bc0050067002405e80d6804b001417180091f3623542d78bca801f001401980bd05c63fc4194836f001202ec0498119001e0c8c2c98025036e167c4cc866f099a03d2012c005006602f4194800f0646164c05d809302320b8c7f8836f008203d41da866f010e2c0c5108998801f) (q (ReplayFast.packedGroup 5 0x3dc1b780f52012038c58a401981b21d14046803f0ff200e42b68018805b012c01c4019801600143a280f701be115401080828023005c0058003000a1d1407b836f01be19dc0088019004e2c1200cc299000a037c000827700c200b41b787450c3202d40cd847f008a0204021930d064e020c0fb8095019a00648df403f8006092c00280410cda012c01f80f701be0044558403f802e00fc14692130f62408418880370155012e3a28026807f00fc00b82b706221ffc86b9112807f005c14c82b7007d01063a28027002e000c1258745007225a40258abd155a2ad407b80410c9e2bcc1884041802e0a3417a85730081012e3a28003007225a41d0801701b219dc33e861d051a0d3c1d1836f02de484c3d78f9700961d84382870d15562aa42d185c110de24743cd84ed1549012e1468ab1210a1634020c2f700020ba201fd0bf21e1009e2d080010b31002e00580170142110c1dd817b13ba1c4c388828c8017007445380050e8a002c0138059019e018c01a4027801600f2007c23f0cc900361d086e900e21a541b887428017000c3a2800100ae002c7e6800f267a0032005c3bb0142005c0058011056600440028061002e110c001824b0e8a3d543d89021103a098c184831101b219dc3ad87610c3a25a48758a95140e277455c8ab707de0864365823d106e1ac42e1834112fe0cc443e4011800209dc2b982988017005c05084430776000c4eb8ab1079a0f441a8822113e5000e0028745004e00440008061002e166480c8003001e00e47e6865f011a10a4020800b00ae0272010c057000205d4010400b80d2012c0054003800a004400087452032166401381d903c2000c009808d00e6250c1dd8083004302140104003800a00440f081d900c2010400182ab00d2013400880010e8a40642cc83bb007e27ba001c0050022078400087452032166403c80a10776000c4de4079800a00440ec804c80433f343a181410042035a039c00500221d14046802700e6078c0f480ae80e700440138005007207843014029815e078c01c4011804e014c00b803d000e01ac117803500e60c1c008870f00510046003822f0132014401e806b0122005c01a843b08861d14067816f0112152403c876b002101e658c8a6d13f628340bb83f5025a2a6405387d310260eb432f8b1e80e7014c028803d00d602441658099000e08bc0b780350112005c0138fa10ec61da4522405380c60012026c0470046013201ac0510132005c003822f0112024490982cb0f62408418686770051009e0028745006a014c0ec802680a7001401a8053002e1d1403981db03a2015c04182ff011a189c4f289d50eca) (ReplayFast.packedGroup 4 0x24037805b047e0242004c00d000a002c0ec806100060e6400480710196016c0484009801a0014005800f03c207a4004801113620b040414011801a002c0078459000a07840f481d90002000c1cc87450da228fc01086a10106031432f860280131d140068003001e18a430e866100420022007c745000a002c00184750842022a006c745001601f4017807f00060e64063836d086a037401a801b00dd002e00b80030496001401f844b0022003c06c800b007a018c117816f0112014403580c31f41002e00c8745001e02340058003000a00040308021001a020c01440198e8a003c0468011002e00fc2258003000a1d3c1d08969145a247400c900900da0182007c011002e00fc225800b0006003c31586190c46006400f84e700760014030802b00021d14012401f8022000c00b803f0896003c311862b003200043a28619091e007c01d865f2619003e3a28011002e00fc2258003000a00b41d089690c5a187400c8061004e4024007806e804f000c1d08745123900960108fcd004a009c146821705ed009e04180970f523da40128017009e07fc853817f0139006600b800500c608bc174808900ee19dca6484e08023000c3a28011003218b431580270071006600180110e8a28b400c401180061d14008808d01b200644b486e90d6e))) (q (ReplayFast.packedGroup 3 0x414c8277016e017c04d819b02fe029402840038006000400a83228013000c00280010012002c00a94a904e5002e0018001002a0a02004c0050002004c004800b051a0a0c006800f031e021c028806100b9003e05d80ad0596034c030400d800209ec0bf805721f207fa005c00501ce001400480011f961eb47fc94a9011e0702004c017006e03ba002c017000a09c411780890652444c3d48f690192019a002c329041e08ba001c0030e8a1c940028009007a000c3a280550102008c06a8043012202c4054808311ba00cc4ed4005800a0144030803d00d6011a004c00100a5000e002800300160e64006806103b2) (q (ReplayFast.packedGroup 1 0xc018801d010623aa001c001037a001c049811904dd000600280090006000407a800b00c2019404080750532012405d80bf02fe0794193400b8102) (ReplayFast.packedGroup 0 0x206f400380630002001c0de81190126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35661 : (runProg 6 (evenMask 217) (s35661,get4 s35661 0) p35661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h74 h85 h98 h102 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5209,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1544,(R Z6570 u104 104),Z1544,Z1544⟩,⟨Z2662,(R Z7317 u118 118),Z2662,Z2662⟩⟩,⟨⟨Z186,Z3794,Z186,Z186⟩,⟨Z1029,Z5587,Z1029,Z1029⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6773 u110 110),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2879,Z7501,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z555 91),(R Z4755 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1212,Z5845,Z1212,Z1212⟩,⟨Z2181,(R Z6917 u70 70),Z2181,Z2181⟩,⟨Z3158,(R Z7718 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z726,(R Z5013 u36 36),Z726,Z726⟩,⟨(R u27 Z1395 27),(R Z6097 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,(R Z7033 u70 70),Z2445,Z2445⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z5382,Z921,Z921⟩,⟨(R u91 Z1580 91),(R Z6615 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2684,(R Z7373 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z317,Z3837,Z317,Z317⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5714 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6800 u110 110),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2941 121),Z7538,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z608,(R Z4791 u8 8),Z608,Z608⟩,⟨Z1247,(R Z5953 u70 70),Z1247,Z1247⟩,⟨(R u44 Z2239 44),(R (R Z6940 u70 70) u110 110),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7787,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z757,Z5058,Z757,Z757⟩,⟨(R u91 Z1429 91),Z6166,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z7083,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z971 91),Z5412,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,(R Z6677 u118 118),Z1620,Z1620⟩,⟨Z2755,(R Z7408 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3886,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u85 Z1122 85),Z5750,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1959 37),Z6838,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2980 121),(R Z7637 u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4855 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1318,(R Z6032 u70 70),Z1318,Z1318⟩,⟨(R Z2351 u38 38),(R (R Z6974 u70 70) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u119 Z3257 119),(R Z7833 u110 110),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z784,Z5100,Z784,Z784⟩,⟨Z1501,Z6353,Z1501,Z1501⟩,⟨(R Z2562 u34 34),Z7124,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3750,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z5484,Z1005,Z1005⟩,⟨Z1644,(R Z6730 u70 70),Z1644,Z1644⟩,⟨(R u119 (R (R Z2853 u103 103) u117 117) 119),(R Z7458 u118 118),(R u119 (R (R Z2853 u103 103) u117 117) 119),(R u119 (R (R Z2853 u103 103) u117 117) 119)⟩⟩,⟨⟨(R u10 Z481 10),Z4539,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u119 Z1183 119),(R Z5784 u36 36),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u121 Z2100 121),(R Z6875 u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u44 Z3072 44),(R Z7677 u110 110),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4898 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1377 27),(R (R Z6070 u70 70) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,(R Z7005 u70 70),Z2427,Z2427⟩,Z3278⟩,⟨⟨Z817,(R Z5150 u36 36),Z817,Z817⟩,⟨Z1518,(R Z6469 u110 110),Z1518,Z1518⟩,⟨(R u119 Z2621 119),(R Z7162 u110 110),(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,(R Z5270 u36 36),Z883,Z883⟩,⟨Z1550,(R Z6590 u118 118),Z1550,Z1550⟩,⟨(R Z2670 u36 36),Z7339,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z190,Z3810,Z190,Z190⟩,⟨Z1033,Z5606,Z1033,Z1033⟩,⟨(R u102 (R u98 Z1751 98) 102),Z6781,(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨(R u119 Z2894 119),Z7507,(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨Z565,(R Z4759 u8 8),Z565,Z565⟩,⟨(R Z1222 u8 8),Z5850,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2219 u108 108),(R Z6923 u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3167,Z7726,Z3167,Z3167⟩⟩,⟨⟨Z733,(R Z5019 u36 36),Z733,Z733⟩,⟨(R u27 Z1400 27),Z6114,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2449,Z7059,Z2449,Z2449⟩,Z3314⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z927,Z5390,Z927,Z927⟩,⟨(R u91 Z1591 91),(R (R Z6619 u104 104) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2691,(R Z7384 u110 110),Z2691,Z2691⟩⟩,⟨⟨(R Z324 u8 8),Z3860,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5732,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6820,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 Z2948 57),(R (R Z7543 u104 104) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4802 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1251,Z5958,Z1251,Z1251⟩,⟨(R u37 Z2278 37),(R Z6945 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7793,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z761,Z5079,Z761,Z761⟩,⟨Z1450,(R Z6272 u110 110),Z1450,Z1450⟩,⟨Z2511,(R Z7089 u110 110),Z2511,Z2511⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z985,Z5431,Z985,Z985⟩,⟨Z1625,(R Z6713 u70 70),Z1625,Z1625⟩,⟨Z2762,Z7429,Z2762,Z2762⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R Z3991 u8 8),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z5761 u36 36),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u37 Z1971 37),(R Z6853 u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7654 u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4861 u8 8) u36 36),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u10 Z1327 10),(R Z6043 u70 70),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2382,(R (R Z6979 u70 70) u118 118),Z2382,Z2382⟩,⟨Z3266,(R Z7839 u110 110),Z3266,Z3266⟩⟩,⟨⟨(R Z799 u8 8),Z5115,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1505,(R Z6369 u104 104),Z1505,Z1505⟩,⟨Z2571,Z7140,Z2571,Z2571⟩,Z3427⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3757,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1009,Z5503,Z1009,Z1009⟩,⟨Z1648,Z6737,Z1648,Z1648⟩,⟨(R u119 (R Z2857 u103 103) 119),(R (R Z7465 u104 104) u118 118),(R u119 (R Z2857 u103 103) 119),(R u119 (R Z2857 u103 103) 119)⟩⟩,⟨⟨(R u10 Z485 10),Z4659,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1188 85),Z5793,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2118 44),(R Z6885 u70 70),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z3100,Z7684,Z3100,Z3100⟩⟩,⟨⟨Z686,(R Z4902 u8 8),Z686,Z686⟩,⟨(R u91 Z1381 91),(R (R Z6079 u70 70) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2433 u103 103),(R (R Z7011 u70 70) u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3282⟩,⟨⟨Z823,Z5161,Z823,Z823⟩,⟨Z1522,Z6478,Z1522,Z1522⟩,⟨(R u119 Z2632 119),Z7169,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z905,Z5333,Z905,Z905⟩,⟨(R u27 Z1559 27),(R (R Z6607 u104 104) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2675,(R Z7347 u110 110),Z2675,Z2675⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3817,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1037,Z5648,Z1037,Z1037⟩,⟨Z1765,Z6788,Z1765,Z1765⟩,⟨(R u57 Z2929 57),(R Z7514 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4767 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1227 u8 8),Z5854,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2224 44),(R Z6928 u70 70),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3173,(R Z7771 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z744,Z5026,Z744,Z744⟩,⟨(R u91 Z1421 91),(R Z6137 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2453 44),Z7068,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3645,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z933,Z5399,Z933,Z933⟩,⟨(R u91 Z1598 91),(R Z6627 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2696,(R Z7389 u118 118),Z2696,Z2696⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3873,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1108,Z5736,Z1108,Z1108⟩,⟨(R u98 Z1860 98),Z6825,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u57 Z2955 57),(R (R Z7554 u110 110) u118 118),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z639,(R Z4811 u8 8),Z639,Z639⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5998 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2294 37),(R (R Z6951 u70 70) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3235 u55 55),(R (R (R Z7805 u104 104) u110 110) u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z770,Z5085,Z770,Z770⟩,⟨Z1476,(R Z6320 u104 104),Z1476,Z1476⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7110 u104 104),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3727,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,Z5441,Z995,Z995⟩,⟨Z1630,(R Z6719 u70 70),Z1630,Z1630⟩,⟨(R Z2774 u38 38),(R Z7436 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4035 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z5770 u36 36),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6859 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7661 u104 104) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z674,(R (R Z4865 u8 8) u36 36),Z674,Z674⟩,⟨(R Z1354 u74 74),(R Z6053 u70 70),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2403,(R (R Z6986 u70 70) u110 110),Z2403,Z2403⟩,⟨Z3270,(R Z7850 u118 118),Z3270,Z3270⟩⟩,⟨⟨Z805,Z5127,Z805,Z805⟩,⟨Z1509,(R Z6377 u110 110),Z1509,Z1509⟩,⟨(R u98 Z2587 98),(R (R Z7146 u104 104) u110 110),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3446⟩⟩,⟨⟨⟨Z175,Z3776,Z175,Z175⟩,⟨Z1015,Z5535,Z1015,Z1015⟩,⟨Z1652,Z6743,Z1652,Z1652⟩,⟨Z2871,(R (R Z7476 u110 110) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4741 u8 8) u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u119 Z1194 119),Z5819,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6890 u70 70),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 Z3106 57),Z7701,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4937,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1387 91),(R Z6084 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R (R Z7022 u70 70) u110 110),Z2437,Z2437⟩,Z3288⟩,⟨⟨Z827,Z5177,Z827,Z827⟩,⟨Z1528,(R Z6502 u104 104),Z1528,Z1528⟩,⟨Z2648,(R Z7299 u104 104),Z2648,Z2648⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3599,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R Z5377 u36 36),Z910,Z910⟩,⟨(R u27 Z1566 27),(R Z6611 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2680,Z7366,Z2680,Z2680⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3830,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1041,Z5705,Z1041,Z1041⟩,⟨(R Z1789 u36 36),Z6794,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2933 121),(R Z7531 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4784 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1240,Z5869,Z1240,Z1240⟩,⟨(R u44 Z2230 44),(R Z6934 u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3180,(R Z7782 u110 110),Z3180,Z3180⟩⟩,⟨⟨Z752,Z5038,Z752,Z752⟩,⟨(R u91 Z1425 91),(R Z6146 u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z7076 u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3339⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3663,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u27 Z945 27),Z5404,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1614,(R Z6655 u110 110),Z1614,Z1614⟩,⟨(R u37 Z2706 37),(R Z7403 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨Z1112,Z5745,Z1112,Z1112⟩,⟨(R u37 Z1881 37),(R Z6833 u110 110),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2976 121),(R Z7561 u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z644,(R (R Z4828 u8 8) u36 36),Z644,Z644⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6026,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2342,(R (R Z6956 u70 70) u118 118),Z2342,Z2342⟩,⟨(R u119 Z3245 119),(R Z7811 u104 104),(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨Z774,Z5090,Z774,Z774⟩,⟨(R u85 Z1487 85),(R Z6337 u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2552,(R Z7115 u118 118),Z2552,Z2552⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3745,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,Z5462,Z1001,Z1001⟩,⟨Z1635,(R (R Z6725 u70 70) u110 110),Z1635,Z1635⟩,⟨(R Z2779 u38 38),Z7443,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z455 u74 74),Z4239,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1177 85),(R Z5776 u36 36),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6870 u110 110),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u44 Z3066 44),(R Z7666 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4885 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1358 u74 74),(R Z6065 u70 70),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2407,(R Z6991 u70 70),Z2407,Z2407⟩,Z3274⟩,⟨⟨Z811,Z5144,Z811,Z811⟩,⟨Z1514,(R Z6461 u104 104),Z1514,Z1514⟩,⟨Z2604,(R Z7151 u104 104),Z2604,Z2604⟩,Z3469⟩⟩,⟨⟨⟨Z181,Z3787,Z181,Z181⟩,⟨Z1022,Z5559,Z1022,Z1022⟩,⟨Z1656,Z6765,Z1656,Z1656⟩,⟨Z2875,Z7482,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z546 91),(R Z4750 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1205,Z5828,Z1205,Z1205⟩,⟨(R u44 Z2172 44),(R Z6896 u70 70),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z3123 57),(R Z7707 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4980,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u91 Z1391 91),(R (R Z6089 u70 70) u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2441 44),(R Z7027 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3293⟩,⟨⟨(R u1 Z833 1),Z5188,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1536,Z6529,Z1536,Z1536⟩,⟨Z2654,(R Z7312 u104 104),Z2654,Z2654⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z866 65),Z5220,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1546,(R Z6572 u104 104),Z1546,Z1546⟩,⟨Z2665,Z7334,Z2665,Z2665⟩⟩,⟨⟨Z187,Z3795,Z187,Z187⟩,⟨Z1030,Z5591,Z1030,Z1030⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6775,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2884 u55 55),Z7503,(R Z2884 u55 55),(R Z2884 u55 55)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4756 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1214,Z5847,Z1214,Z1214⟩,⟨Z2207,(R Z6918 u70 70),Z2207,Z2207⟩,⟨Z3160,(R Z7719 u110 110),Z3160,Z3160⟩⟩,⟨⟨Z728,(R Z5014 u36 36),Z728,Z728⟩,⟨(R u27 Z1396 27),(R Z6098 u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2446 44),(R (R Z7035 u70 70) u118 118),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z5383,Z922,Z922⟩,⟨(R u91 Z1584 91),(R Z6616 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2686,(R (R Z7374 u104 104) u118 118),Z2686,Z2686⟩⟩,⟨⟨(R Z321 u8 8),Z3839,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z5716 u36 36),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6801,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2942 121),(R (R Z7540 u104 104) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4792 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1248,(R Z5954 u70 70),Z1248,Z1248⟩,⟨(R u44 Z2242 44),(R Z6941 u70 70),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z3206 u118 118),(R Z7788 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z758,Z5067,Z758,Z758⟩,⟨(R u91 Z1430 91),Z6260,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),Z7084,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z977 91),Z5413,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1621,(R Z6679 u118 118),Z1621,Z1621⟩,⟨Z2757,Z7410,Z2757,Z2757⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3890,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u85 Z1123 85),Z5751,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1960 37),(R Z6848 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2981 121),(R Z7640 u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4856 u8 8),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u10 Z1321 10),(R Z6038 u70 70),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2353 u38 38),(R (R Z6976 u70 70) u110 110),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3260,(R (R Z7834 u110 110) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z787,Z5101,Z787,Z787⟩,⟨Z1502,Z6354,Z1502,Z1502⟩,⟨Z2563,Z7127,Z2563,Z2563⟩,Z3415⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,⟨Z1006,Z5491,Z1006,Z1006⟩,⟨Z1645,Z6733,Z1645,Z1645⟩,⟨(R u119 (R Z2854 u117 117) 119),(R (R Z7462 u104 104) u110 110),(R u119 (R Z2854 u117 117) 119),(R u119 (R Z2854 u117 117) 119)⟩⟩,⟨⟨(R u10 Z482 10),(R Z4573 u36 36),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u119 Z1184 119),(R Z5787 u36 36),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u121 Z2106 121),(R Z6878 u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3074,Z7678,Z3074,Z3074⟩⟩,⟨⟨(R u10 Z683 10),(R Z4899 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1378 91),(R (R Z6072 u70 70) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z7006 u70 70) u118 118),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3279⟩,⟨⟨Z818,(R Z5153 u36 36),Z818,Z818⟩,⟨Z1519,(R Z6470 u110 110),Z1519,Z1519⟩,⟨Z2623,Z7163,Z2623,Z2623⟩,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z884,(R Z5273 u36 36),Z884,Z884⟩,⟨Z1552,(R Z6592 u118 118),Z1552,Z1552⟩,⟨(R Z2672 u36 36),(R Z7340 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z191,Z3811,Z191,Z191⟩,⟨Z1034,(R Z5613 u36 36),Z1034,Z1034⟩,⟨(R u98 Z1752 98),Z6782,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2903,Z7508,Z2903,Z2903⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R Z4761 u8 8),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1224 u8 8),Z5851,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2220 u108 108),(R (R Z6924 u70 70) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3169,Z7729,Z3169,Z3169⟩⟩,⟨⟨Z735,(R Z5020 u36 36),Z735,Z735⟩,⟨(R u27 Z1401 27),Z6122,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2450,(R Z7060 u104 104),Z2450,Z2450⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,Z5393,Z930,Z930⟩,⟨(R u91 Z1592 91),(R (R Z6620 u104 104) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2692,(R (R Z7385 u110 110) u118 118),Z2692,Z2692⟩⟩,⟨⟨Z326,Z3861,Z326,Z326⟩,⟨Z1095,Z5733,Z1095,Z1095⟩,⟨(R u98 Z1847 98),(R Z6821 u104 104),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u57 Z2950 57),(R Z7545 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4803 u8 8) u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1252,Z5982,Z1252,Z1252⟩,⟨(R u37 Z2284 37),(R Z6947 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3211,(R Z7795 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z764,Z5081,Z764,Z764⟩,⟨(R Z1469 u21 21),(R Z6317 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2516 121),Z7090,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,Z5432,Z989,Z989⟩,⟨Z1626,(R Z6715 u70 70),Z1626,Z1626⟩,⟨Z2764,Z7430,Z2764,Z2764⟩⟩,⟨⟨Z406,(R Z4007 u8 8),Z406,Z406⟩,⟨Z1148,(R Z5764 u36 36),Z1148,Z1148⟩,⟨(R u37 Z1973 37),Z6855,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7655,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z671,(R (R Z4862 u8 8) u36 36),Z671,Z671⟩,⟨Z1329,(R Z6045 u70 70),Z1329,Z1329⟩,⟨Z2389,(R Z6981 u70 70),Z2389,Z2389⟩,⟨Z3267,(R (R Z7841 u110 110) u118 118),Z3267,Z3267⟩⟩,⟨⟨(R Z801 u8 8),Z5116,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1506,(R Z6370 u104 104),Z1506,Z1506⟩,⟨(R u98 Z2577 98),Z7141,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3763,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1011,Z5504,Z1011,Z1011⟩,⟨Z1649,Z6739,Z1649,Z1649⟩,⟨(R u119 (R (R Z2858 u103 103) u117 117) 119),(R Z7467 u104 104),(R u119 (R (R Z2858 u103 103) u117 117) 119),(R u119 (R (R Z2858 u103 103) u117 117) 119)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4733 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5798,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z6886 u70 70),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R Z3101 u108 108),(R Z7697 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z687,(R Z4903 u8 8),Z687,Z687⟩,⟨(R u91 Z1382 91),(R (R Z6080 u70 70) u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z7012 u70 70) u104 104),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3283⟩,⟨⟨Z824,Z5174,Z824,Z824⟩,⟨Z1524,(R Z6482 u118 118),Z1524,Z1524⟩,⟨(R u119 Z2639 119),Z7293,(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z906,Z5366,Z906,Z906⟩,⟨(R u27 Z1560 27),(R (R Z6608 u104 104) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2677,(R Z7362 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3823,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1038,Z5656,Z1038,Z1038⟩,⟨(R Z1786 u36 36),Z6789,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 Z2930 121),(R Z7516 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4768 u8 8),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1235,Z5857,Z1235,Z1235⟩,⟨(R u44 Z2226 44),(R (R Z6929 u70 70) u118 118),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3174,(R Z7772 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z747,Z5029,Z747,Z747⟩,⟨(R u91 Z1422 91),(R Z6138 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2454 44),Z7071,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,Z5400,Z934,Z934⟩,⟨Z1603,(R Z6628 u104 104),Z1603,Z1603⟩,⟨Z2697,Z7394,Z2697,Z2697⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3875,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1109,Z5737,Z1109,Z1109⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6826 u118 118),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2973 121),(R Z7556 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z640,(R Z4815 u8 8),Z640,Z640⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6008 u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2296 37),(R (R Z6953 u70 70) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3236 u55 55),(R (R Z7807 u104 104) u110 110),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z771,Z5086,Z771,Z771⟩,⟨(R u85 Z1481 85),(R Z6325 u110 110),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2541,(R Z7112 u110 110),Z2541,Z2541⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z996,Z5443,Z996,Z996⟩,⟨Z1631,(R Z6720 u70 70),Z1631,Z1631⟩,⟨(R Z2776 u38 38),(R Z7438 u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z424 1),Z4171,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1173 u55 55),(R Z5771 u36 36),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6860 u104 104) u118 118),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7662 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z675,(R (R Z4866 u8 8) u36 36),Z675,Z675⟩,⟨Z1355,(R Z6054 u70 70),Z1355,Z1355⟩,⟨Z2404,(R Z6987 u70 70),Z2404,Z2404⟩,Z3271⟩,⟨⟨Z806,Z5136,Z806,Z806⟩,⟨Z1511,(R Z6379 u110 110),Z1511,Z1511⟩,⟨(R Z2589 u118 118),(R Z7147 u104 104),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3462⟩⟩,⟨⟨⟨Z176,Z3780,Z176,Z176⟩,⟨Z1018,(R Z5544 u36 36),Z1018,Z1018⟩,⟨Z1653,Z6744,Z1653,Z1653⟩,⟨Z2872,(R Z7478 u110 110),Z2872,Z2872⟩⟩,⟨⟨Z534,(R Z4744 u8 8),Z534,Z534⟩,⟨Z1201,Z5820,Z1201,Z1201⟩,⟨(R (R (R Z2166 u74 74) u108 108) u110 110),(R Z6892 u70 70),(R (R (R Z2166 u74 74) u108 108) u110 110),(R (R (R Z2166 u74 74) u108 108) u110 110)⟩,⟨(R u57 Z3110 57),(R Z7702 u118 118),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z691,(R Z4942 u36 36),Z691,Z691⟩,⟨(R u91 Z1388 91),(R Z6085 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,(R (R Z7023 u70 70) u110 110),Z2438,Z2438⟩,Z3289⟩,⟨⟨Z828,Z5183,Z828,Z828⟩,⟨Z1531,(R Z6503 u104 104),Z1531,Z1531⟩,⟨Z2649,(R Z7301 u110 110),Z2649,Z2649⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z913,(R Z5378 u36 36),Z913,Z913⟩,⟨(R u27 Z1570 27),(R Z6612 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2681,(R Z7367 u118 118),Z2681,Z2681⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3832,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),(R Z5709 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1791,Z6795,Z1791,Z1791⟩,⟨(R u121 Z2935 121),(R Z7533 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4785 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1241,Z5870,Z1241,Z1241⟩,⟨(R u44 Z2233 44),(R Z6935 u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3181,(R Z7783 u110 110),Z3181,Z3181⟩⟩,⟨⟨Z753,Z5039,Z753,Z753⟩,⟨(R u91 Z1426 91),Z6154,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),Z7077,(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3341⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3670,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u27 Z947 27),Z5405,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1615,(R Z6656 u110 110),Z1615,Z1615⟩,⟨(R u37 Z2708 37),(R Z7405 u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z385,Z3882,Z385,Z385⟩,⟨Z1113,Z5747,Z1113,Z1113⟩,⟨(R u37 Z1883 37),Z6834,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2977 121),Z7563,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z647,(R Z4834 u8 8),Z647,Z647⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6029 u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2345,(R Z6958 u70 70),Z2345,Z2345⟩,⟨(R u119 Z3246 119),(R (R Z7812 u104 104) u118 118),(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨Z775,Z5091,Z775,Z775⟩,⟨(R u85 Z1493 85),(R Z6338 u118 118),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2554,Z7119,Z2554,Z2554⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1002,(R Z5466 u36 36),Z1002,Z1002⟩,⟨Z1640,(R Z6726 u70 70),Z1640,Z1640⟩,⟨(R u119 Z2837 119),(R Z7453 u104 104),(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R u10 Z471 10),Z4271,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R Z5779 u36 36),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u57 Z2067 57),(R (R Z6871 u110 110) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u44 Z3069 44),(R Z7673 u110 110),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z679,(R Z4886 u8 8),Z679,Z679⟩,⟨(R u27 Z1363 27),(R Z6066 u70 70),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2414,(R (R Z7001 u70 70) u104 104),Z2414,Z2414⟩,Z3275⟩,⟨⟨Z812,Z5145,Z812,Z812⟩,⟨Z1515,(R Z6462 u104 104),Z1515,Z1515⟩,⟨(R Z2615 u55 55),(R Z7158 u110 110),(R Z2615 u55 55),(R Z2615 u55 55)⟩,Z3470⟩⟩,⟨⟨⟨Z182,Z3789,Z182,Z182⟩,⟨Z1025,Z5568,Z1025,Z1025⟩,⟨Z1657,Z6767,Z1657,Z1657⟩,⟨Z2876,(R Z7483 u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u91 Z548 91),(R Z4751 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1206,Z5832,Z1206,Z1206⟩,⟨(R u44 Z2175 44),(R Z6897 u70 70),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z3132 121),(R Z7708 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),Z4984,(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨(R u91 Z1392 91),(R (R Z6090 u70 70) u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2442 44),(R (R Z7028 u70 70) u118 118),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3295⟩,⟨⟨(R u1 Z840 1),Z5190,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1537,Z6530,Z1537,Z1537⟩,⟨Z2656,(R Z7314 u110 110),Z2656,Z2656⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5221,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1547,Z6582,Z1547,Z1547⟩,⟨(R Z2668 u36 36),(R Z7335 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z188,Z3799,Z188,Z188⟩,⟨Z1031,(R Z5598 u36 36),Z1031,Z1031⟩,⟨(R u102 (R u98 Z1749 98) 102),(R Z6776 u118 118),(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,⟨(R u119 Z2890 119),(R Z7504 u104 104),(R u119 Z2890 119),(R u119 Z2890 119)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4757 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1216,Z5848,Z1216,Z1216⟩,⟨Z2214,(R Z6920 u70 70),Z2214,Z2214⟩,⟨Z3161,(R (R Z7720 u110 110) u118 118),Z3161,Z3161⟩⟩,⟨⟨Z729,(R Z5017 u36 36),Z729,Z729⟩,⟨(R u27 Z1398 27),(R Z6100 u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2447 44),Z7054,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z5387,Z924,Z924⟩,⟨(R u91 Z1585 91),(R (R Z6617 u104 104) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2688,(R Z7376 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R Z322 u8 8),Z3841,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5718,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6803 u118 118),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2945 121),(R Z7541 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4795 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1249,(R Z5955 u70 70),Z1249,Z1249⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6942 u70 70),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7790,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z759,Z5074,Z759,Z759⟩,⟨Z1446,(R Z6263 u104 104),Z1446,Z1446⟩,⟨(R u57 Z2499 57),Z7086,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z5415,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1622,(R Z6690 u118 118),Z1622,Z1622⟩,⟨Z2758,(R Z7426 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3891,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u85 Z1126 85),Z5752,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1962 37),(R Z6850 u110 110),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2982 121),Z7642,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4857 u8 8),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1322,(R Z6041 u70 70),Z1322,Z1322⟩,⟨(R Z2354 u38 38),(R Z6977 u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3264,(R Z7836 u110 110),Z3264,Z3264⟩⟩,⟨⟨Z793,Z5104,Z793,Z793⟩,⟨Z1503,Z6355,Z1503,Z1503⟩,⟨(R Z2565 u34 34),(R Z7137 u104 104),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3417⟩⟩,⟨⟨⟨Z149,Z3754,Z149,Z149⟩,⟨Z1007,Z5492,Z1007,Z1007⟩,⟨Z1646,Z6734,Z1646,Z1646⟩,⟨(R u119 (R (R Z2855 u103 103) u117 117) 119),(R Z7463 u104 104),(R u119 (R (R Z2855 u103 103) u117 117) 119),(R u119 (R (R Z2855 u103 103) u117 117) 119)⟩⟩,⟨⟨(R u10 Z483 10),(R Z4575 u36 36),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u85 Z1186 85),Z5789,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6880,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3096,(R Z7679 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u10 Z684 10),(R Z4900 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1379 91),(R (R Z6077 u70 70) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7008 u70 70),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3280⟩,⟨⟨Z820,(R Z5155 u36 36),Z820,Z820⟩,⟨Z1520,(R Z6471 u110 110),Z1520,Z1520⟩,⟨(R u119 Z2626 119),(R Z7164 u118 118),(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z892,Z5310,Z892,Z892⟩,⟨(R u27 Z1554 27),(R (R Z6605 u104 104) u110 110),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2673 u36 36),Z7344,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z192,Z3814,Z192,Z192⟩,⟨Z1035,Z5628,Z1035,Z1035⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z6785 u104 104),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨(R (R Z2911 u104 104) u118 118),(R Z7509 u118 118),(R (R Z2911 u104 104) u118 118),(R (R Z2911 u104 104) u118 118)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4764 u8 8),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1225 u8 8),Z5852,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2221 u108 108),(R (R Z6926 u70 70) u110 110),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3170,(R Z7731 u118 118),Z3170,Z3170⟩⟩,⟨⟨Z739,Z5021,Z739,Z739⟩,⟨(R u27 Z1402 27),Z6126,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2451,(R Z7062 u110 110),Z2451,Z2451⟩,Z3316⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3642,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z931,Z5394,Z931,Z931⟩,⟨(R u91 Z1596 91),(R Z6625 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2693,(R Z7387 u110 110),Z2693,Z2693⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨Z1106,Z5734,Z1106,Z1106⟩,⟨(R u98 Z1848 98),(R Z6823 u110 110),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2951 57),(R Z7552 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,(R Z4805 u8 8),Z618,Z618⟩,⟨Z1253,Z5993,Z1253,Z1253⟩,⟨(R u37 Z2285 37),(R Z6948 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3232 u55 55),(R (R Z7803 u104 104) u110 110),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z765,Z5083,Z765,Z765⟩,⟨Z1470,(R Z6318 u104 104),Z1470,Z1470⟩,⟨(R u121 Z2523 121),(R Z7092 u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z992,(R Z5433 u36 36),Z992,Z992⟩,⟨Z1628,(R Z6716 u70 70),Z1628,Z1628⟩,⟨Z2768,(R Z7431 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4027 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1154,(R Z5765 u36 36),Z1154,Z1154⟩,⟨Z2019,(R (R Z6857 u104 104) u110 110),Z2019,Z2019⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7656,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4863 u8 8) u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1344,(R Z6046 u70 70),Z1344,Z1344⟩,⟨Z2390,(R Z6983 u70 70),Z2390,Z2390⟩,⟨Z3268,(R Z7843 u118 118),Z3268,Z3268⟩⟩,⟨⟨(R Z802 u8 8),(R Z5117 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1507,(R Z6371 u104 104),Z1507,Z1507⟩,⟨(R u98 Z2581 98),(R Z7142 u118 118),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3774,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1012,Z5506,Z1012,Z1012⟩,⟨Z1650,(R Z6740 u104 104),Z1650,Z1650⟩,⟨Z2859,(R Z7474 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z520 27),(R Z4736 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5799,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u10 Z2124 10),(R Z6887 u70 70),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R Z3102 u108 108),(R Z7699 u110 110),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u10 Z688 10),Z4906,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1383 91),(R Z6081 u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2435,(R (R (R Z7013 u70 70) u104 104) u118 118),Z2435,Z2435⟩,Z3284⟩,⟨⟨Z825,Z5175,Z825,Z825⟩,⟨Z1525,(R Z6484 u118 118),Z1525,Z1525⟩,⟨Z2644,Z7296,Z2644,Z2644⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,(R Z5375 u36 36),Z908,Z908⟩,⟨(R u27 Z1564 27),(R Z6609 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2678,(R Z7364 u110 110),Z2678,Z2678⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3826,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1039,Z5661,Z1039,Z1039⟩,⟨(R Z1787 u36 36),(R Z6790 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2931 121),(R Z7519 u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4777 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1238,Z5858,Z1238,Z1238⟩,⟨(R u44 Z2227 44),(R Z6931 u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3175,(R (R Z7773 u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z748,Z5032,Z748,Z748⟩,⟨(R u91 Z1423 91),(R Z6139 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2455,Z7073,Z2455,Z2455⟩,Z3323⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3651,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z935,Z5401,Z935,Z935⟩,⟨Z1606,(R Z6653 u110 110),Z1606,Z1606⟩,⟨Z2698,Z7399,Z2698,Z2698⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3879,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1110,Z5739,Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z6830,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2974 121),Z7557,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z642,(R Z4822 u8 8),Z642,Z642⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6014,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2339,(R Z6954 u70 70),Z2339,Z2339⟩,⟨(R Z3237 u55 55),(R Z7808 u104 104),(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨Z772,Z5088,Z772,Z772⟩,⟨(R u85 Z1482 85),(R Z6326 u110 110),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2542,Z7113,Z2542,Z2542⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,Z5457,Z999,Z999⟩,⟨Z1632,(R Z6722 u70 70),Z1632,Z1632⟩,⟨(R Z2777 u38 38),Z7440,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z4175,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z5774 u36 36),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6862 u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7663 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4879 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1356 u74 74),(R Z6055 u70 70),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2405,(R Z6988 u70 70),Z2405,Z2405⟩,Z3272⟩,⟨⟨Z808,(R Z5138 u36 36),Z808,Z808⟩,⟨Z1512,(R Z6390 u118 118),Z1512,Z1512⟩,⟨Z2594,(R Z7148 u104 104),Z2594,Z2594⟩,Z3463⟩⟩,⟨⟨⟨Z177,Z3784,Z177,Z177⟩,⟨Z1019,(R Z5548 u36 36),Z1019,Z1019⟩,⟨Z1654,(R Z6745 u118 118),Z1654,Z1654⟩,⟨Z2873,Z7479,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z541 91),(R Z4747 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1202,Z5821,Z1202,Z1202⟩,⟨Z2170,(R (R Z6893 u70 70) u104 104),Z2170,Z2170⟩,⟨(R u57 Z3112 57),Z7704,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z700,Z4962,Z700,Z700⟩,⟨(R u91 Z1389 91),(R Z6086 u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,(R (R (R Z7024 u70 70) u110 110) u118 118),Z2439,Z2439⟩,Z3290⟩,⟨⟨Z829,Z5184,Z829,Z829⟩,⟨Z1534,(R Z6504 u104 104),Z1534,Z1534⟩,⟨Z2651,Z7303,Z2651,Z2651⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,(R Z5379 u36 36),Z916,Z916⟩,⟨(R u27 Z1571 27),(R Z6613 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2682,(R (R Z7371 u104 104) u110 110),Z2682,Z2682⟩⟩,⟨⟨(R Z272 u38 38),Z3833,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1073 85),(R Z5710 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1799,Z6797,Z1799,Z1799⟩,⟨(R u121 Z2939 121),Z7534,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4788 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1244,Z5871,Z1244,Z1244⟩,⟨(R u44 Z2235 44),(R Z6937 u70 70),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3188,(R (R Z7784 u110 110) u118 118),Z3188,Z3188⟩⟩,⟨⟨Z754,Z5040,Z754,Z754⟩,⟨(R u91 Z1427 91),(R Z6158 u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2485 u104 104) u110 110),Z7078,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3351⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨(R u27 Z954 27),Z5408,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1618,(R (R Z6662 u110 110) u118 118),Z1618,Z1618⟩,⟨(R (R Z2722 u21 21) u55 55),Z7406,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,⟨Z1114,Z5748,Z1114,Z1114⟩,⟨(R u37 Z1885 37),Z6835,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2978 121),(R Z7565 u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z650,(R Z4845 u8 8),Z650,Z650⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6030 u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2348,(R Z6971 u70 70),Z2348,Z2348⟩,⟨Z3247,(R Z7814 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z777,Z5095,Z777,Z777⟩,⟨Z1496,(R Z6339 u118 118),Z1496,Z1496⟩,⟨Z2556,(R Z7120 u104 104),Z2556,Z2556⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R Z5469 u36 36),Z1003,Z1003⟩,⟨Z1641,(R Z6727 u70 70),Z1641,Z1641⟩,⟨(R u119 Z2839 119),(R Z7455 u110 110),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u10 Z475 10),Z4319,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1180,(R Z5780 u36 36),Z1180,Z1180⟩,⟨Z2086,(R Z6873 u110 110),Z2086,Z2086⟩,⟨Z3070,(R Z7674 u110 110),Z3070,Z3070⟩⟩,⟨⟨Z680,(R Z4887 u8 8),Z680,Z680⟩,⟨(R u27 Z1364 27),(R Z6067 u70 70),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2415,(R (R Z7003 u70 70) u110 110),Z2415,Z2415⟩,Z3276⟩,⟨⟨Z814,Z5146,Z814,Z814⟩,⟨Z1516,(R Z6463 u104 104),Z1516,Z1516⟩,⟨(R Z2616 u55 55),(R Z7159 u110 110),(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3471⟩⟩,⟨⟨⟨Z184,Z3792,Z184,Z184⟩,⟨Z1027,Z5569,Z1027,Z1027⟩,⟨Z1658,Z6770,Z1658,Z1658⟩,⟨Z2877,Z7485,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z550 91),(R Z4752 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1208,Z5833,Z1208,Z1208⟩,⟨(R u44 Z2177 44),(R (R Z6898 u70 70) u118 118),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z3138 121),(R (R Z7709 u104 104) u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),Z5005,(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨(R u91 Z1393 91),(R (R Z6091 u70 70) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2443,(R Z7030 u70 70),Z2443,Z2443⟩,Z3296⟩,⟨⟨(R Z852 u21 21),Z5191,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1540,Z6531,Z1540,Z1540⟩,⟨Z2658,Z7315,Z2658,Z2658⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5266,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1549,Z6584,Z1549,Z1549⟩,⟨Z2669,(R Z7337 u110 110),Z2669,Z2669⟩⟩,⟨⟨Z189,Z3805,Z189,Z189⟩,⟨Z1032,Z5601,Z1032,Z1032⟩,⟨(R u102 (R u98 Z1750 98) 102),Z6779,(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨(R u119 Z2892 119),(R Z7506 u110 110),(R u119 Z2892 119),(R u119 Z2892 119)⟩⟩,⟨⟨Z560,(R (R Z4758 u8 8) u36 36),Z560,Z560⟩,⟨Z1219,Z5849,Z1219,Z1219⟩,⟨(R Z2217 u108 108),(R Z6921 u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3166,(R Z7722 u110 110),Z3166,Z3166⟩⟩,⟨⟨Z732,(R Z5018 u36 36),Z732,Z732⟩,⟨(R u27 Z1399 27),Z6110,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2448 44),Z7057,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3313⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3617,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z925,Z5388,Z925,Z925⟩,⟨(R u91 Z1586 91),(R (R Z6618 u104 104) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2690,(R Z7383 u110 110),Z2690,Z2690⟩⟩,⟨⟨(R Z323 u8 8),Z3854,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5728,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z1815 u97 97),Z6805,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2946,(R Z7542 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4800 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1250,(R Z5956 u70 70),Z1250,Z1250⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6943 u70 70) u118 118),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R (R Z3209 u110 110) u118 118),(R Z7791 u118 118),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z760,Z5077,Z760,Z760⟩,⟨Z1447,(R Z6270 u110 110),Z1447,Z1447⟩,⟨(R u57 Z2503 57),(R Z7087 u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z982 91),Z5427,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1623,(R Z6692 u118 118),Z1623,Z1623⟩,⟨Z2760,(R Z7428 u110 110),Z2760,Z2760⟩⟩,⟨⟨(R Z404 u104 104),(R Z3979 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1132,(R Z5757 u36 36),Z1132,Z1132⟩,⟨(R u37 Z1969 37),Z6851,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7652 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4858 u8 8),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u10 Z1324 10),(R Z6042 u70 70),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2355 u38 38),(R Z6978 u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3265,(R (R Z7837 u110 110) u118 118),Z3265,Z3265⟩⟩,⟨⟨(R Z798 u8 8),Z5111,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1504,Z6358,Z1504,Z1504⟩,⟨(R u98 Z2570 98),(R Z7139 u110 110),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3420⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1008,Z5495,Z1008,Z1008⟩,⟨Z1647,Z6736,Z1647,Z1647⟩,⟨(R u119 (R (R Z2856 u103 103) u117 117) 119),(R Z7464 u104 104),(R u119 (R (R Z2856 u103 103) u117 117) 119),(R u119 (R (R Z2856 u103 103) u117 117) 119)⟩⟩,⟨⟨(R u10 Z484 10),Z4657,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5792,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2117,(R Z6882 u118 118),Z2117,Z2117⟩,⟨(R Z3099 u108 108),(R Z7682 u118 118),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z685,(R Z4901 u8 8),Z685,Z685⟩,⟨(R u91 Z1380 91),(R (R Z6078 u70 70) u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R (R Z7010 u70 70) u104 104) u110 110),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3281⟩,⟨⟨Z821,(R Z5156 u36 36),Z821,Z821⟩,⟨Z1521,(R Z6472 u110 110),Z1521,Z1521⟩,⟨(R u119 Z2627 119),(R Z7167 u118 118),(R u119 Z2627 119),(R u119 Z2627 119)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,Z5323,Z904,Z904⟩,⟨(R u27 Z1558 27),(R (R Z6606 u104 104) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2674,(R Z7345 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z193,Z3816,Z193,Z193⟩,⟨Z1036,Z5636,Z1036,Z1036⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6787 u110 110),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u57 Z2925 57),Z7513,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4766 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1226 u8 8),Z5853,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2222,(R Z6927 u70 70),Z2222,Z2222⟩,⟨Z3172,(R (R Z7770 u104 104) u110 110),Z3172,Z3172⟩⟩,⟨⟨Z742,Z5022,Z742,Z742⟩,⟨(R u27 Z1404 27),Z6134,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2452 44),Z7064,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,Z5397,Z932,Z932⟩,⟨(R u91 Z1597 91),(R Z6626 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2695,Z7388,Z2695,Z2695⟩⟩,⟨⟨(R Z347 u69 69),Z3868,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1107,Z5735,Z1107,Z1107⟩,⟨Z1854,Z6824,Z1854,Z1854⟩,⟨(R u57 Z2953 57),(R Z7553 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,(R Z4809 u8 8),Z619,Z619⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5995,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6950 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3233 u55 55),(R (R Z7804 u104 104) u110 110),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z768,Z5084,Z768,Z768⟩,⟨(R u85 Z1475 85),(R Z6319 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u121 Z2529 121),Z7109,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,Z5436,Z993,Z993⟩,⟨Z1629,(R Z6717 u70 70),Z1629,Z1629⟩,⟨Z2771,Z7435,Z2771,Z2771⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4033 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1156,(R Z5768 u36 36),Z1156,Z1156⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6858 u104 104),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7657 u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z673,(R (R Z4864 u8 8) u36 36),Z673,Z673⟩,⟨Z1351,(R Z6047 u70 70),Z1351,Z1351⟩,⟨Z2391,(R (R Z6984 u70 70) u104 104),Z2391,Z2391⟩,⟨Z3269,(R Z7847 u118 118),Z3269,Z3269⟩⟩,⟨⟨(R Z803 u8 8),Z5125,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1508,(R Z6372 u104 104),Z1508,Z1508⟩,⟨(R u98 Z2583 98),Z7144,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3445⟩⟩,⟨⟨⟨Z174,Z3775,Z174,Z174⟩,⟨Z1014,(R Z5532 u36 36),Z1014,Z1014⟩,⟨Z1651,(R Z6742 u110 110),Z1651,Z1651⟩,⟨Z2870,(R Z7475 u110 110),Z2870,Z2870⟩⟩,⟨⟨(R u27 Z522 27),(R Z4739 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u119 Z1193 119),Z5800,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u44 Z2129 44),(R Z6889 u70 70),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z3103 u108 108),Z7700,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 Z689 10),Z4922,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1384 91),(R Z6083 u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2436 44),(R (R Z7015 u70 70) u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3285⟩,⟨⟨Z826,Z5176,Z826,Z826⟩,⟨Z1526,(R Z6501 u104 104),Z1526,Z1526⟩,⟨Z2647,Z7298,Z2647,Z2647⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5376 u36 36),Z909,Z909⟩,⟨(R u27 Z1565 27),(R Z6610 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2679,Z7365,Z2679,Z2679⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3828,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1040,Z5691,Z1040,Z1040⟩,⟨(R Z1788 u36 36),Z6792,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2932 121),Z7521,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4780 u8 8),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1239,Z5863,Z1239,Z1239⟩,⟨(R u44 Z2229 44),(R Z6932 u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3178,(R Z7775 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z751,Z5033,Z751,Z751⟩,⟨(R u91 Z1424 91),(R Z6140 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2471,(R Z7074 u104 104),Z2471,Z2471⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),Z5403,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1608,(R Z6654 u110 110),Z1608,Z1608⟩,⟨Z2699,Z7400,Z2699,Z2699⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3880,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1111,Z5741,Z1111,Z1111⟩,⟨(R u37 Z1880 37),(R Z6831 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2975 121),(R Z7558 u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z643,(R Z4827 u8 8),Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6018 u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2341,(R Z6955 u70 70),Z2341,Z2341⟩,⟨(R u119 Z3239 119),(R (R Z7809 u104 104) u118 118),(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩,⟨⟨Z773,Z5089,Z773,Z773⟩,⟨Z1483,(R Z6327 u110 110),Z1483,Z1483⟩,⟨Z2545,Z7114,Z2545,Z2545⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1000,Z5460,Z1000,Z1000⟩,⟨Z1634,(R (R Z6723 u70 70) u104 104),Z1634,Z1634⟩,⟨(R Z2778 u38 38),(R Z7441 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z4187,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1176 85),(R Z5775 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z6869 u110 110),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z3052,(R (R Z7664 u104 104) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u10 Z677 10),(R Z4883 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1357 u74 74),(R Z6056 u70 70),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2406,(R (R Z6989 u70 70) u118 118),Z2406,Z2406⟩,Z3273⟩,⟨⟨Z810,Z5141,Z810,Z810⟩,⟨Z1513,Z6458,Z1513,Z1513⟩,⟨Z2597,(R (R Z7149 u104 104) u118 118),Z2597,Z2597⟩,Z3465⟩⟩,⟨⟨⟨Z179,Z3786,Z179,Z179⟩,⟨Z1021,(R Z5550 u36 36),Z1021,Z1021⟩,⟨Z1655,Z6764,Z1655,Z1655⟩,⟨Z2874,(R Z7480 u118 118),Z2874,Z2874⟩⟩,⟨⟨(R u91 Z544 91),(R Z4749 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1203,Z5824,Z1203,Z1203⟩,⟨(R u44 Z2171 44),(R (R Z6895 u70 70) u110 110),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z3118 57),(R (R Z7706 u104 104) u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),Z4972,(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨(R u91 Z1390 91),(R Z6087 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2440 44),(R (R Z7026 u70 70) u110 110),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3291⟩,⟨⟨Z830,Z5187,Z830,Z830⟩,⟨Z1535,(R Z6522 u118 118),Z1535,Z1535⟩,⟨Z2652,(R Z7304 u118 118),Z2652,Z2652⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,(R Z5381 u36 36),Z920,Z920⟩,⟨(R u27 Z1572 27),(R Z6614 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2683,(R Z7372 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z300,Z3835,Z300,Z300⟩,⟨(R u85 Z1079 85),(R Z5713 u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1811,(R Z6798 u104 104),Z1811,Z1811⟩,⟨(R u121 Z2940 121),(R Z7536 u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z596,(R (R Z4789 u8 8) u36 36),Z596,Z596⟩,⟨Z1246,Z5872,Z1246,Z1246⟩,⟨(R u44 Z2236 44),(R (R Z6938 u70 70) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3197,(R Z7786 u110 110),Z3197,Z3197⟩⟩,⟨⟨Z755,Z5043,Z755,Z755⟩,⟨(R u91 Z1428 91),(R Z6160 u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7079 u118 118),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),Z5409,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1619,(R (R Z6664 u110 110) u118 118),Z1619,Z1619⟩,⟨Z2754,Z7407,Z2754,Z2754⟩⟩,⟨⟨Z396,Z3884,Z396,Z396⟩,⟨Z1115,Z5749,Z1115,Z1115⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6836 u118 118),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2979 121),(R Z7635 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z656,(R (R Z4849 u8 8) u36 36),Z656,Z656⟩,⟨Z1307,(R Z6031 u70 70),Z1307,Z1307⟩,⟨(R Z2350 u38 38),(R Z6973 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u119 Z3251 119),(R (R Z7816 u104 104) u118 118),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z780,Z5098,Z780,Z780⟩,⟨Z1500,(R Z6340 u118 118),Z1500,Z1500⟩,⟨Z2559,(R Z7122 u110 110),Z2559,Z2559⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,Z5477,Z1004,Z1004⟩,⟨Z1642,(R (R Z6728 u70 70) u118 118),Z1642,Z1642⟩,⟨(R u119 Z2841 119),Z7456,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨(R u10 Z480 10),Z4327,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u119 Z1181 119),(R Z5783 u36 36),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u121 Z2093 121),Z6874,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u44 Z3071 44),(R (R Z7675 u110 110) u118 118),(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z681,(R Z4890 u8 8),Z681,Z681⟩,⟨(R u27 Z1368 27),(R Z6068 u70 70),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2418,(R Z7004 u70 70),Z2418,Z2418⟩,Z3277⟩,⟨⟨Z816,Z5147,Z816,Z816⟩,⟨Z1517,(R Z6464 u104 104),Z1517,Z1517⟩,⟨(R Z2620 u55 55),(R (R Z7160 u110 110) u118 118),(R Z2620 u55 55),(R Z2620 u55 55)⟩,Z3472⟩⟩,⟨⟨⟨Z185,Z3793,Z185,Z185⟩,⟨Z1028,Z5570,Z1028,Z1028⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6771 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2878,(R Z7487 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z554 91),(R Z4753 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1210,Z5839,Z1210,Z1210⟩,⟨(R u44 Z2179 44),(R Z6900 u70 70),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z3144 121),(R Z7711 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,Z5010,Z724,Z724⟩,⟨Z1394,(R (R Z6092 u70 70) u118 118),Z1394,Z1394⟩,⟨Z2444,(R (R Z7031 u70 70) u118 118),Z2444,Z2444⟩,Z3297⟩,⟨⟨(R u65 Z859 65),Z5192,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1543,Z6532,Z1543,Z1543⟩,⟨Z2660,Z7316,Z2660,Z2660⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35661 ok35661)
