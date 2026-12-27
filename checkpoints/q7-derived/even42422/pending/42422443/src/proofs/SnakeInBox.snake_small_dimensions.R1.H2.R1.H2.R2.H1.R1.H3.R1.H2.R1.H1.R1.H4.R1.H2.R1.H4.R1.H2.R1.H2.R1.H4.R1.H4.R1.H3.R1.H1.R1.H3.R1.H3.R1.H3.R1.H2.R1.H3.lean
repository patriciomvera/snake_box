import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s35540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523817057) (lf 891816085681651772) (lf 57349)) (node (lf 10773348927598900822020) (lf 878307492936286266) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869298094524989600) (lf 806225706689396750) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9003074085041038983332) (lf 7305703364793423233038) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5436219405) (lf 3375413) (lf 129757271130206) (lf 5436219405)) (node (lf 15906250893) (lf 1135043458626453624) (lf 15906250893) (lf 15906250893)) (node (lf 6241755205) (lf 990890336124108848) (lf 6241755205) (lf 6241755205)) (node (lf 1925227) (lf 792714903646765076) (lf 1925227) (lf 1925227))) (node (node (lf 87421711769747) (lf 3391845) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 8486529186987256873000) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 6493920523659648335884) (lf 1761367) (lf 1761367)) (node (lf 62129856716849) (lf 122056126218266) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86441664369572614550765582) (lf 900827138327379996) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570860061) (lf 8855464086054305038408) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 8117459182130410602508) (lf 140202699612375) (lf 140202699612375)) (node (lf 991351) (lf 8191147092427720228900) (lf 991351) (lf 991351)))) (node (node (node (lf 2483134469) (lf 14167666968140198969408) (lf 13153992772) (lf 2483134469)) (node (lf 15503532199) (lf 1080971125838446656) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276696404162) (lf 1112518859862933518) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 8117450176030667472910) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371454885892) (lf 3178813) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702671) (lf 9297969746852769595420) (lf 11879702671) (lf 11879702671)) (node (lf 7449747535) (lf 1044942877702815812) (lf 7449747535) (lf 7449747535)) (node (lf 13429788193594314408036) (lf 8191246162823429537812) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 51129237069845) (lf 3342701) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023609) (lf 8855274923874838855732) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 693631313797922828) (lf 6376087579) (lf 6376087579)) (node (lf 1085498367919587504) (lf 8117360113933724549152) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191075032088930599054) (lf 900827138461597726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559221) (lf 9298276022413756923988) (lf 12953559221) (lf 12953559221)) (node (lf 6510338081) (lf 8191345237617185357836) (lf 6510338081) (lf 6510338081)) (node (lf 8523849851) (lf 1071946878650286116) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11342651527) (lf 3277077) (lf 13288210502) (lf 11342651527)) (node (lf 128104984289447) (lf 1035944475614822484) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453701) (lf 98416626106394) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 122055320911886) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 2080579607) (lf 3211591) (lf 2080579607) (lf 2080579607)) (node (lf 3288719401) (lf 9150593952646429409308) (lf 3288719401) (lf 3288719401)) (node (lf 6510223433) (lf 129754385449040) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574767) (lf 7305631313796454940698) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85837127663781805736280076) (lf 3187075) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8120705081) (lf 8265006138411358617658) (lf 8120705081) (lf 8120705081)) (node (lf 105180088500219139439820828) (lf 6936714439023520940044) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023651) (lf 8191237162221244547104) (lf 2023651) (lf 2023651))) (node (node (lf 4362346521) (lf 1008913530189774888) (lf 4362346521) (lf 4362346521)) (node (lf 4228341807) (lf 9298240002412830916708) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 666610815545278478) (lf 15504007331) (lf 15504007331)) (node (lf 8389501021) (lf 8560172052492199690288) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1171471) (lf 3490079) (lf 14764703824) (lf 1171471)) (node (lf 128655344124066) (lf 1135030264486920288) (lf 128655344124066) (lf 128655344124066)) (node (lf 99740291233317385855844362) (lf 806241101328810020) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136905372803301) (lf 6936696429023057936404) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1261038684137005078) (lf 3539285) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953460905) (lf 9371846796239801221150) (lf 12953460905) (lf 12953460905)) (node (lf 12544308438262509879364) (lf 5903597691702104670220) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 131407143362735) (lf 7231970438291049119770) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 121508719763613) (lf 878307490654584856) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550665754) (lf 8855473088855513284672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 7231970430594467725324) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389566549) (lf 122056528871456) (lf 8389566549) (lf 8389566549))) (node (node (lf 8265006124671624773784) (lf 1080971124630487086) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221944865) (lf 846775145632071692) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108474425541) (lf 720654011073822734) (lf 128108474425541) (lf 128108474425541)) (node (lf 9335178535360133824700) (lf 127555160834096) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155655) (lf 8523620417) (lf 8707755018878469062716) (lf 155655)) (node (lf 12148088997) (lf 1026927929907249210) (lf 12148088997) (lf 12148088997)) (node (lf 1614019) (lf 1112479277443743758) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798886) (lf 8191147080333092323342) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 3506485) (lf 8707863122861712195676) (lf 10134659219)) (node (lf 15906349197) (lf 8855337958876459368472) (lf 15906349197) (lf 15906349197)) (node (lf 6241755149) (lf 882808885621522483) (lf 6241755149) (lf 6241755149)) (node (lf 16040960235) (lf 8117414150532183326740) (lf 16040960235) (lf 16040960235))) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6936804533563976614036) (lf 9150620980841263448104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248573974) (lf 666609716033650700) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7584194609) (lf 6936714450018637217824) (lf 7584194609) (lf 7584194609))) (node (node (lf 122606352326811) (lf 1026927927893983260) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 8855473093253559795784) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194702) (lf 8781541968785162420236) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2040055) (lf 882795692287361060) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1062957271447371844) (lf 4630814725)) (node (lf 15503515783) (lf 954873085252239432) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 846775146168942612) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 108861181181966) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117108257235091) (lf 3375425) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015240155279) (lf 8855301932278463594524) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181903) (lf 1112519962998456388) (lf 5302181903) (lf 5302181903)) (node (lf 13429788193594314358860) (lf 1044916484390387732) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 18143888187405) (lf 3441009) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564839) (lf 9371810779537410097204) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 8559982881516640485388) (lf 14832853147) (lf 14832853147)) (node (lf 132506990739632) (lf 8781442900588476366880) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 8191210140077751713934) (lf 1035935127282958366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 9372026971011221946454) (lf 16980123837) (lf 16980123837)) (node (lf 6510223393) (lf 8560289126291302236172) (lf 6510223393) (lf 6510223393)) (node (lf 16980599019) (lf 129753378816036) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11275534470) (lf 3473689) (lf 1071965570347958342) (lf 11275534470)) (node (lf 12416524453) (lf 1144030866671910996) (lf 12416524453) (lf 12416524453)) (node (lf 128106595147973) (lf 1112492472791433248) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 8560280120191559106574) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671562903) (lf 3293515) (lf 10671562903) (lf 10671562903)) (node (lf 7583703087) (lf 9150611967044938924060) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 15570722920) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834702) (lf 8560009910810986151962) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 121506840682651) (lf 3473789) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526453) (lf 9298167921729048674362) (lf 12953526453) (lf 12953526453)) (node (lf 123709890978005) (lf 8117306059743079727116) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056403) (lf 891800692518862880) (lf 2056403) (lf 2056403))) (node (node (lf 88521357631641) (lf 1116999921246863400) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 9298276037806919712880) (lf 8523341871) (lf 8523341871)) (node (lf 59930162520101) (lf 6051225688587089690638) (lf 59930162520101) (lf 59930162520101)) (node (lf 114852565098911132447113276) (lf 8191246178216592326704) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 113260302033030) (lf 3326245) (lf 15972810832) (lf 113260302033030)) (node (lf 1941681) (lf 1117018065000661092) (lf 1941681) (lf 1941681)) (node (lf 1925325) (lf 12013830180) (lf 1925325) (lf 1925325)) (node (lf 136904835899561) (lf 8117288049742616723476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805780629) (lf 3490135) (lf 10805780629) (lf 10805780629)) (node (lf 1080969475564880040) (lf 7084360464600666636328) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510330785989) (lf 7231763265011608305676) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372026984762365821102) (lf 882790194729222170) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6936696433977169445004) (lf 1026927927625547800) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107355) (lf 9298239982621621616704) (lf 12685107355) (lf 12685107355)) (node (lf 53332690001951) (lf 8560136003903971360780) (lf 53332690001951) (lf 53332690001951)) (node (lf 7852433461) (lf 8560280130087163756576) (lf 7852433461) (lf 7852433461))) (node (node (lf 1335331) (lf 878304193998700596) (lf 1335331) (lf 1335331)) (node (lf 96716463925156082222497824) (lf 98415686582284) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307766132901) (lf 8560009904213916385294) (lf 130307766132901) (lf 130307766132901)) (node (lf 140204578824415) (lf 8707854091473201627184) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1204359) (lf 8389533793) (lf 122058407919676) (lf 1204359)) (node (lf 1026919682362613922) (lf 1135014320964337722) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1613893) (lf 1112492471583473678) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7231970431693979353102) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7748434236364146507923) (lf 3424567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026184060967) (lf 7379409283991684235292) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758931085) (lf 1062952878165819452) (lf 13758931085) (lf 13758931085)) (node (lf 1958123) (lf 107762072190996) (lf 1958123) (lf 1958123))) (node (node (lf 981886983952621714) (lf 3211625) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9002857884217955877012) (lf 9150422825756193669166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 8559955859918876213260) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129454063665) (lf 8117306070738196004896) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122606352326799) (lf 1134992876326060043) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953559227) (lf 9298239987019668127816) (lf 12953559227) (lf 12953559227)) (node (lf 9371954918370892693662) (lf 1044912086343876620) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2039929) (lf 8781532974780047196196) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1237127) (lf 3244301) (lf 129755526299716) (lf 1237127)) (node (lf 10920724719606218145828) (lf 1035937878545055816) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217785703672605851654) (lf 98416223453204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 8707754993589701623822) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 9298059818845317169180) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 1071965574978715718) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091597) (lf 129752305074196) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 51129505521677) (lf 3539315) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653869361316282518) (lf 9371846808334429126708) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9224371956933029675162) (lf 7305631306099873546252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 811091) (lf 8117414157129253093408) (lf 811091) (lf 811091))) (node (node (lf 35736342749213) (lf 1144021518340046878) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 9298240000213807661152) (lf 139100905971869) (lf 139100905971869)) (node (lf 123709958095008) (lf 8781713105571002810380) (lf 123709958095008) (lf 123709958095008)) (node (lf 17114816731) (lf 7231970450385677025328) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13423149208) (lf 3195163) (lf 129755660517446) (lf 13423149208)) (node (lf 15637815465) (lf 1080981571400237142) (lf 15637815465) (lf 15637815465)) (node (lf 127556839325892) (lf 98417028759584) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108608659657) (lf 6493947549655459119124) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14429642899) (lf 3244369) (lf 14429642899) (lf 14429642899)) (node (lf 7583834161) (lf 9150666010240467468316) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 15973376110) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735787) (lf 90170288537626) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 103914386186381) (lf 3277185) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526441) (lf 9371846814931498893376) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 7305703363693911605260) (lf 123709890928797) (lf 123709890928797)) (node (lf 1728691) (lf 8781541979780278698016) (lf 1728691) (lf 1728691))) (node (node (lf 123705863954585) (lf 878304193596047406) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 806222408020246540) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 7305604285601620901902) (lf 57731139018789) (lf 57731139018789)) (node (lf 139104664527069) (lf 11811815472) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2214715405) (lf 3457321) (lf 1044957166320730192) (lf 2214715405)) (node (lf 1548429) (lf 1080990367493259366) (lf 1548429) (lf 1548429)) (node (lf 1794243) (lf 846775148047990832) (lf 1794243) (lf 1794243)) (node (lf 132506789159081) (lf 8781370836397368541204) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 828750302635278484) (lf 3277149) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1532083) (lf 9150449844055423057960) (lf 1532083) (lf 1532083)) (node (lf 134705007206549) (lf 8117206980551277395980) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946281) (lf 108861986488346) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8117414157133615890572) (lf 1135014318682636312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16845856923) (lf 9372081002112122585152) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664186958) (lf 107761535320076) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16712114357) (lf 8707908125872637149216) (lf 16712114357) (lf 16712114357))) (node (node (lf 1859747) (lf 963877534721294388) (lf 1859747) (lf 1859747)) (node (lf 106115557171361) (lf 9396215820) (lf 106115557171361) (lf 106115557171361)) (node (lf 134706081079493) (lf 7231862345302922264590) (lf 134706081079493) (lf 134706081079493)) (node (lf 1148555360443547838) (lf 8781695110963702595632) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597587) (lf 8121098305) (lf 8117459212916736180292) (lf 1597587)) (node (lf 6912598055) (lf 963877535526600768) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115943859833552900) (lf 12013649934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266394278) (lf 8560136005003482988558) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801155093) (lf 3359035) (lf 46732801155093) (lf 46732801155093)) (node (lf 11142328850567662002190) (lf 9150368772665060474908) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1062970472097415308) (lf 13154803780) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792478821) (lf 8781532965983954173972) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 33537319477275) (lf 3195245) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515699) (lf 8486511175887282241582) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 6493947545257412608012) (lf 1794139) (lf 1794139)) (node (lf 132507192107185) (lf 8781388857392947822624) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 122606218076303) (lf 878294296917508126) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021045) (lf 8855446078252865290324) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338141) (lf 122055186694156) (lf 6510338141) (lf 6510338141)) (node (lf 136905708437688) (lf 990882084149657636) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 11208351879) (lf 3326223) (lf 8781650085962545086532) (lf 11208351879)) (node (lf 10920940896786848227366) (lf 1144024269602144328) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8486430125394151096454) (lf 1112518860265586708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 999877188910710798) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 954862087250813074) (lf 3260741) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 131403384938639) (lf 9298113862040845713436) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 135804450734160) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007368016167116) (lf 8707854076080038838292) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 51131384569877) (lf 3449251) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825639449) (lf 8855446060660679245876) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 8191075021639542636556) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056437) (lf 7305793446681575456800) (lf 2056437) (lf 2056437))) (node (node (lf 6509830175) (lf 878307491728326696) (lf 6509830175) (lf 6509830175)) (node (lf 4362592315) (lf 9372081019704308629600) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 6493920524759159963662) (lf 6913040483) (lf 6913040483)) (node (lf 9372081034554964132026) (lf 882802289357127728) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1155085) (lf 3359007) (lf 8707863110767084290118) (lf 1155085)) (node (lf 1532079) (lf 1026943873429831776) (lf 1532079) (lf 1532079)) (node (lf 745551) (lf 1044933530578911264) (lf 745551) (lf 745551)) (node (lf 132506789404841) (lf 693635711844433940) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1253401) (lf 3375445) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 9372062967922403770396) (lf 16174686383) (lf 16174686383)) (node (lf 8043744303020015894674) (lf 1112518865231642718) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735727) (lf 792718202181648410) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 103914654638229) (lf 878294296514854936) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622825) (lf 9150593972437638709312) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 8191147079233580695564) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8121131109) (lf 1044923081460154400) (lf 8121131109) (lf 8121131109))) (node (node (lf 123708011454621) (lf 963877534318641198) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 806232303625043980) (lf 12819226783) (lf 12819226783)) (node (lf 107598382910851810972958756) (lf 6493974567954688507918) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 1139548161054703836) (lf 1062946276331094064) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 5436088335) (lf 3440943) (lf 1071986461069115472) (lf 5436088335)) (node (lf 11879620749) (lf 1117024662070427760) (lf 11879620749) (lf 11879620749)) (node (lf 5436448837) (lf 98418102501424) (lf 5436448837) (lf 5436448837)) (node (lf 8855486620552901755048) (lf 8117306064141126238228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 50031738740763) (lf 3211615) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661720085) (lf 9150485872852442087464) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 8781289767206029213708) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584211049) (lf 999883785980477466) (lf 7584211049) (lf 7584211049))) (node (node (lf 52229017165839) (lf 878297595318222876) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026781) (lf 9371909869724328706120) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 8707745985290935238668) (lf 140202833862871) (lf 140202833862871)) (node (lf 16443547861) (lf 7305703376888051138596) (lf 16443547861) (lf 16443547861))) (node (node (lf 55528894275589) (lf 1080971125033140276) (lf 55528894275589) (lf 55528894275589)) (node (lf 869299194305118384) (lf 999897532962947084) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041039229092) (lf 8117306060842591354894) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 8523849841) (lf 8117450201319434911804) (lf 8523849841) (lf 8523849841)))))) (node (node (node (node (node (lf 155653) (lf 8523817025) (lf 8117459208518689669180) (lf 155653)) (node (lf 10773348927599102173188) (lf 900827140340645946) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1597507) (lf 1112470481350590478) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 792711605111881742) (lf 1892455) (lf 1892455))) (node (node (lf 5436219425) (lf 3391797) (lf 130856782774366) (lf 5436219425)) (node (lf 12684927117) (lf 1144050657881211000) (lf 12684927117) (lf 12684927117)) (node (lf 7315497029) (lf 1112511165563125808) (lf 7315497029) (lf 7315497029)) (node (lf 7449976939) (lf 96766955749396) (lf 7449976939) (lf 7449976939))) (node (node (lf 102815008792731) (lf 3457381) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973625493) (lf 8855464068462118993960) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 6936642381429482881036) (lf 52232641470535) (lf 52232641470535)) (node (lf 7584194665) (lf 8191345245313766752282) (lf 7584194665) (lf 7584194665))) (node (node (lf 88521357615255) (lf 954870333855924252) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 9150611991234194735176) (lf 35738221977629) (lf 35738221977629)) (node (lf 122610245099679) (lf 8191246158425383026700) (lf 122610245099679) (lf 122610245099679)) (node (lf 1040503) (lf 8781442902787499622436) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 990899676335702084) (lf 4630618117)) (node (lf 11745419427) (lf 1116999922857476160) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276964839618) (lf 1071955127135223822) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129454243941) (lf 8560172033800502018062) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83418980840616371656237060) (lf 3309885) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040468655) (lf 7084387479601361141788) (lf 16040468655) (lf 16040468655)) (node (lf 5436465167) (lf 1112516664463523908) (lf 5436465167) (lf 5436465167)) (node (lf 13429734148749317144652) (lf 9932767252) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 33537051025421) (lf 3162479) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (node (lf 14967087323) (lf 84671790792716) (lf 14967087323) (lf 14967087323)) (node (lf 1085498367919587504) (lf 8191147090228696973344) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8191210140627843104918) (lf 954870333990141982) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138589) (lf 8855446079352376918102) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510321745) (lf 8560280119092047478796) (lf 6510321745) (lf 6510321745)) (node (lf 8389615675) (lf 120957285662756) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13490135175) (lf 3326229) (lf 999907975236288582) (lf 13490135175)) (node (lf 15637749927) (lf 1080980471888609364) (lf 15637749927) (lf 15637749927)) (node (lf 57729259987013) (lf 16577151002) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 127552879132686) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5838675991) (lf 3162443) (lf 5838675991) (lf 5838675991)) (node (lf 62125695688745) (lf 9298167905236374257692) (lf 62125695688745) (lf 62125695688745)) (node (lf 7583965257) (lf 130853897093200) (lf 7583965257) (lf 7583965257)) (node (lf 61030076833839) (lf 720660608143589402) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88521223397525) (lf 3219847) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825541145) (lf 8855301948771138011194) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715726917660) (lf 7231862344203410636812) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023635) (lf 8560172043696106668064) (lf 2023635) (lf 2023635))) (node (node (lf 6509830169) (lf 1026927928699289640) (lf 6509830169) (lf 6509830169)) (node (lf 4228341791) (lf 9372081021903331885156) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 81373390077966) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8389500989) (lf 8707746005082144538672) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 3154370575) (lf 3195173) (lf 14898937936) (lf 3154370575)) (node (lf 1450149) (lf 1144037463741677664) (lf 1450149) (lf 1450149)) (node (lf 1695949) (lf 882803944261713956) (lf 1695949) (lf 1695949)) (node (lf 132506789388489) (lf 7231844334202947633172) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 88520954929301) (lf 3359063) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686377) (lf 8855446048566051340318) (lf 16174686377) (lf 16174686377)) (node (lf 12544200348022960848916) (lf 6051171644292049518604) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9372026984762366017742) (lf 8117414153830718210074) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121506572181645) (lf 900827138058944536) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819341499) (lf 9298194946625347829824) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976408625308) (lf 7305757406889440149516) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389566517) (lf 127554087092256) (lf 8389566517) (lf 8389566517))) (node (node (lf 1008911880453079196) (lf 1116999921649516590) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362575921) (lf 1112492471449255948) (lf 4362575921) (lf 4362575921)) (node (lf 130307497681093) (lf 87970459942926) (lf 130307497681093) (lf 130307497681093)) (node (lf 1139544861982818492) (lf 129754184122416) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 286727) (lf 8389599345) (lf 12617121852) (lf 286727)) (node (lf 15369314469) (lf 1035935129162006586) (lf 15369314469) (lf 15369314469)) (node (lf 1630403) (lf 806241099852414990) (lf 1630403) (lf 1630403)) (node (lf 108203214755541699262988326) (lf 8560081961807954444302) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10403094675) (lf 3522869) (lf 8781650099156684619868) (lf 10403094675)) (node (lf 1062952877964951692) (lf 9371846792941266337816) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 7315496973) (lf 882808893070671932) (lf 7315496973) (lf 7315496973)) (node (lf 1941739) (lf 8560136008302017871892) (lf 1941739) (lf 1941739))) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9002857885867424759972) (lf 9150666016837537234984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 81373255860236) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129722499121) (lf 7231862355198526914592) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88521357582479) (lf 1035935127148740636) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900736126696767516) (lf 9150620998433449492552) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8265145767599913156766) (lf 9395896332) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089207) (lf 107763145932836) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1071964470836330564) (lf 1105927)) (node (lf 8486285992611741450374) (lf 963880284506996808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56629748359175) (lf 882803943187972116) (lf 56629748359175) (lf 56629748359175)) (node (lf 66528037642343) (lf 8117459183229922230286) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108525670547) (lf 3408193) (lf 117108525670547) (lf 117108525670547)) (node (lf 131404458762415) (lf 9298023790048298139676) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449862223) (lf 108863664291910) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639781) (lf 1062930883168305172) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 33537319477269) (lf 3482023) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564823) (lf 8412616116499787612212) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 6493974566855176880140) (lf 16846151899) (lf 16846151899)) (node (lf 1007733) (lf 7231970441589584003104) (lf 1007733) (lf 1007733))) (node (node (lf 1318945) (lf 1080971123556745246) (lf 1318945) (lf 1318945)) (node (lf 139101174472861) (lf 9298185957018279116896) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212065) (lf 8781650055176219508748) (lf 123710025212065) (lf 123710025212065)) (node (lf 16980599003) (lf 130852890460196) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13423018118) (lf 3490073) (lf 120959567364166) (lf 13423018118)) (node (lf 15637749925) (lf 1008923977362178134) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 882803943993278496) (lf 13490512069) (lf 13490512069)) (node (lf 108807456308923179341512744) (lf 8707854072781503954958) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893319) (lf 3342667) (lf 10268893319) (lf 10268893319)) (node (lf 4362477609) (lf 9298185919634883772444) (lf 4362477609) (lf 4362477609)) (node (lf 6107603027) (lf 16577790056) (lf 6107603027) (lf 6107603027)) (node (lf 110620845065368920025317422) (lf 8781370839695903424538) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86322065875085) (lf 3539325) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622761) (lf 9298239979323086733370) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218715) (lf 8560027917512914272268) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056371) (lf 108862389141536) (lf 2056371) (lf 2056371))) (node (node (lf 106113677910173) (lf 1135014319756378152) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 9372063014101892137072) (lf 8523341855) (lf 8523341855)) (node (lf 55531981545509) (lf 6493947546356924235790) (lf 55531981545509) (lf 55531981545509)) (node (lf 139105067180253) (lf 8560181059691454447664) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 113261375774854) (lf 3375401) (lf 999920069864292432) (lf 113261375774854)) (node (lf 1548453) (lf 1135032463510175844) (lf 1548453) (lf 1548453)) (node (lf 1695939) (lf 16577232932) (lf 1695939) (lf 1695939)) (node (lf 128108474212521) (lf 8191075026037589147668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101715631349909) (lf 3539287) (lf 101715631349909) (lf 101715631349909)) (node (lf 434227) (lf 7084387486198430908456) (lf 434227) (lf 434227)) (node (lf 121510330785941) (lf 7305550241306580729868) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762097385646) (lf 8117450182627737239578) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 8117414157133615939732) (lf 1035935126880305176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001394393243) (lf 9372026958916594040896) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 8781496932788888633356) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980582645) (lf 8781641058972081029152) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 878307492533633076) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 135799081926668) (lf 106115691421857) (lf 106115691421857)) (node (lf 134705812644037) (lf 8781370833098833657870) (lf 134705812644037) (lf 134705812644037)) (node (lf 140203773386943) (lf 8781641067768174051376) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335431) (lf 8389533761) (lf 129754989428796) (lf 1335431)) (node (lf 1368103) (lf 1144021520219095098) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 882803942785318926) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 7305757407988951777294) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1220629) (lf 3473719) (lf 1220629) (lf 1220629)) (node (lf 61026184060943) (lf 9150296715071022415900) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906611405) (lf 1071960077420576828) (lf 15906611405) (lf 15906611405)) (node (lf 1925347) (lf 8117450179329202356244) (lf 1925347) (lf 1925347))) (node (node (lf 1286173) (lf 3228009) (lf 1286173) (lf 1286173)) (node (lf 466983) (lf 9298023799943902789678) (lf 466983) (lf 466983)) (node (lf 1108003719927611542) (lf 8707529812508821061644) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7583965233) (lf 8191093047033168429088) (lf 7583965233) (lf 7583965233))) (node (node (lf 122608365609119) (lf 1134992876326379548) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187741) (lf 9372026963314640552008) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 1062926485121794060) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 13872496543863466164280) (lf 891802891542118436) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1368199) (lf 3260685) (lf 8560280149878373056580) (lf 1368199)) (node (lf 89464347826477860678582308) (lf 1080973874818842696) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98531217821735768159698950) (lf 990890334245060628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 8781541969884674048014) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136348821) (lf 3178821) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226767) (lf 9371846795140289593372) (lf 12819226767) (lf 12819226767)) (node (lf 16040714439) (lf 1466448) (lf 16040714439) (lf 16040714439)) (node (lf 16980517101) (lf 130851816718356) (lf 16980517101) (lf 16980517101))) (node (node (lf 51131384602653) (lf 3252619) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515577) (lf 8412670159695316156468) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 720652911562194956) (lf 1810525) (lf 1810525)) (node (lf 679987) (lf 8560136014899087638560) (lf 679987) (lf 679987))) (node (node (lf 35736342749209) (lf 878297596123529256) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980091037) (lf 9372026976508780085344) (lf 16980091037) (lf 16980091037)) (node (lf 123709958095008) (lf 5682263785514463297550) (lf 123709958095008) (lf 123709958095008)) (node (lf 17114816699) (lf 103365904662576) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 106507) (lf 3277083) (lf 130855172161606) (lf 106507)) (node (lf 15637881001) (lf 1117010368419266646) (lf 15637881001) (lf 15637881001)) (node (lf 647245) (lf 135800424103968) (lf 647245) (lf 647245)) (node (lf 128108608659625) (lf 6936669407425293664276) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10671546503) (lf 3260753) (lf 10671546503) (lf 10671546503)) (node (lf 11216124835161333678120) (lf 9298239962830412316700) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14698602707) (lf 16577839214) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735783) (lf 8117306067439661121562) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 121506572230797) (lf 3309953) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526425) (lf 9298113881832055013440) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218701) (lf 792710505600253964) (lf 139103322218701) (lf 139103322218701)) (node (lf 9224480056518695862450) (lf 10738073632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123708011454623) (lf 878307492130979886) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 1112467182681440268) (lf 17114341567) (lf 17114341567)) (node (lf 59930162274341) (lf 84671925010446) (lf 59930162274341) (lf 59930162274341)) (node (lf 139104664527037) (lf 990888681219424304) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 3288457229) (lf 3506473) (lf 1071978764487606352) (lf 3288457229)) (node (lf 1941693) (lf 1117019164512288870) (lf 1941693) (lf 1941693)) (node (lf 1925315) (lf 882803945067020336) (lf 1925315) (lf 1925315)) (node (lf 136904835670185) (lf 6493992585651732906004) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1269787) (lf 3293533) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 9298023796645367906344) (lf 1466531) (lf 1466531)) (node (lf 134704470204565) (lf 8190993956846249820172) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211053) (lf 8191246166121964421146) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302559) (lf 1144021517937393688) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 9298113886230101524552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 8117450174931155845132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980549861) (lf 8781695102167609573408) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 1008913530995081268) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 16577036300) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497435301) (lf 7305649321597894688782) (lf 130307497435301) (lf 130307497435301)) (node (lf 1148553160883421374) (lf 8781713125362212110384) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1597603) (lf 8120967233) (lf 8560181070686570725444) (lf 1597603)) (node (lf 11342766243) (lf 1008913531800387648) (lf 11342766243) (lf 11342766243)) (node (lf 125908377215173) (lf 16577052686) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076843046387410583718) (lf 7305793436785970806798) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46732801187861) (lf 3391803) (lf 46732801187861) (lf 46732801187861)) (node (lf 91277957943850287122137102) (lf 6862999529118679597084) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 16577495108) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 891794095449096212) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51129505521691) (lf 3244397) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564857) (lf 9298185929530488422446) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 6936669403027247153164) (lf 6376104027) (lf 6376104027)) (node (lf 132507192074417) (lf 7231916398394055458848) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 122606218043535) (lf 878300893987373086) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107357) (lf 9298185950421209350228) (lf 12685107357) (lf 12685107357)) (node (lf 53332690051105) (lf 127552744914956) (lf 53332690051105) (lf 53332690051105)) (node (lf 1121531563521933496) (lf 999889283538616356) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13355835527) (lf 3490065) (lf 8707908145663846449220) (lf 13355835527)) (node (lf 10920940896786848227364) (lf 963886881576763476) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8486466154191170060422) (lf 1071955127537877012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 1044913185855504398) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 954862087519248530) (lf 3293509) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8781505959783715618958) (lf 9371900838335818137628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 122057803939920) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 8781650059574266019860) (lf 1957999) (lf 1957999))) (node (node (lf 51131384569869) (lf 3473785) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639541) (lf 9298167918430513791028) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 8560009903114404757516) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007267) (lf 882793493264105504) (lf 2007267) (lf 2007267))) (node (node (lf 35736342732825) (lf 900827139132686376) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592303) (lf 8855473108646722584676) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 6936642382528994508814) (lf 15504023779) (lf 15504023779)) (node (lf 2072701) (lf 107763951239216) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9887797112474035109892) (lf 3408159) (lf 8781650087062056714310) (lf 9887797112474035109892)) (node (lf 1925295) (lf 1035951072684589152) (lf 1925295) (lf 1925295)) (node (lf 876623) (lf 1112516662047604768) (lf 876623) (lf 876623)) (node (lf 136904835915977) (lf 84672327663636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10330428900450345598996) (lf 3391829) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751783081) (lf 9372080982320913285148) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 1071986465699643500) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 96767358402586) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 121506840682645) (lf 878297595049787416) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 9298167925027583557696) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 8560081960708442816524) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8121131093) (lf 1062937480238071840) (lf 8121131093) (lf 8121131093))) (node (node (lf 123708011454617) (lf 1008913530592428078) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 1112477078286237708) (lf 17114325167) (lf 17114325167)) (node (lf 107598678058756990325784612) (lf 6936696425724523053070) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 1139548161054703804) (lf 1071953475720052784) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 5436219407) (lf 3457327) (lf 122060555403356) (lf 5436219407)) (node (lf 15906250917) (lf 1135039060579942512) (lf 15906250917) (lf 15906250917)) (node (lf 6241787981) (lf 135801497845808) (lf 6241787981) (lf 6241787981)) (node (lf 9150634525732254580904) (lf 8707601874500905631764) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 85232590831888008332066826) (lf 3318163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 9371846801737359360040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098995421161226388) (lf 5682263784414951669772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129856913489) (lf 1044919782925271066) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52228882915343) (lf 878300893853155356) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311931) (lf 8855446071655795523656) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 8781532961585907662860) (lf 123710025162911) (lf 123710025162911)) (node (lf 16443547829) (lf 792723699739787300) (lf 16443547829) (lf 16443547829))) (node (node (lf 10773132748219717271556) (lf 1116999922052169780) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 869299194305118368) (lf 1112511163147206668) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8707908163813707907236) (lf 8560027918612425900046) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 8523849825) (lf 8191237177614407335996) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 286725) (lf 8523751521) (lf 8191246184813662093372) (lf 286725)) (node (lf 12148056227) (lf 954870335869190202) (lf 12148056227) (lf 12148056227)) (node (lf 565315) (lf 806232303759261710) (lf 565315) (lf 565315)) (node (lf 57731273482279) (lf 96766553096206) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1225005489071439884) (lf 3424565) (lf 129757942218856) (lf 1225005489071439884)) (node (lf 15906349221) (lf 1144052856904466556) (lf 15906349221) (lf 15906349221)) (node (lf 5167947789) (lf 1062947930162167856) (lf 5167947789) (lf 5167947789)) (node (lf 7449960547) (lf 8117360107336654782484) (lf 7449960547) (lf 7449960547))) (node (node (lf 102815008776339) (lf 3539301) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702859460773) (lf 9150611973642008690728) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672278) (lf 7231790286609372577804) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 62129722695761) (lf 8781650062872800903194) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88521357615247) (lf 963877533110681628) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 9298185943824139583560) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612319) (lf 8560181039900245147660) (lf 140202699612319) (lf 140202699612319)) (node (lf 974951) (lf 7231970443788607258660) (lf 974951) (lf 974951)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 999906875724660804) (lf 2483200005)) (node (lf 15503515811) (lf 1135014321366990912) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 806229005626982420) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 8707745986390446866446) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 86321931657363) (lf 3326269) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524477583) (lf 9150422815860589019164) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 1062957276212330564) (lf 6375989319) (lf 6375989319)) (node (lf 13429788193594314408012) (lf 990873288056635412) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 51129237069837) (lf 3285391) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466535) (lf 8855301945472603127860) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 8117261023746805940236) (lf 14832853203) (lf 14832853203)) (node (lf 132507124990128) (lf 8560081971703559094304) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8191210140627843104910) (lf 1008913529518686238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472885) (lf 9298185951520720978006) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555735073) (lf 8707854071681992327180) (lf 53332555735073) (lf 53332555735073)) (node (lf 8523833403) (lf 122056797306916) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13490266247) (lf 3375385) (lf 1044943972181082182) (lf 13490266247)) (node (lf 11879653541) (lf 1117009268907638868) (lf 11879653541) (lf 11879653541)) (node (lf 57729796874311) (lf 1112518860668239898) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 129751902421006) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5838725143) (lf 3195211) (lf 5838725143) (lf 5838725143)) (node (lf 4362477615) (lf 9371954881531346681884) (lf 4362477615) (lf 4362477615)) (node (lf 7584096337) (lf 135805658841168) (lf 7584096337) (lf 7584096337)) (node (lf 69826438324271) (lf 87971265249306) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88521223397517) (lf 3375485) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 9298023806540972556346) (lf 8120639529) (lf 8120639529)) (node (lf 105181121517887267174711324) (lf 738667310071709708) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023603) (lf 8707745996286051516448) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293657) (lf 1035935127954047016) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 9150666050922397696102) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 8117234003248553295886) (lf 1876069) (lf 1876069)) (node (lf 8389369917) (lf 8781532981377116962864) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 81605370723245044522893318) (lf 3227941) (lf 15570108496) (lf 81605370723245044522893318)) (node (lf 1548465) (lf 1035953271707844708) (lf 1548465) (lf 1548465)) (node (lf 1679555) (lf 882795694904606756) (lf 1679555) (lf 1679555)) (node (lf 132506789388457) (lf 7305631310497920057364) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10268893333) (lf 3408215) (lf 10268893333) (lf 10268893333)) (node (lf 16174817457) (lf 9298185920734395400222) (lf 16174817457) (lf 16174817457)) (node (lf 12544308438262509879316) (lf 6493893502061884063756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372026984762366017710) (lf 8560136011600552755226) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 121508719730837) (lf 954870333587488792) (lf 121508719730837) (lf 121508719730837)) (node (lf 105016045559963) (lf 9371981922920320254016) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 103363488743436) (lf 1826911) (lf 1826911)) (node (lf 7852564565) (lf 129753110380576) (lf 7852564565) (lf 7852564565))) (node (node (lf 1008911880453079192) (lf 1135014320159031342) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362575905) (lf 882803942651101196) (lf 4362575905) (lf 4362575905)) (node (lf 134706081112293) (lf 8117288046444081840142) (lf 134706081112293) (lf 134706081112293)) (node (lf 2089087) (lf 130853695766576) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 8389599329) (lf 1062952873400860732) (lf 286739)) (node (lf 125906229469349) (lf 1080971125435793466) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 1112485874513608718) (lf 1728707) (lf 1728707)) (node (lf 131407277777095) (lf 8707655914397899292686) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3359031) (lf 8781713156148537688168) (lf 14161191059)) (node (lf 1433647) (lf 8855446045267516456984) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 882808889044140092) (lf 14832738501) (lf 14832738501)) (node (lf 16040943843) (lf 7305793440084505690132) (lf 16040943843) (lf 16040943843))) (node (node (lf 981886983952629915) (lf 3457383) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9002857885867424759956) (lf 9372026945722454507560) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 8117234002149041668108) (lf 122609976533143) (lf 122609976533143)) (node (lf 7584161873) (lf 738678305187987488) (lf 7584161873) (lf 7584161873))) (node (node (lf 122606352326807) (lf 1080971123422527516) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900736126696718364) (lf 9371981927318366765128) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9371954918371161194654) (lf 990868890010124300) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2023655) (lf 8117450188125295378468) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4764852231) (lf 3178765) (lf 120959433146436) (lf 4764852231)) (node (lf 1384489) (lf 1008916280780783688) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 1112496870032703508) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 8191246159524894654478) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339658901) (lf 3440961) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221903) (lf 8855337961075482624028) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989263) (lf 13289021510) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091621) (lf 1071938082557263892) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51129505521685) (lf 3359091) (lf 51129505521685) (lf 51129505521685)) (node (lf 2023615) (lf 8855337974269622157364) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 6936696424625011425292) (lf 14967070875) (lf 14967070875)) (node (lf 958563) (lf 7305757417884556427296) (lf 958563) (lf 958563))) (node (node (lf 18144022470681) (lf 1116999920575774750) (lf 18144022470681) (lf 18144022470681)) (node (lf 12685058205) (lf 8855473106447699329120) (lf 12685058205) (lf 12685058205)) (node (lf 15101313244) (lf 8707908114877520871436) (lf 15101313244) (lf 15101313244)) (node (lf 16980598971) (lf 8781650068370359042084) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13423149190) (lf 3522841) (lf 122059079008326) (lf 13423149190)) (node (lf 12416589993) (lf 1026938375871692886) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 891811143248035872) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 8707908115977032499214) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14429659287) (lf 3178833) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446953) (lf 8855473069064303984668) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 15839158380) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567638062) (lf 6493992588950267789338) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 103914386186389) (lf 3383707) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416622745) (lf 9372026955618059157562) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928845) (lf 8707601870102859120652) (lf 123709890928845) (lf 123709890928845)) (node (lf 1859795) (lf 8560181050895361425440) (lf 1859795) (lf 1859795))) (node (node (lf 123705863954589) (lf 1144021519011135528) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 9372081028500401651824) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971973) (lf 6936669404126758780942) (lf 59930430971973) (lf 59930430971973)) (node (lf 139105067180221) (lf 8707755012281399296048) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 113261375897743) (lf 3408169) (lf 1062970465587003472) (lf 113261375897743)) (node (lf 1351821) (lf 1144039662764933220) (lf 1351821) (lf 1351821)) (node (lf 1794255) (lf 1062947929356861476) (lf 1794255) (lf 1794255)) (node (lf 136905372803273) (lf 8560009907512451268628) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12416393365) (lf 3178845) (lf 12416393365) (lf 12416393365)) (node (lf 483379) (lf 8412580081105698816040) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 639588118269378572) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372022478413690945710) (lf 8560172040397571784730) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8117414157133615939724) (lf 1080971123154092056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325083) (lf 9298276011418640646208) (lf 12819325083) (lf 12819325083)) (node (lf 69825364451415) (lf 7305793435686459179020) (lf 69825364451415) (lf 69825364451415)) (node (lf 16712114405) (lf 8560289137286418513952) (lf 16712114405) (lf 16712114405))) (node (node (lf 1351843) (lf 900827139937992756) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 9395658764) (lf 106115691323553) (lf 106115691323553)) (node (lf 134705812644005) (lf 6493992582353198022670) (lf 134705812644005) (lf 134705812644005)) (node (lf 1148555360443678942) (lf 8781650074967428808752) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597575) (lf 8389402689) (lf 8781650081564498575420) (lf 1597575)) (node (lf 3154452519) (lf 900827140743299136) (lf 3154452519) (lf 3154452519)) (node (lf 97926090784102505085681668) (lf 98415820800014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 103363622961166) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004497941) (lf 3506487) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142112670088899641358) (lf 8855193845887406506012) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738445) (lf 1112497972765573188) (lf 14832738445) (lf 14832738445)) (node (lf 2056427) (lf 8191237155624174780436) (lf 2056427) (lf 2056427))) (node (node (lf 18143888236565) (lf 3309929) (lf 18143888236565) (lf 18143888236565)) (node (lf 319511) (lf 9371846805035894243374) (lf 319511) (lf 319511)) (node (lf 1108007568553853078) (lf 8781316788803793485836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 111225344864161882050265136) (lf 8560027928508030550048) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 87421577519247) (lf 1135014318951071772) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472891) (lf 9372062992111659581512) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 1071933684510752780) (lf 1843297) (lf 1843297)) (node (lf 136905708437736) (lf 8781541981979301953572) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1630343) (lf 3293453) (lf 8707854102468317904964) (lf 1630343)) (node (lf 10920940892388331929636) (lf 1117002671837872200) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 127008023060679) (lf 1112510064172433428) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273269289) (lf 9530114062) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 810733705035423890) (lf 3195205) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040583343) (lf 8855392004271011168284) (lf 16040583343) (lf 16040583343)) (node (lf 13893165199) (lf 2023504) (lf 13893165199) (lf 13893165199)) (node (lf 16175177933) (lf 8191345242015231868948) (lf 16175177933) (lf 16175177933))) (node (node (lf 33537050976269) (lf 3375481) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543157) (lf 9298113875234985246772) (lf 4362543157) (lf 4362543157)) (node (lf 51133398294557) (lf 87970325725196) (lf 51133398294557) (lf 51133398294557)) (node (lf 111830139851395718072385586) (lf 8707709967489032486944) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53328528793625) (lf 878300894658461736) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697948) (lf 9298276029010826690656) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101313184) (lf 5903624714399380570126) (lf 15101313184) (lf 15101313184)) (node (lf 16846250171) (lf 8707709976285125509168) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 122891) (lf 3326235) (lf 8191345269503022563398) (lf 122891)) (node (lf 8560118009301034123428) (lf 1135024766928781398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745549) (lf 16577200160) (lf 745549) (lf 745549)) (node (lf 136905372803303) (lf 7231817312605183361044) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14429708439) (lf 3293521) (lf 14429708439) (lf 14429708439)) (node (lf 11879702697) (lf 9372026939125384740892) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 1062970470351863900) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 8191093043734633545754) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121508719730843) (lf 107215269134347) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711688377) (lf 9298122889031309770816) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 96766418878476) (lf 139103322218653) (lf 139103322218653)) (node (lf 2007157) (lf 990879885126402080) (lf 2007157) (lf 2007157))) (node (node (lf 106113677893785) (lf 900827139535339566) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 806225706555179020) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 8117261024846317568014) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 139104664395965) (lf 999895880608383024) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 5435940877) (lf 3522857) (lf 1062977062656868432) (lf 5435940877)) (node (lf 1941645) (lf 1135033563021803622) (lf 1941645) (lf 1941645)) (node (lf 1925339) (lf 891811144321777712) (lf 1925339) (lf 1925339)) (node (lf 9150666052579048063176) (lf 7231862348601457147924) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 32437673631771) (lf 3342685) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466515) (lf 8486403086197690269736) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364932) (lf 8559928838321111941132) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946257) (lf 10335420442) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18144022454287) (lf 878288799225069596) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 9371900862525073948744) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 8191237151226128269324) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980549845) (lf 8781713116566119088160) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528894275619) (lf 1026927929504596020) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115288670369) (lf 990890333708189708) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705543946405) (lf 738668409583337486) (lf 134705543946405) (lf 134705543946405)) (node (lf 9408965512754617893054) (lf 7305793462074738245692) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 106663500726406) (lf 7584096321) (lf 8707755023276515573828) (lf 106663500726406)) (node (lf 11745435815) (lf 1026927930309902400) (lf 11745435815) (lf 11745435815)) (node (lf 954875284611965122) (lf 990890333842407438) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9076870068535266164902) (lf 882783597659455502) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83417800140907063963435012) (lf 3440955) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11142328850567594819598) (lf 7084360458003596869660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465223) (lf 990899682174271556) (lf 5436465223) (lf 5436465223)) (node (lf 68726792429645) (lf 108861583835156) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 15944730714125) (lf 3260781) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515687) (lf 9372026949020989390894) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 7231817308207136849932) (lf 6241869851) (lf 6241869851)) (node (lf 132507057856689) (lf 792721500716531744) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 122608365592719) (lf 878304192522305566) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091067) (lf 9298194957620464107604) (lf 16980091067) (lf 16980091067)) (node (lf 6510338129) (lf 129751768203276) (lf 6510338129) (lf 6510338129)) (node (lf 136905708339384) (lf 1044925280483409956) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 8781695121958818873412) (lf 13355901063)) (node (lf 11342766245) (lf 1008922877850550356) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 882803943590625306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 1062927584633421838) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 954862087519273109) (lf 3342661) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1450033) (lf 8486511165991677591580) (lf 1450033) (lf 1450033)) (node (lf 1071978770998018190) (lf 127555362160720) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826572574823) (lf 6936696432321592819738) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 85835946946058649289785356) (lf 3506553) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362543145) (lf 9298239976024551850036) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 8707583855704349605900) (lf 68725718556701) (lf 68725718556701)) (node (lf 2007251) (lf 107762877497376) (lf 2007251) (lf 2007251))) (node (node (lf 4362346525) (lf 954870334661230632) (lf 4362346525) (lf 4362346525)) (node (lf 4362592287) (lf 9150621013826612281444) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 7231790287708884205582) (lf 15772459235) (lf 15772459235)) (node (lf 8389615725) (lf 8117450194722365145136) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 13758603405) (lf 3440927) (lf 8707908146763358076998) (lf 13758603405)) (node (lf 1532067) (lf 1080987068958376032) (lf 1532067) (lf 1532067)) (node (lf 647179) (lf 1071955128343183392) (lf 647179) (lf 647179)) (node (lf 136904835915945) (lf 8117261028144852451348) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10330428900450345598996) (lf 3473749) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849705) (lf 8855301933377975222302) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 5460875833932270125068) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773485231) (lf 8117360110635189665818) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914654638221) (lf 878300893584719896) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 9371954901322555981888) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 8707655913298387664908) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8121131061) (lf 1071944679627030560) (lf 8121131061) (lf 8121131061))) (node (node (lf 864779649745649816) (lf 1026927929101942830) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325151) (lf 806241099718197260) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304034852) (lf 7231844330904412749838) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 1139548161054572732) (lf 120958090969136) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 3288604685) (lf 3506479) (lf 129757136912476) (lf 3288604685)) (node (lf 12685025421) (lf 1144046255204073483) (lf 12685025421) (lf 12685025421)) (node (lf 7315529805) (lf 12013928496) (lf 7315529805) (lf 7315529805)) (node (lf 9150666052579047833768) (lf 7231916391796985692180) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 85232590957989897477251082) (lf 3514795) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93091568025198314593337364) (lf 9298113868637915480104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 5903624713299868942348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211025) (lf 1062934181703188506) (lf 7584211025) (lf 7584211025))) (node (node (lf 86440483642843358226989070) (lf 878304192388087836) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 33539064504349) (lf 9371954905720602493000) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025097375) (lf 891789697402585100) (lf 123710025097375) (lf 123710025097375)) (node (lf 16443416757) (lf 96768029491236) (lf 16443416757) (lf 16443416757))) (node (node (lf 10773348927599102173218) (lf 1135014320561684532) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 869299194305052832) (lf 1062947927746248716) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9003056068993060733092) (lf 8707601871202370748430) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 8523849793) (lf 8560172059089269456956) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 548869) (lf 8523751489) (lf 8560181066288524214332) (lf 548869)) (node (lf 125906229436579) (lf 1008913531397734458) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 806234502782550030) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 8117360104038119899150) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 3473717) (lf 130857722298476) (lf 1812111379)) (node (lf 15906152589) (lf 9298023787849274884120) (lf 15906152589) (lf 15906152589)) (node (lf 7315628109) (lf 1071955129416925232) (lf 7315628109) (lf 7315628109)) (node (lf 8255299691) (lf 7231970434992514236436) (lf 8255299691) (lf 8255299691))) (node (node (lf 120409073901723) (lf 3359079) (lf 120409073901723) (lf 120409073901723)) (node (lf 134702859460757) (lf 8855473075661373751336) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104419007622332438) (lf 7305577262904345001996) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7584194641) (lf 6493992592248802672672) (lf 7584194641) (lf 7584194641))) (node (node (lf 105014166282395) (lf 1008913529384468508) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311901) (lf 9371972920119112007752) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579551) (lf 8707754992490189996044) (lf 140202699579551) (lf 140202699579551)) (node (lf 974935) (lf 8191201135623248773156) (lf 974935) (lf 974935)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 1044942872669454404) (lf 4630683653)) (node (lf 15503581351) (lf 1144021520621748288) (lf 15503581351) (lf 15503581351)) (node (lf 56630151028807) (lf 806241100255068180) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 891790796914212878) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516071190675) (lf 3350935) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221927) (lf 9297996768450533867548) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731143) (lf 1071964475467087940) (lf 7449731143) (lf 7449731143)) (node (lf 13429788191944845590604) (lf 999880487445594132) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 51131384569883) (lf 3309935) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466519) (lf 9298023803242437673012) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 8191048000041778364428) (lf 16846135515) (lf 16846135515)) (node (lf 132507124957360) (lf 8707655924293503942688) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 8191210140627843072142) (lf 1026927928028200990) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953559197) (lf 9150621006130030886998) (lf 12953559197) (lf 12953559197)) (node (lf 6510321697) (lf 8781641047976964751372) (lf 6510321697) (lf 6510321697)) (node (lf 17114833147) (lf 127554355527716) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13490266265) (lf 3408153) (lf 1062958370958999622) (lf 13490266265)) (node (lf 128104984289445) (lf 1135023667417153620) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 806241101060374560) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 130851414065166) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268893331) (lf 3260747) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446959) (lf 8855464061865049227292) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298487368) (lf 16577708126) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826438291503) (lf 8117288053041151606810) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914654638235) (lf 3416479) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 9371846811632964010042) (lf 8120639513) (lf 8120639513)) (node (lf 105181121531399715324264476) (lf 90169349013516) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2056419) (lf 8781532972581023940640) (lf 2056419) (lf 2056419))) (node (node (lf 6510092321) (lf 1080971124227833896) (lf 6510092321) (lf 6510092321)) (node (lf 4228243487) (lf 9372026979807314968678) (lf 4228243487) (lf 4228243487)) (node (lf 59930430972003) (lf 8707529813608332689422) (lf 59930430972003) (lf 59930430972003)) (node (lf 68726792364093) (lf 108863462883376) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 95668115988614) (lf 3309861) (lf 15838576720) (lf 95668115988614)) (node (lf 1450125) (lf 1080989267981631588) (lf 1450125) (lf 1450125)) (node (lf 1794253) (lf 98417297195044) (lf 1794253) (lf 1794253)) (node (lf 136904835899593) (lf 720657309608706068) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805780631) (lf 3424599) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607913) (lf 9372026940224896368670) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308438262509764628) (lf 6936615359831718608908) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8855513644349823500462) (lf 7305793443383040573466) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121508719730829) (lf 1008913529116033048) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001528627387) (lf 9150666030031676768320) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690034775) (lf 8117414146134136815628) (lf 53332690034775) (lf 53332690034775)) (node (lf 7852564533) (lf 130852622024736) (lf 7852564533) (lf 7852564533))) (node (node (lf 1008911880453062808) (lf 1144021519413788718) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362477601) (lf 1112496869495832588) (lf 4362477601) (lf 4362477601)) (node (lf 130307766132933) (lf 8191075022739054264334) (lf 130307766132933) (lf 130307766132933)) (node (lf 8523735135) (lf 8191345257408394657840) (lf 8523735135) (lf 8523735135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389599297) (lf 120958896275516) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 1116999922454822970) (lf 15369412773) (lf 15369412773)) (node (lf 1859779) (lf 846775145766289422) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 8781442890692871716878) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 3408183) (lf 10403111059) (lf 10403111059)) (node (lf 26941189316623) (lf 9372026936926361485336) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480325) (lf 1112510066856788028) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 882786896194338836) (lf 16846282987) (lf 16846282987))) (node (node (lf 981886983818403986) (lf 3539303) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9002839869819446395028) (lf 7822230230848925761582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 8191020978444014092300) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7584161841) (lf 90170691190816) (lf 7584161841) (lf 7584161841))) (node (node (lf 105014166282383) (lf 1116999920441557020) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187765) (lf 9150666034429723279432) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 999876089399083020) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2023639) (lf 8707745998485074772004) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1171591) (lf 3195149) (lf 127556503011396) (lf 1171591)) (node (lf 57727649128485) (lf 1026930679290298440) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217821735768226848834) (lf 891811142442729492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129454243881) (lf 8560181040999756775438) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117108525703317) (lf 3522881) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745419407) (lf 9150485866255372320796) (lf 11745419407) (lf 11745419407)) (node (lf 7449731087) (lf 16577511494) (lf 7449731087) (lf 7449731087)) (node (lf 16175177957) (lf 120956211920916) (lf 16175177957) (lf 16175177957))) (node (node (lf 33537319477261) (lf 3391859) (lf 33537319477261) (lf 33537319477261)) (node (lf 1368215) (lf 9298059832039456702516) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 7231844329804901122060) (lf 16846119067) (lf 16846119067)) (node (lf 958547) (lf 103364830920736) (lf 958547) (lf 958547))) (node (node (lf 2214846493) (lf 1135014319085289502) (lf 2214846493) (lf 2214846493)) (node (lf 16980091061) (lf 9150666047623862812768) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095008) (lf 8781695091172493295628) (lf 123709958095008) (lf 123709958095008)) (node (lf 17114816747) (lf 8781695104366632828964) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 109962438312070) (lf 3162395) (lf 127556637229126) (lf 109962438312070)) (node (lf 128105521225897) (lf 1035945575126450262) (lf 128105521225897) (lf 128105521225897)) (node (lf 15638012101) (lf 1112497970349654048) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 5903651739295679725588) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10671546515) (lf 3211601) (lf 10671546515) (lf 10671546515)) (node (lf 7583703081) (lf 9150620974244193681436) (lf 7583703081) (lf 7583703081)) (node (lf 14698586323) (lf 16577822828) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332299202606) (lf 7305649328194964455450) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 121506572230805) (lf 3211649) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622837) (lf 8855337980866691924032) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 7231916387398939181068) (lf 139103322218709) (lf 139103322218709)) (node (lf 1859763) (lf 8707755003485306273824) (lf 1859763) (lf 1859763))) (node (node (lf 106113677910169) (lf 878300895061114926) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 9372081032898448162936) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 7231817309306648477710) (lf 59930430971941) (lf 59930430971941)) (node (lf 139105067049149) (lf 8781541988576371720240) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 927837191354310790) (lf 3424553) (lf 1071977664975962192) (lf 927837191354310790)) (node (lf 1941669) (lf 1080990361923141643) (lf 1941669) (lf 1941669)) (node (lf 1925327) (lf 1071955128611618852) (lf 1925327) (lf 1925327)) (node (lf 136905372803241) (lf 8707583860102396117012) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12416458905) (lf 3195229) (lf 12416458905) (lf 12416458905)) (node (lf 1482931) (lf 8486367057400671240232) (lf 1482931) (lf 1482931)) (node (lf 121510330671253) (lf 78074720927756) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 8781532969282489057306) (lf 1974385) (lf 1974385))) (node (node (lf 8117414155484147122316) (lf 1116999920173121560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16845889723) (lf 9372062987713613070400) (lf 16845889723) (lf 16845889723)) (node (lf 69825364418591) (lf 882782498147827724) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114389) (lf 8781650066171335786528) (lf 16712114389) (lf 16712114389))) (node (node (lf 1368227) (lf 954870335466537012) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 12013633548) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474179749) (lf 6936714440123032567822) (lf 128108474179749) (lf 128108474179749)) (node (lf 1148555360443678910) (lf 8707908134668730171440) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335443) (lf 8121098337) (lf 108864805060676) (lf 1335443)) (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 97926681079912863791333380) (lf 135799216144398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 8117414147233648443406) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46731190542357) (lf 3522871) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142328850567662002214) (lf 7379481341585722294300) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15906480269) (lf 107764152664132) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 8560172037099036901396) (lf 1941613) (lf 1941613))) (node (node (lf 18143888236557) (lf 3178861) (lf 18143888236557) (lf 18143888236557)) (node (lf 93696104730989123072213014) (lf 8412670156396781273134) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9076798001593970114710) (lf 5903651734897633214476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107241) (lf 8707601881097975398432) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014032031887) (lf 1144021518205829148) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107381) (lf 9372081006510169096264) (lf 12685107381) (lf 12685107381)) (node (lf 53332690051153) (lf 120955675049996) (lf 53332690051153) (lf 53332690051153)) (node (lf 1121531563521933496) (lf 11006509092) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10134610055) (lf 3326221) (lf 8560289157077627813956) (lf 10134610055)) (node (lf 10920940896786378440740) (lf 1135017070347386952) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7896134315035445444742) (lf 1062947928283119636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 990869989521752078) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954848893111279762) (lf 3227973) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452239) (lf 9150539909450900865052) (lf 16040452239) (lf 16040452239)) (node (lf 16040845519) (lf 120958292295760) (lf 16040845519) (lf 16040845519)) (node (lf 16980484325) (lf 8560280123490093989908) (lf 16980484325) (lf 16980484325))) (node (node (lf 51129237020685) (lf 3408249) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639465) (lf 8486511179185817124916) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 8117288045344570212364) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023669) (lf 8781496943784004911136) (lf 2023669) (lf 2023669))) (node (node (lf 4362346527) (lf 878304193193394216) (lf 4362346527) (lf 4362346527)) (node (lf 1564735) (lf 9372063005305799114848) (lf 1564735) (lf 1564735)) (node (lf 15101296800) (lf 6051198666989325418510) (lf 15101296800) (lf 15101296800)) (node (lf 16846119099) (lf 7305793455477668479024) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 221195) (lf 3490077) (lf 8707854103567829532742) (lf 221195)) (node (lf 1433763) (lf 1144031966183538774) (lf 1433763) (lf 1433763)) (node (lf 876621) (lf 1112510064977739808) (lf 876621) (lf 876621)) (node (lf 132506789404873) (lf 7305604288900155785236) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7895918115861830975622) (lf 3342673) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460911) (lf 9298275991627431346204) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 1071977669606621276) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735759) (lf 7231916395095520575514) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521223348365) (lf 878287699444989976) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416524441) (lf 8855446067257749012544) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 8117360102938608271372) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389599349) (lf 999887084515360800) (lf 8389599349) (lf 8389599349))) (node (node (lf 123705863938201) (lf 954870335063883822) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325179) (lf 806229005090111500) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 6051252710184853962766) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 139104127525053) (lf 1044931877553176624) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 3288604687) (lf 3359023) (lf 1071984262045827152) (lf 3288604687)) (node (lf 12685025445) (lf 1144040762276560998) (lf 12685025445) (lf 12685025445)) (node (lf 1053962173398220994) (lf 1112497971423395888) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9150666052579048063144) (lf 738671708118220820) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 32437673615379) (lf 3162463) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482805) (lf 8855337967672552390696) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 8707502790911056789516) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856946225) (lf 990876586591518746) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 52229017165851) (lf 878294296783290396) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026805) (lf 8855401035659521736776) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195679) (lf 8560172032700990390284) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980549813) (lf 7231916400593078714404) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894308389) (lf 1035935128759353396) (lf 55528894308389) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 1112510063635562508) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003074085041039229124) (lf 90169483231246) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 8523849849) (lf 107764756545596) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1409392645) (lf 14167666970339222224960) (lf 8781541999571487998020) (lf 1409392645)) (node (lf 11342766215) (lf 1035935129564659776) (lf 11342766215) (lf 11342766215)) (node (lf 1026932878649893058) (lf 1062947927880466446) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870067985174806694) (lf 107761669537806) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840616371656237074) (lf 3506491) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12819243183) (lf 8486313007608072929308) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1112511166905303108) (lf 6376005711) (lf 6376005711)) (node (lf 110016824881924623630630988) (lf 8117459186528457113620) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 33537051025429) (lf 3309933) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515671) (lf 8264979113515059462196) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 7305604284502109274124) (lf 8255168603) (lf 8255168603)) (node (lf 132507124990184) (lf 96767761055776) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7010483411371519295630) (lf 878307491057238046) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021021) (lf 9298239993616737894484) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332689952801) (lf 130851279847436) (lf 53332689952801) (lf 53332689952801)) (node (lf 2056315) (lf 1062939679261327396) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 8781713136357328388164) (lf 13356032135)) (node (lf 11879653543) (lf 1026937276360065108) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1112496870435356698) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 120955809267726) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 8855446047466539712540) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223439) (lf 135805256138832) (lf 6510223439) (lf 6510223439)) (node (lf 62129856897071) (lf 7231844337501482516506) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85837127663781805736280084) (lf 3539321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543129) (lf 9372026952319524274228) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726983244) (lf 8781370831999322030092) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2007219) (lf 8117450185926272122912) (lf 2007219) (lf 2007219))) (node (node (lf 6509830173) (lf 963877533915988008) (lf 6509830173) (lf 6509830173)) (node (lf 8523358271) (lf 9150666049822886068324) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 7305577264003856629774) (lf 15369789603) (lf 15369789603)) (node (lf 8389615677) (lf 8191237171017337569328) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 13691486349) (lf 3473695) (lf 8781695123058330501190) (lf 13691486349)) (node (lf 1925283) (lf 1117015865977405536) (lf 1925283) (lf 1925283)) (node (lf 876635) (lf 1112519960582537248) (lf 876635) (lf 876635)) (node (lf 128108608430249) (lf 8559982885914686996500) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1261038683667218452) (lf 3490133) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 132504104607919) (lf 8855337962174994251806) (lf 132504104607919) (lf 132504104607919)) (node (lf 51132995510293) (lf 5682236762817187397644) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773452463) (lf 8191147086930162090010) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506840682637) (lf 878304192119652376) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104751533025091634) (lf 9298185939426093072448) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811278492) (lf 8781442889593360089100) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389566565) (lf 120957017227296) (lf 8389566565) (lf 8389566565))) (node (node (lf 1008894837821505688) (lf 1035935128356700206) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1581121) (lf 1112485874379390988) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 7305631307199385174030) (lf 130307766132963) (lf 130307766132963)) (node (lf 1139548160517701820) (lf 122057602613296) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 5436088333) (lf 3309873) (lf 130856648556636) (lf 5436088333)) (node (lf 15906349233) (lf 1144046259834699888) (lf 15906349233) (lf 15906349233)) (node (lf 5436448781) (lf 16577331248) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052578913616040) (lf 7305703368091958116372) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 85232590957988797898440714) (lf 3375461) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93091568007182266614972436) (lf 8855446054063609479208) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098999269653250196) (lf 6051198665889813790732) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7584210993) (lf 120956614574106) (lf 7584210993) (lf 7584210993))) (node (node (lf 86441664369572614550798358) (lf 878307490923020316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 8486529204579442917448) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 108861046964236) (lf 140202833862815) (lf 140202833862815)) (node (lf 9298276040562678857908) (lf 8117360116132747804708) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10773348921001831055364) (lf 1144021519816441908) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 869299194036617376) (lf 1071955127001006092) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9003074083391570215076) (lf 7231916388498450808846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 8523817073) (lf 8781532987974186729532) (lf 8523817073) (lf 8523817073)))))))
set_option maxRecDepth 524288 in
private def p35540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bcc48b8941109e3a8482ac0811b053a8624d845d08b247e407e8127023e41540b18ea0a3f30d7415b869104c2004c03551f78942126c0418f5123eb00bc8f9c2b700d523be4a188eea3e31a44130801b08ed47be48e90dd0a85479e291858e8fd3127c25084a30936116c22c845323ce1a9448e892511e212fc040808323de47c47198e2d19d6384c3f48e2b0a8604e408981271b7e017c6e88467222947c624d91e2a3df478c6ef47e98b5612540af85230b1e156c2af87e923db1dd43ed51eb8266150a8f4c08b0fc5479e251849b23c638c28f2c69104c1478e0178068a3c3116c22986a520b1477e24a9112a3bb1e3c3c58588a3b70c943a78618922b245420b51d982c2079a8ebc2ad00d5214e4928852a3ab07b413051d3806a112c21c51d18d4a23ce2c888f2a39f11948e6c2f505e600728e5d0af0d49472683d85a51ec1471e077804a90ff23ec43f50a58816429419884390876086c258801d09aa14428e2c48d09de107286bc49321ad470e026804b06ae03c28e0c18b031e0cc28dfc217211d247e245801f00b642bc351459191f6247a2c6c59108da1632368c6d70da211da8dec0d10a2144f63c583d722791fc63c587f0a3770e743d687daa3730bbc056834d061946de69581251e4146d618f831b035146ce2d5855e9197232c23051b1916a233a8d7c3d307f11e663c48798a1fb1e2487e51ad8f1219b4882479d8f121e728d5c351009146a64a18918a19f1e2486751a786b6433a8d2c66f21e5468e1e983fe86c30bb407a8360a3430bb41b0519f99ca01fc701519d8cde466e336804ca1e71e24879519986560ffa8cbc1d907f922d64a188b4a32b22fc48b519381f642c441650fd8ce643f28c8c4cd0a25463e41b88a71179221649c88849b73026417e4899929a2262680cdb91d0201d4680518d80ea3cea8c5c1251ca9462632c9184a30f3f5c7e584411f814616110861aa30722ac1f451819cc6341408b8e548bbf177c3a951398f120d6489c517f8f1615e43f8832b0a2d45f604a9143a2860bf28bdc7130e121bfc83c51798f1244e20d2c781067606928bbc78906b21dac3378796a2eb1d243ee517387b61b9a8a7c773229d45c61a883d305ce0fe28b3c2550ce2012a471c7810eb642a43c9916711c545be1dd83e8911704e469248299052222a17ec2eb05f945b63c587a70fd945ae4a388daa2d30bbc1d283490eee0c328b3c94d126945561a2878122a945968a9823890e324ac43851638afe06828b0c6b30fbd457e04d853901ea39728aec0632205456e0709159904e24f2188c2ef0621455e3d387daa2ab08e43c9915390e224ac49d51518d5e08428a7c6ad0fb506963c982fb110624da0d0c1a1065606928a6c1211a2d394e72981251d11452e3bb87dc915f20a4457490d925624328a4c7890eda450418e8796a28f1e243b8834f0f2d450e8a180dc925b251c423482b905624b439a5145a24e21128a1c883108d45062dd861aa1770c5c85d83e8a27f22ac441c947110544f63d987f0911b20ac4468316a2770fa411c88ad10df24e44374907929a241a89cc76b0f2d393e0988e4e90930d0c11c80e110e224ac42451378f4e1d4a454c8a907d144d61538330a267035c198484b824a045c7344827904e212a898c2f10f161ecc3a9430b85de0c2a187c2ef061d44be7e187c11f7944b63d1835f85da0d7a895c907129a2112894c907129a21aa893c94d11c544963d387eea247056c0f3512183d608aa420c92510811f8e294810a86130bbc18447df8fc61ce43ef511f8f1e03342668510a23b1e243b690f28f371e243cd50bba17622a2300c78d044a170430c45fb8e721d2427c44018bf61cec30043fd88020c6c1fe479b86b21dbc3cd511b96ba2ecc40c8bb6a2332d9c5e487fd1795445e0ad84ef0ab54456045810aa227057c02f51118ef217da887c3d30fe144360ab805ea217064c19849159176192c411c8231229442648d88b7926622da883c32907f114263c3850882c712540b1805ea20b0d543ce51038536440618b88791272224221cc40b087143fe3c490fd86b21e7287dc35106ae079287cc9191286244227fc78f0da211dc26985810f62144419587f089ef13dc39e84fea1ef1ce43a484f490f724ac43d50f584421872879c3590f3543c605884faa1df0d6c3ce50ed8eda1e52875c0d50b0e0f7428887490fe143a6034806b009a012c06a83d906ae4292873c2a30dcd439624185cd0d45438e1a483faa1c3150c86fc83321bb249447850db880a120c2e98029082d43662678752a1af1a2c23b50d581d202d2869c8bb10cf23ec433436586ca061c08450d18a5a11da867c76b0f314336150806aa197004c864c2510099431e026804b218b0d5c12a50c3928e24ba45fc941117d4306009804ca17f1bdc35150bd862e220485dc94d111942e6122804ca16f092c02650b587ba1e9c85350b381ce0cc2858c941109d42be48f88fb106942b6418886592662192855c5cf0d4542a62648504a14f1e2c2bf87f0814b029400e50a58f1a088419850a387ae1ecc1b950a1897601ba84fc491083d42763c586df2137089c30f5099a1322f1431d8b08a133188c3148b0aa12f188c3138b8ea12b088430c50938c4616e42eb5091819a1442127c24f04820cc25d3c7850f0e2e9a588c3b907762c42847c5b90c11) (ReplayFast.packedGroup 6 0x101c21940ff80ae03fa217c407085d10c6203843091fb189484b40fb80ae03ea17dc2eb05f50bfe17582fe80cb0154032405b80a6016a458c14324311b7636e88a7893a24b243ac8b110e92136458884c911f24e4447400f914e003a452c8a7114921a6453886890ab229c42a4843914e210a41cc8a71071230e4a188c290c7250c43148e991fa23a246fc8fd11bd215e47e8856907723f441d49039256240a22ec94708b924064a389009137251c44d4877929a21da42cc94d10b123ee47d8952914723ec45148f7924a2542464c9331225224e4a08892918f250449148c5928223da39ac9310e691186463846091872314230489591921182449c8c308c10c5e44a83169123224c18b488f91220c5a412c88f062d003e412800ea187120c86151a78f12469a8c2c78d230946263c69188a37b13548de51258f1644928a4c64f229145063c69140a21f1e2c88750eb8f1643aa876c78921d944163c49104a1eb1e3487a443d881610f23f6c78b0fd91fd63c587f48fdf1e2c3f744d9881a13623cbc7890f2d1e563c48794883b102420e47f38f161fca048c2f501210c36177830c8c371e3430d509b8f1a426a30fc78d0c3d185e3c68616a12b1e3484a46198f1a186230ec78d0c3910ee205843a886f102c21b45c3881e170a211c409084510862048420883f102420f50918f1e4242287c78f0a1d145e3c785168a231e3c28845158f1e1452293c4090a4d0ae625d82b88e8b1d148ed51c58812471288ec66922392e9e3c08ba6a13f102484f5237807612d4866519380a60474043919300b517d619880eb06070c0c05a4527891a13b42fa84228a4b149c2925235849a08fc0c38183066148ce077824d0091489607490a1049a08fc8e0922503b948c6231846d0ab548be1528330924f23ec493522d8bc217ac3a9522b8fce1b328ebc4bb23ad48968e083ed05b60cc401b8066a40b03a4902522387ea482e018920aa41b0fb415582e8a41700cc1985205a2f602da901c6830d9947ee25b85230b56162a8bdc0110091444e8948232a187105c839d1090d4541b62469112a0b70944028500d8ee61f6a804c7c70a8503f607e900909521c248065059862e1cd4861888ea01312a424e870b20110ae601c82b900d53d6e1a4835301692c4e1a580b4885b065419840fd895203f421692050db9149629287528dbb416c25284a720e510b624e849f0e16416207ed2030952126c911849d1eb603f4089812f023204ac099920d244a39640b1906c81fb12a4911917b0dde126c90591fb093a45ec7ad83e1057a0ff424d80fd0fbe2aac51282c900fa2c4c91286df0dba01745b18477085a16045aa40fd9eb60f8424d852323c605cc0cc80fd092a48aa905c4a92416488a915c07d2449482e3e1920aa45323cc353522786a60d2405c4ec384a60cc2450cec3025e2282761cd3302463b0a44bc3171162225a836c70920d921464a18850a3f70adc2564efd8d2647ea07ec49b0e1203f477e52258e12364a7adc7091eb5488e3848713208d4836296819924193af675e8d2d1a36046c6b34ebd9d7a045c0988ee29d7b3cc40928ebc905f250c4175221881a11da90fc7c11ff1487690e8127027236ca90ecdc5023e3752851c2f12145486e50d8a271002288a478c8f1124a22e2906d20d02153c0e7818da1024e349a781c12302763c0a90cc18523d1485e3d887f0a42b1f1c352521384b611da8eac2b306614286017804886e70bc41ea837288b3116409781190266349268bc2b72141116622c813b024e345a22ccd3702463b1a229c45b08b2114c3e391d4a1df1e24877520785e20dca07ed20701f9484634a87528a271e3c289490b9272242a907c1e303be0d4c1fc51ef86a601228ead1ef0d4924be14582b70d22475222ec92f0e6903f622e845901f912b634886e8895312b4254849d1c6a126c8fa84a7093a41a2906c01100d1218647e88609143046469040fd871603f485888a0a4171274253920520f14826204844f2389481e1ae91f1856e47c2902c49b23e9400e03e8d94a00333b403e8de0897f03248e144ad895a402425f90010f82400a900c541236723bc46749199232250c4675001895a40048d991df01063cb28d9c4ad200202046b1483d928620f241fc933107d239e49c88e6a32307b41085057881e1a4c23b4f4f8d2a361e3498752895b12fc25687c3208d12b625f8d87095a477c7a750558a4646ca7a7c4bf01061f0c7a75043805e0132750c68d08ed389e3c791908d1b1a3c34687529b0f1f0c3e29056895b126c6c3905b1d42410c25691f51c4d3a8624f90549b0f3a846c392012407126c0c891e29b0f480c0408d86a4071f0c25f4ea19d4202040418d30a0b724b482484ab208524b6250849f20b5236e49688daa40335f40398e26a3ff006423b51fd8a5a04328fdc1f104c147e63f5858ea22f123488b51f7881e1d4a8f0c69108ed377e0a28ddf00bd4016017806a897f12fc8204f4986a60fda779c5990a853a867a4807d1af9377e233810a909f03a4025483789b615123f4c8a7106d12fe22d84530946127c3f481731d4238c47168e130d4a245c48e8941124a213c47884bf0102020c6758ddf031237447798113024e017c24a8e2a9de7117422c845301f6150c0438e2b02c636fa750c7e902e6127c25091f70322061482d900523c2)) (q (ReplayFast.packedGroup 6 0x120c2e68447082d4da63d183c3126a22641af536798f2302c03a8bdca6cb4d94039808118294d965f4807b17a14d8e6b7807b19d14d8620b90d3a1a6080a9afc78d0f161bb29aec77d061d38f671e8d5d19ee01ec6c94e3d9c7a3f6403a8e0c9c7b02040398e3ca6b7033c00e4d4b9a96174c6d65359a3be0a2a9abc3d907aa47929aac0731c394d4e0138414961319143178b8a8c8f18b4321864716114d462518e00a69f32b42228cb2a69b1e343c586e2a69719448a052e1817a02dc17792e0a6931a0c2508892a68f17142105345919e22d493b4563886a1bb22aec55d08ce158a9a1c36d06e21fba069c0d30192012a9a0c04b009a087486251cb8916472c02d533f832606344a047e382921f8a99ec44b0dad47e68fc80a106fe1512933c51d24cd4cee478854491eb229447a485590aa23d299cc82d00b54cde1508066a66b03a41f683f307ea4a4c905808924f94cce0c291e2a663125c02f441588f2105292fc0ed060202d220cd25f083149369269004a65f0da4087532d805e475a995c2170c5208da994c7f30fda0c6c39c8798a64f19cc87953258daa089c30c53238c924552990c7a70af2443a111c01d239a088c19847a98f521eac23b531f8c4a248a306c44d006a183298ec409091a11da98dc49502be156a3cdd11d0f36108298cc7a70fb14c5e3ae8792a62b0f34903531383b20e8c1fd528180764a02988c761067e0e146dc530f9e7e1f047a2530d87b61b64892530b8eee1eb4903831b04de0c2a984c7390e7a15e4288832b0fe14c1e36987f2a60b0ec48dc530381824c0604c80dc8d631ac42a987dea5ff1e9c3f84ef38a363bca97ec523096e11da97dc597098d4be62d186fd098d4bde44989170d494bd64388886a5e308cc97885d6849f1c6c12747338e661412979c1490a52156a978c90110d94bbe0a1818922294bb63c4867691af12e40c88068907320e446b52eb91262332434c86912414ba628e88c28b7f102c2df85bb003a10ec21c84b123793a862058ea0a5cf12c421c52e58022013a971c52d034d434634890d08d131a2437452d38ef64b4a946c69125194b860448330a5bf1eb490352dd8d064b5c96152dba1a607fa96cd22f0337066c03446958a561a5423b52d78b22225296ac0290ba61062969c20f06154a8622792a0a5a3478c1ec90049d4312cc75046d7896a00d436b4153892a054c02f50c38b9a430a967c48308294b3604392aea5971ecc964c3d70fdd49de0139276833312e40cc91e2a58f178c2f88752897f12fc02552c58bde0842961c5d3217d4aee017922f12824aea960c4ef215202dc05d877b01da0c2a95fc7e900b54af60338195032e250419892bb81da428295cc0d50a2942fe34190bea19b00bc8664ec384863b0a36bc4370dae10e2917c069245e01aa95bc34d0619475615791d4833b066c0ce8330a45f0f6491752b5805e42e2959c28d00d54ac60a7808b021d081e103801ca55f05dc956c52101f5476e25391da885b065c21648dd92062372889c217222624aa955c0ed24154aa60f78330a54f004c10852a5911a21ac11c52a3807e0cc22e1c4930fa213c42b041f183e2170a26cc4d90ea51836259860c929b1dc44a6493182f624c2950c48f0bce107a94fc35104a94a7605a877d016d4a6e0c884b923c54a6625d82b92382478a94bc1ef00394a562538607085d4a4e05a80b725231df4185528f8ef60c42946c2b704c14a2e30c874d0a2110c62538430a51314bc1b8810ea4f7123c93d494d869e1e6226cc08d09b11aae24785e30be2106c29285610d5611da127c94d055a0ae40c7818b2382093c1fa82e8a50f242448085d6a50b124c35c92218fa21f2c29292210ea54a0e0c29240a4ef120493b5281896a01aa8f9c4bb23e549fe01781c9031e062c93ec941009149ee2f9841ea4f3174420b527789be105293ac5f308451fd61eb87b30fe9177e2f285dea4e716ec30c527180d200dc1984853899a1442230c85308c142ce07790b28863174422184170c0e22cc45f8430a4df112c20f526d8eea1f72935c24b009144260139108a4d3112c01a804aa3eb12ec8fa5267810e048407d52658f6e0dca931c4fb0ac1498624387c10e121aa292fc6990a894976008804aa4b7173c32550d1896e434292cc41f083a495e3bc85f8a4ab009410180a124a7171426d8422a4a300d400e524f890e1f0438486a49197447c21b400f801e232a926c46300bd492e41380e0a493136c20e5247a4160122884c6a3221248e2421c84312414916248805ea4870a8c17452418286445291fc43f009948f609b801f00b5251e0a18946a4771854890523989be1062911c0e71281486601a844b009947e628e808701fd476e3038430a37f0914024519383de08aa878c3ed244543a60748048a15312342778422a12f093c174508f8a4224c2075c0e301d60cc24a9c4b3086d254625d91e2929b0ab425d806c928f022c05b49438c1e08aa306c60d0871250611f824d066124e625a803b00d124ce246841e922b101448a46d7805e43a227fc6d709fd247e029891e9263007c8c941a58eba0692496c4b723f124ae3c291be9097047442549258efa43c2491c785211d182e3c2860a8c131e143044415880a105220cc4050831105e20284168a0b1e1c28249138f0e42a23c9c7810f25141e3c385068867) (q (ReplayFast.packedGroup 6 0x110c6be40d3805e478c0699004a903231c48b52b18a524ac2763c12f026a399a727c02f2399212e4258e4f025204dc7634e4f9096393c72e4f55825e04ec7aa545b82e2516c0b650df890a008c09294810337437c02d4037806e066aa40c51d024a150aa3fc039245d51f601d8939031648baa3dc78d0f1e00ec21e4f31830a0432730cf31027604dc7304f319e6204d47344f6b9e6e04ec7b542a98552063c0335479a6b601420c8d28105520a940c884b500764d6c2268439086e01443c690910ea242caa3bc0e92141463e93b918f24793d46250849d1ea13dbe2ce8f6ea8ab4d6c94082a9054a24e425a840b005e4db485091cd01da4aeca2a94758f1a10f29adc24d04a24a0415482a5127212d4205932d005e4734a2a843d0f1a18049ad4f4d888e11047a65473805e51c6228804ca8df124c35c84750ab151b625086fb098d51ae24f94698a42224aa33c4b9005e4b62864c02f2191519617a82f1021d518e4358877053551861248048a8bf00bc427545d8a26164aa2dc08b022151663bd830aa8af1ce43a385fca4e3470493854558f1e035419852ed8f1a4bb2a29d0b3009148ae255922aa8a3181c37c87e7178d4d6e017935b12814db607290a0a693032407852db80524b6a3a0c02526d916fe3a085bea213121c88449318a4224c2981c47d26914be619c930295eb128497c4431805210c2323c64715e94c4e1a49312a587120c9615239804e48e28f8c4bb23e1069617581a48dd70f44375540d8c465032a00c33b28014e9e31493a6a6f712149bd52d589064b52985c39926154c5e19d9316a47b122491e492b8c5224aa839c48320e6105a9ffc3a527fd513e248842283e31a4c0f84c17869a305a982c777260951360668e26a37b1e3c8de544b889a187c4a68676a89314a40a4855ea88f07443f15445879e0aeaa21c7d7286551061258050a87f23142b9543d8ef617da8b9d1730dc550ee0c383ed03c550e62dd8653212950de2d5855aa86b17bc21051e9829e47a2a19c52902aa1582a18d1b1098d0d960a38364a44750c40259223009950c6019803121662504028452d831214b40a3810aa85f0d6c3cc542d831e3b0a48ac607122950ae22790c8a49b00bc02f924d08c650a606991e2a84f110486d542588da01a2a11c0a7003950862a58476a83f146c2a151f7881a47da966c115259950763b78794a8371a4438d90e68d1f1b9c37283dd0d1e429a977c52d25dd49d62479274a4cb112c20e4107820e499296dd2db082d5066266850ea18710148615417888a476aa0ac6830de21a8a375c1cf270d1b96375846f0dc94e7e2cb934911da4e7aa09c08b021150462fe848f0bf13af63b382fc88b3116475e540f8efa02c495b540d84321afc491540b81860372a04c89911014c9e3b79326a80f1d8c17e5405a7aa1c9aa01c66f21fd50063ae82faa7ff0d249fec77706154fee1aa90cea7f315542db53f78ed61e529fac7a323414fce1ed87f2a27f0fa489f82faa7e317ec973533f929a43fc10850ada67e0122100d0ad04013c060bc8f00a7df0f441fd53ed869e0c3277fc34f0ee20c2a720ce411d8a04947af4e41822e04c477f417b82f6378c0bb8e4082f705ec0ba8f60a7d738d40398fd0a7d3048469153e7881610349c253e586aa46ba9f1c185028a377c02f801108c601a2069c3d90096013406984bf01da087419853e1809a034c76153df86ae0cc29eed0fd27b743bc02453d9874e0ff29ebc3e30f8a207a9eac04b0ce201229e9c529265d4f463ea8752a79f14a40aa836902194f3623986eca76f0f8c9db53cb869a0c229e4c4cd01714ec601d88d52762249c22f86c8a78f00d402653c5805e49340e48066a36746cc2a153c38cc610029e0c2a721654bae97584c6a77f004c3008438a77b00d421c53bb8b76185a9dcc02f049a08fc8e08066a76f1f141c551d987e64762047c08f0306042a9dac34b06114ece04480e501714ec625a88d5119a249c46285730ae205cc280806f087a0a3430186cea75f073449c53ad8f8e1a0c8e553ab894211e493b91b125f14ea617683c3112d4e9e10b93a58b72182a9d1c3a90fbd47fe297836b23fd4e86099859b273f146c2439008a73b113c20f539b9176164434f539981aa14429cbc77509f106460c88938a72b148c86b472f80fe39c2273cea309423aca271c4e70e5e138a980c33926014a8e0628912807b00f49514fb58922107279acfb51e694e4e49f8792a7230be459245898a4612c42c4538f8466454e8a98792a32346441454fb587ca3ed2272c4c909c94e3697a82fe9f6b0f8c7934f359e6a0f9c7da538b8c7e455282cc5b920b14e2601d84b5086d4e1e1a983faa70b033428951ffa3fe043a9c1d2a700914e062468422a6ff1f5c3ea85f6a6fb059405e52e78a9e1dd43ec4e4d8afe0f743f94dfb9c9a37c46fd85cd1bf9393697385d10ba63932973ce250b9e388a584c51325ce144257cc781068e030444740a98152007257acb0915f218ac57a537b890611e46c95379890a11fc64b5377984e0be46305375a0a240c42209066a6e70314471535d819206a260bc0b126b91aa6214904e8d43032c063801c88af1a8422b86a897a7305c5e9807b17d5305e0398081182d4dc60ad84ef01750ac615882b506614dbe2fb826f0bf94d9e9b29366a6db08bc17c8202a6d7) (ReplayFast.packedGroup 6 0x236c272508186920cc283fc5d125b53b5638290c28a2b0204052c5151fa214540528ed527c63bd4833929b23ea09b4826c0571da214848314ed189063e5c8318ed120d13bc625594689dab14546c5492d8b56148c4964ed189564b7274ec1570169333601780668dbf1b6436f86768a2b029428a8ed108824a6c83f843f08224f8c8ef8ccd005e213c74e840b239a1b5a74ec479080a413482590531de23a742cb94b111da3b52666c43f26ea333436b48559daa2154933507f888210fc0178951009603bc0e4805f239e4a6436b8cae91e723cc22b50158dea527a478d27711e23b527d1c17312713b5628e84df02421502768c0a50a2a47d4840929b23be4f8c7688fdd1fbe3b5437a8fe49dab11e42028bf9119a3b6ca588fe49da34f8c94d8479080a1c2c7d1827104da3b545fc88cf119a22d486d8ed129623eaa76ac70b202a128476a4fa38e16477c136907f29423e8a840d1f51fc64a6c23c826d29aa420424f859725a2233c2638701210d4b468ef8479116a525c6668ccf1d623ea4886947724f2118c84292d123c6062c76151b18052131c8d88414a9ab477c83e54d39232131aa68d0b31d8601227c3c7c708ad3b567c38683290e3b527c3c51d00ae1c2c23c8405202a1a0ca5892dd122e48547c350159f5a4054a67d0db0ba61f1ca5654cd841202f228ac0a50a2a10fc223844117e62fbc6cd8d7f005e532e25a8439127218440c7818b29933b0c85980508a2b14546aa54c58c0e192aa0cc185279d4bee3e381270a852fe624f92fa914f06143f14515805e3674a648bf91b3a1c2c052929b005e1044a30927101d22fcc28a824b009a11344538bef2531229e45384791a1636646cb94c524ed2fe60528bf902b603a45f9941905ea0bbc05a5419882202945fc80e924e200bc427947702b64a6ca658253048611348e0806703ba0f3c761948328320222a65c0a502b610441458451250224e410e91c106020d4405e81e70a9e09641da4bf99b3a00bc5fc94c9a3e61c2c6cf94a11a8d531e017824b009a039ca3091c103a207240f594a9042219448ea822aa953503c18687770ab92fe65f780a5005e10449388bf301ce51845fc9493a3aa019a5fcc0a5253610449388bf3005e518494c85150496367438581cf03a23664392859d16ef2bfc1658b5695bf084418283af0aba13ec20684d1003914565f98bef014a104493880e7005e51846ce870b25364a6439182230a2a11445fc804d16ee08f4a4991c100ce2b7c1ed856f1725088e20584b5250224e40c791c10446089c8de843ca4e300bca3094a90092102c25a8c4d127208f4727818f24e151860779460a98b165ca1854c3843a09527c0c91908ad2fee1e783f897f34a6c5fd8d0f17f236a401392991f0236aa124c02f28ee03a411e82492952470449c48a5871a229445e54c18d06129c44954bf8f8e0402a5ec3d30fe552ee13890a2a97305dc2908572a963015ca58438b86ba0e2aa5bc7c7296b1a0c35252878b724a1c30454af921a24eaa35c05728d53d3622e8909125531d625d878b0f1a0adc34886ec814b31d47e88c75014a3d34a5791f504da41a43418f970dee521aa59c40b08a152be63a8d8a860703b41815499875a08427c0c5cd0dee42327a6d06718eb02947a68c7529323e04a578f1ea963147498154af9f021c2c13691f5295d5236a4684c6a95f3c3ca508f66a95b22eca55c59108ad52a6025926b08a1529e1e883a707ed3c562e985cd1e29528ea1890da9f033e0437a8083293b47d47f24f81810611e4a518fc904da47d47c0949d294b233c45a90db1ef93e060a98f80a947020c25c900504da0adc7be8fe5294300a4a4fc5d32119521e01485d320e53fb617782f304213e0623c84051f02436c01485d3116e41cc4688683189e3fb27c0cf811f063b346278683290d3f2624e849f1f9152762638c4f0b4a3f9aa4dc20906960eb418454999eca020c7f15497a4ee41f293cc02924f102260728089016d5256076830126f9524e124823d066152460a6810ea91f03241985489917e476aa41c0e50112035a082c06b08d611bc25c801d04c2019c06781049e9b00bc052840b096a3d3480291cd0dae1134a418fe3096a4014017840b239a1b5c226948301063d92a41d4831fc217343828f7d00520adc8468fe4a9071c2c0418f631e1e173401490730d060adc7b3547b885a47a2846c68320e53d361368c7498ef1c1437a8ff08e231c04388908c98eb3d346aa4c4f893e167c2634c4d896a51ea052c0a5196a1e3c3c6843f005e10ec2208c4f010631da052c0a51966110497b8c750106313297bc02f08164732926c917118e1b22080c6830dee4bda063c8a51241028600680a0814b520c080843f005e523c821924d01a6012c116824b08d612ec83390691fa23e5ca4481e9003a029406391c2a91f520c6c552dd880a4b72a46d3031199522e2948560a9071104a418fc701063d2aa44c0290ba64b0c43481fea90f51a446653a181063542353c5910d4d118602b852108c24b328e8d3a10f8e4742412d1a111362092a42c529021951a602b9468a90710fc25a80d29e9b020c69a4101887e520c23584b509723d346be9043249a00bc025835704da4d0412a8067065e0ca40f781a3020200727a6c411088e3d340419186a90710fc069410587aa04140d14d7d9b22)))) (q (q (ReplayFast.packedGroup 6 0x45ee91b8182a26b16742634faf9106460a7cec5d30b9a3eba599c5d322111ed63e094b48833451c108418384c6060a1b2c4df1665060e3da91351f3a060c38190648307008c242818300b620d42c884570f86524a0c1c18326ae09348bd94c7096610fc01a84390c2a1e3421b884f022632cc7518419023a418477a8529011e25041b2943b0b5646f29abc183298e10fc9e3436599663a8c198811d026a3bd41b2900aa26b1ed48bd8183087e416c86580e701de1c6c128920d196a32cc198920b226a250a8bdc2630f6a41a42428023030609943da900b26ae1a0c21f917b0de6531c35180351242213c3f4805b026a3a8a8bdd3570de61a0c0c18023090a1a8c49087e900b604d421f917aa6af1a0c0c1843f0046174c7ce94ad0de6361c73b51bfa95620d23dac1830f6a46fa921c0751bed46fe22380751c8545eea568ea28f6b060c03a92e104a24aca36dd0dd0a8915f601a843a8307098c0c1438ba1e246fa0c1c38b0afa060c36d8023090a01d445284171176164413287b49f331f0c22b46db80ea22940118485082e22f43f4805b04ca402c09a8ea883070e2c2be8023090a01d413288a5082e22f43f4805b117616440c187b5022632fc65e933483070e2c2be8023090a01d413288a5082e22ec2c887b5071615f47cc8023090a01d413288a5082e22f43f4805b1f4e044c8058cbf197a1f0c09180e90db6512c77d81dd26ae1bbc0c1949e9f3301d460dc265114a008c24284171176164484690770f6b1c0c3da48a58ba617347d3457d84ca15f401184850d2e10441c58dfb082e22ec2c887b50e0638ea3dac4570f86402a2bec023090a1a5c208838b1bf6105c3da838b0e0e008c2428697082237ec20b88b711a222f43f488bb0b22099402d857d0226165407481e707ea0b848bd92928db7004c00b80e900920934949457d8d46116c263454988be14fa1c5c38b0db601d413182512926008c1ba87c30afa03a4959804900220054018854920d21bcca25904d1f3115f63e18023090a539445e87e900b604d473b8ead0de6512a1c5c71b090a008c36d807504c61a5c02c841104a222940748c1b093201242be80130226056402d9243201620d41ef87c30546228c1c591e4914b094403a88a52925539686d8f96914b1c6c03a87c324860f7c7cb8ea321b604d417c88a4a9c709ac80554e18de61a0c6c354df929a0842a6ec15b240952b6074905aa897174ca5690da9b0f1f0c09a91ca8db71b6c1318df721b61ed63da82651c291ed60118485117a1fa402d88bb0b2204d46db8dc10ba61f0c38384568db7094407480490062005400892b30046121413186db02b602dc26d92cf116e234460d86ef0e3615248ec85950b561b742638e348a93056c05a82ef016e13ac94e929306420c6c1a481e703ba16ac2a4854d035212f495884770f6a361a60dc0e904a20124008815b016a02dc01880152566306c1f991d9072e0ba40ee85ab0a9252441ec81a89837056c05a80b725260d2417481e72486096c2d585490a9a12f423b46db84c6008c36d871b1c6a37dc80a8e468db7016420886970932098c1288c1b0afa056470a457d84a203a40248033002a004482d80b7016a4a7427a82ef129a1d0c3a684cf266a17fc17481e703ba19dca2585ad0afa1b6c23b4c1b81d201240118e351836306471f870721e241349218e46a96b1bcca5a508d8de64232a6dc13500b5536601a90b8a9af531c220904ea9ab174c7d354c7a0ca110c82054a1a39a42caa4fc9412485051e0c4814706d247f291dc2a7247544d69069134a92f418426f8ea2a9270994805546985e247929e4c6830dea1a929d6c6830dea1a8a970ce35088238a2959c44d278d448e0749122a42342cc923504d82764eb2075c0eb25c11066011813709be442491e845f1066437441888b709061062124c52902aa157a0f5c2611dfa4842052c2491fc6092405284851fa207ac7be85d3005e413421f844708823f847e384b50c1a10e47f286030dea128434186a3122e231c95986caa09b174c017802323c647cc7f241eb84923f440f5843f088e41247f041eb849202948268e83231e3f749e48c7f18fa3f440118411005e49c4a30937501ce3f9434191e31daa17140f58fe0a7934ecc7e8504d882241341248fd1014a4ece03f8f1ea3c71bd4846504d81d249c228ad1bd27921442124c5150492419a768d4830a1e1cf42668089276605641854249a8d24a6c28a80a5090a008c831949304923a8ca4b8ed10976478c0b98185211e3bd2768d06300a641a48268ed10d061bdc77a851b123e06148308135279e402aa4bccb3196a1044938937501ce41a411186830dee41048398443087e41248324249996632d401784110492213c7cb843f21b622ec8f98591217e41a2a49c51528d232cc65a80a5005e10442e285cd0ba641947cb926b216e518412480e7087e3a8c8c7906103d707aca494adf823a3bc499c41eb805e5184935824b039207448e094c703d62b7a111c02f28c24a6c2058c4d1c9e088aa42c4b90b6a48c2a34c515014a01f47a95375805e518494c50e58d061bc487252dd82925212798c1490a523cc296dc1370f82472a968c4a528d11a1e3439076a09300bc85b4f9d8ba617347ce46878886412228fc6870a3e224a933c2270c39430e2948110a10f1dcc2ff48db81ba) (ReplayFast.packedGroup 6 0x4dee74794e120154b8e971802f285610c46b852e3a5c600bca15936d886240829b5c07f1e154b3e21892cea5c710c4017942b259f01fc79e4ffb886200bca158269206136a67fd908f1dc130e661c8d05004a350a61cc021003e39d2230c40708c1080609a82f90402016a218c26304ce30e42188d469a7736a469d84611a5130e613392ce986f30e461b8330a0bf1104223905ea08f4b8c83a8443208d4b8e220844720b94b3e967932d0862367a967c26926f64b8c967936b21b622cc341929b0862101401782a100ce061480a8d8f1de234829b5c2690862367280ac02920294b3e967935789724332967d2cf25c710c46c58431088248dc6bf52cf8862362c1348431265a432469a8d991b3a167c37a94a2922b174448a52b5888e366a6becd7d0882111c6c2518fa98e111ca6b51758fce15ca869c47909023632864c4a1093e36aa839d3cb00a13b8e6b481191a7537966b281191a69336693c85d121a511be08e8ee2886311bc6f2947728aa104466c84309bcb09946f280ed04d2463c218841120e611bc1288269005e104402490a1805e4334150806703a2072485092310e921ce427d50798e7a45d2839d23708a1394e729812302763972737d387009139b649386c899b309442284c5b83ee18fc0d24c598ada4a52622c07f02e639b47b6908f18b111be1348de501da3d9403f9066886310c4017884f253637940768485219a0a8423780670d9a05cc0c29043277209a466c8c45211e30e2218c2a104d24a0486492b51bca03b42428411265a3d949678e6f20e608b403f90791f3e411c83a84311f3e41fc83a4c5998b631642168ec884931f5c1244431801610c2967c485004604a402d8831116e01fc7cf927920e939be755807f1cdd47b62bd85109bcb0a846f284470c424a04a634ec18d061bc448f4de59bca48dca6b47cf8f9e4f42732ce650252045c72b4e659d82047473250a188da118c91891ed0abd379621f90c8995b110465644eba14237940978e16811b13ac04680b695ef191c5c78b890c662bda955d2e3021d4aa61d680b8a31f3ac48c7907c9ccf01d40388e6686d30da4088529780ea01c47a9528ba34e4fec0f352718f4e170e3b587dc89b3124c2e185610f961362917c2691d8d460e291815b286d4286098813b1bb53dae2428023033704ec0cd8ed49eab05641f981e69dab1f147794ec79daa3b1a1c5c0e907164cd276ac0ed00ea419a763c0ed1c8931760f7826098a7050c05a48bd889a10da111c74309e903b662e82650306121401180ed265a088c8059183025e016c41888b7082e1734832422380fe03b4017932d04ca060c242802318a61734111936b0e0a3b5445d88bd116e116c2c887e911a20a8422b805b098e01ac3dd81131ed61654231846d0abd314e62e81831ec503b662e8265090a008c0768c53201604bc02d8831116e105c2e680711c75314e03f80ed98ba09940c184850046104402c90a120163d646288c530b9a105c45e87e900b6044c76388a11eaa022c8f492b107aa03b4126894101ca091494940ed98a631448bd80ed08a145ee02692ab00a103b620580350092007407280ed255142861318c5d04ca060c03a8c5f1bd2375c382908d8f86512a7cec35b01e131761318c5c98bf01fc62f4ed3929a1e643b682109d970cc415582e91ce30f4c3744c5f80ea376a62ec265030612140118c5d18be4a2c7cb8c5f80fe31741328183090a008c62f928b2119317e62e8ed3265a09940c184850046423486d85d3117a478c3f48f3729b639c262eced304a20994242802318ba01fc805812f22f531760c18f53214203b49b6802f265a09940c184850046423486d85d3117a478c3f48c5f1e6e317402d922f1ed6048c2358ecb01164a5ca3d4ed39f3a49c4132848500464b3c7698f9ca59f436c45e87e900b604bc805528ba1b622f43f4805b1d8f3b1c805527180fe49c2155c2a7055549c60c191bd80ea378a8c1cf5904463d728bdc05b106222dca7250e782ca5212846c1831e1d420e39f8798a1031e343c4867ca0e75154a394fa58d22439a7cec1831bc601d47a942ab85560cc2769c07100fe37d20aac15527a5332686787990ede158263ac2ef2101306e15191e4895b0a8c25648c38f860f941c64745805e4a04a3846cd85e20bcc13042ad8276048c77b42238d06173437890728323062c94541838322060c1568223087e531c01782a9265a12d4626928128f210e415287452165088e156819103061044996822318350ab6383819103061a5c20886cd055a4cb438f917b08a24ad42008f9d17011b3621f844729ae332c66484b528f203bca3e42ad8322060c20882ad04474ad4938845101ce088a29ac7c329690ab60c886830046423476a94d4849f0d149c74191855a093c0c1929b265a064412894770dba463c75987c10046121402984050d061bcca5a91cb122e246c44988b70a6a4b3a127c24f055b10fc8648182849f098c0c186cd23ae004c1568c7528d2093a366c1832536064436e86cd1f56420c461870720d1230e86d88b711a2121489a90688d9b060c94d86dd0046121484686f30ba63e9436691351f2d1b363f38023211a174c3798683030600bc2428053080a233c46a88cd105e46a445a88c3124e3bc402d94b5259e146436681130f76136c146900500ce118c0c285611da5)) (q (ReplayFast.packedGroup 6 0xaf459b808300f6312c47c8c0497bb1adc2ff4b379186020c59b4b21870a0dec5904b37849a230c017807b1809230e5ee8b3700f2230c03a826717b12f7600488c2966f230c602807f04ce2f4258cc4411d8d2bd617982f118352b7e6568c98957b0bcc17792c49557091c1084aa385e60bd42059250924300bc126491995560dfc55148c3988e230c03f891917b9247e01a824c923300bc1268c7311f309d405248c3981601e462348958912121481146a3890e245c47686a30a82171426d842086d7022c1b59490806f04cc01b47b58bde24ca3a2c12d1ae51cbea4489168d97110407646c588da15822b3c48521a5115626d8fb488630d34a54442d89724b62124c49304910a8623e8af512320a82063c12b05f21f0c06342a9a57e2482150c4870f69031e46180c708ad06561a28232806f1f1c2a3400984c64cb40048cd30012099c5f98009189a32bc00482a92536331c004802f055232d40ca8c6b0542019c0c28c430a4200dc1348cce832b002401781952856332a154c26700122fcc154800900fe3152154ccb5001106560048431193500de23f8053080e173ca60891727590026218802f265a002401b824d194d00de004842d055206549968037001201fc7b342a980120aa20cac195001210b699682a584ce367a0cac2a5005e50ac0ca8009265a10b47d0807f1e3110be25c9394885b0024996842d0e5e3ab2216d32d00120a942168f5d08fe0024996802f28563dcc01082a1020a07a41348f7504ca173c1008f36885b01fc154d32d20d10a960048431265a0a9474c803705524cb42188f4700fe40aa152d32d0862002415282a984ce35ea152d32d08620024815932d086201fc7a3929b207211fc01782a100ce05cc0c2908f1ddd0026004802f239a11ac866424d881247320cbc18500d211b4088400984ce002207dc47d08f640d2005d245009602bc7da4009801200dc00594551afe002401b800b28aa2b7c0048037001651548204037806e515401782a928ee48944a0824d24fe3b42005c009006e002c6cc8009006e002c7b0807f001200dc831800b81f634d4004842f085a03ec0cb8d8b088a1bec8668d230016365c23d811b17f20a94466400b888a1bec22a8de5054a233400582691b39065e017942b1b3500de25c803728ce0c6c95d40fb885a10bc017942b094e00249968565219a0a840828067002e18040b985671ec6181c7a9847f0df611147878ec50a4203ec2d78f5f0b2e2fe40cb8b19119a1b14a1f40fb88aa4b040898851105a42c445f87e901f5159e2b2802f054250ac99681050c02005c86686cb0c0e159c2d7807f20c239042cd8abd04ca05b22b3d1c508aa10fc960811300fe1d144168f9710a2122c2b348518042016a3a2c2a51de91b2e03f906488ab13bc873442d885e00bc20480090116007401782a103de4af20cbc407032e51b2152d0b1117e1fa49574197a5a22332004c009054a0a840ca93b90e89065699e8409005e0aa499682a100ce4ee40c58185009242cc0f7801d045602443a686168013099c004400b88fa313a004c91f1a8e247c217933d1afe247c69a891f1a162254152800b085e4cf448f82a11b364cb401786070012115403386cb02e601ac25c84a11b3a36642cf8195049a08fc2168d23259a214447c9174832b065413f82f91ac90656017806b0972019c0249349069a16d459b40099a1634d422286fb005e01ac25c80671b3a366462788cf119a20f442888bf259a476c6918009032e06544a0804901b209fc61c8d6495bf01fc7a5491f8016225403f82691ec9225600585668fd300248ed46cba1ea1874024831d2691159e1349066885f10c46b892cf26d9002e217933d054a00bc0058fa70ace351c03f8f0e8acf1bc43418d451e1a39dc7c980530916007c094805b123e20d441685c5124e22fc3788683080e129c30394c10d961b24146806b08c612e420f8f9b087e3162005c42f0d060a940178567045a093411f935b28ce225437885cf15be11f435189171236248485888bf10ca23243f482a100ce10b40058c451a3e360c68392cd1a61311622294c48017008402d81ff1cca002ca0b4adf912a173c37882a5085e159c1168683005e0a846c5802109161a8c48d886503fe07a40824895a65a0a94217856726b60934a3386dd047e1a0c017889508fa2b7c6888d85080e34ec21682d500cd2b7e23e824d28ce08fc01782a1188a019a44ac2a5085e159c126946726b608fc341802f1b22411475490710042122c2038adf1df610b499b45678d0600bc026843f0896159c37885cf054201ac24d84b91b5211f49d689170b2222fc46388d5112a34d46278d98912b014c03f8f4b080e181c94a88950d9215b47b04da99b16173c37886830042122c35189210fd2016c7a981291d45159e8328d9b00fe3d8a217d23708620a946d4935708fa3b0421793ad0b9e4dac6a1442f8dea11f425089170b2222fc46a8f411ff634bc79c8053080e1114981946d0c0e159c2174ffb989e111403f8d6c9e8335d403f8f409d8335dc03f8f429b53409c6b78f3b1f123a3c2e781291d810a9613382a49873009409582f901390a96017942b086235c413292e3005e0aa494d8ffb0d2e10c4a158c3926f61bd49c790b3054a019c0b98185214236a4743904d1d2536a624594e11b514e3e01782510091) (q (ReplayFast.packedGroup 6 0x4aac30d861909660b942565115869a4f2c0538eff28b208a488a821b020a4aae1728b00844b4aac0844105844a041288ac01b08e6445416d8260a22b006c00a911504560b7c5805115844e42662398c8f803609825fbc63f0c6e271a581c9c914f218ec5344b01960242645df8b03177908a61e68bf727960d3411480e907ed08a61e6834d17ee0c2c39b8739262a4f2c11492ef270d315e29e853b147908a663a81ef015a0bbc99a80ad069a0bbc90580092846069c2389114820b08a4a11403983de00e40824c4992ee260c4ca898f0ec245525fbc34d079a4eb413183f697c731245ed8bf702662f8a624cc49191e04bc62b4c49826204ec62453b18f5a4c529d6c1d5039e076c1e68263241d4e7e040900aa72b355c03d8cf0a19b43346e25363a71e4d569b1808126a94e3e6a78fb900ea37fa9bdd36d1f8a1bd47dc536d8e161bdc81540678072019a9b5c487091635ca9adc22b12861854a384ab980e6020471a421f8f8e04e426f8ab8840f081ca2c421b843e086a26ac89909a9115621f8454a59b11f4a465295a962245c95f4b1380a2497458992949ebb3d7496653578f823bca803c79521da1dac35c44bb897600bc15c804b009a334c06593de81db402c0768d61001201d470840eda016401c9ab80ed1ac9339e696807919cd4d5e22284471fe9401e7fe90070d9635a2985c7ad26161f6a95cc20925ad086e10d801c8f5f1ebc3f651018c1a3802780c21d05750a56880829482f705ec7628f011ba5033e89e83dd0342069c90b80cf021d080e1aa8cc883fb15541d587de800b080c00281fc9ee3174c2e790329e2f3ccc2e78f0896772cec1bb8b5a8e9b15ec95c45318e9a1d1c2984f1588223c5478b8f70a67b1ce43a385fe9e8b0324582c57f03452c0e3178b0496032c047a28b030c4a2c1a7a2c63f0c662eea580c6450c5618dc5804f17a67a3c5c2e88f44a67b17342e78f0aa66f19748c2532d8c824c960fb8fa6a5ef123c93252e387a20fe22c6c261002e0442295c58b0b1a14ac87352d9842a0b0411c52d786964ff2327c64f24e54b4632a9324a59f0f440e981a6a233446480987c1201d44663e187c520f940e683d911920722daa966c035089649a4026911f287215f2962cfb3001238527a0c48d1e814b0609881291d1121562408854a0f71f9483d5045900641127fdc8031ff54afe23e93aca57b11f49e448f1890223c2388c70b0e2131de3858c7697f311ec5fc52bb8396529a36bd2f70dad3a663b48e9889ab0f1426a40fb88f203ea957c9212679225623f8894925b064c49652838062520a91cc4812471214e06a885298a3230c6284cc197fa3302852c47b273d1aae20486aa807b00f485251e989564ec288bc02f030a509494149478a5213bc8f4911703a2251a2b4c56920214a9e58e806315cd4a56028925d2526082405a528d880e53028e3c02f238e4a62465d26f0842118c46540138976004a93fc68325ae42fa92bc74d0bf1041e3a6873b09f1004e8f98691056e004c00a847700da041c8f248538af6214a928c2ef0696470291bc0e902b20772870c13721c248f2912d22520761c3c7e152258e121c0c7e0518380e636f28bac94d016943d609d8850a1cf1b641ed87eea1a7004402650cd80e63a12850ce2100e635ca847d03922322f3e81c8bcea0f741ec88c9039208941ee3ff88070ff22db25e7c813179d40e640c8803207141163ff87f716d140e64078bcc9ff71fdc4008b5a8a233eec7ee84df1d050c9e19387510a213e8616d835117f5353694f80509a97352c2e685d11a993e4e16e94c29837125c60d4f7383ae012a1b5c52f06d516fe937844b006a16fc78c44d98a4a13627b0c5c5289d1a4e20f841d0ef21a4a7aec4b11e9b00d421c943900993d0627791828d271a4c2fc4f398d06121c37b92148fc706243f14f3787661f7a78cd26f24ae49922e0c2250b82186a786c4ef29b93bee004922e9da303049d493929d830bf409f885711113ab61aa876d0f313a7617d92f5046d3a6619c809905fd39963c285b91e99088e39b82229bcb048c09a8db29b532b545688801157d36466c88da916b2201c5db4da9900a20745b74d919032205c3ff8b5c9b0b167468f40cb8192032c0344d1b9ace340c0908d1a9af73f446aa8d3b80ea3812698c5990b3a418268fd0630b4641ea66ac409091a4bf2669c06b07b201a2667d2a7009d13563d2835e81a31354068809099971dbc3cc4cc79186325a657c3d3079a1ee262cc44b29b130de1238abc983f01d460c4bfd97fa316403a8caf186e307a657c00918b2020463e4c9188d601aa636c03b096a10e262ccbfd17dd30de134936697fb2ff462c88c3195e01ec8ef8cad0e961cfc192832306321d4419382ef09fa09d461b8c8519aa09e426f8c6d04fa32443f082f90f8a2cd2657c27517fa316460f8267014932b60b18157189531ae248910c97fb24846358c1f00f601d4642826717f931ae1348c6a98a70bbc17a80e918a531ae490827526cd31666528c5918e6020413a8be498b30a040048be5189f01d46094c4b8e7e1d4417782f509ea02ea623c2ef05ea3a72621c497221930e600480a49837051402f4c0b89f2513a602c68b0d99065e17882f5032d2f6617982f125190106020801c966f0bc417789191539230e59b88c3010602045ec4b379186) (ReplayFast.packedGroup 6 0x3c825f1c07919c92f6e332866321812ef6206840908ca157c27e4bbb977633f47338db497772eec66e80791a112eee733807f1b812e263dc91f697070f3c16f83fe96ff0d143248792961719148b2484b842e08e23a2c5fd28221072094c1291a5e1d14682411b9096046c6928d0d022a34da56dcd1d1ae60484682406d874201b256cc74309f1046e08d914d19f9046e096811b19f504a656c8e9302523cfa56cc131026e398a56bc3d1079e3332569c9370f251cc649d8937120645ac2ed873109c12b467928fd700fe356a567c0a51f852aee55d8c5500fa01fc63d4ac980ee33a2562d22f23192b0e6be8d7695833d0c0948e9695772f6c5ef808317d52ade0408d7a954b343475280811d092a6668593e91b2d2a4e03f808100ea3762548c1db07fd0d8603d8e3e814f0f0c1b0406d869a029c883806c9217262400e48fd93020072445c46b27990a5e43d829680db01b48b480a701d20ff243cc48f084501b60368b0b014e0ff40ea81db129a21e456b8adb10022b0a43cc94d10f22b143fb8ac090f320343fd8ad88d8b378c70280831c6910c621886c500ee01ec7ac46c59c76020c6f4410da0163ecc041810c8b37166c2cb8f1c88633c9470580791fad08a647e8b7e80db01b4053820583b60ff20f7c4630d8901b6053806d07f904367d9900b00f6376a084d3951b1901b60f783d1040a029c11480e9022610c4084805f08c6119c036810d0f571eac43c890b243a222c03d8ea49217385c03d900a9117487408f807b1ded21e67d98e85023e3b723d5c46f0f5601ec7d98139024e39423d5d21d1b7604846e6446fa01604e40938e588213044c2378109021a005c23a82608c8f3ecc09d81271a31157678190108a5f40442ce900a83df029c1a681ee840b029c1a683cf03df0fdc63a873701d20c320b4c1cf07a2068a082cd311a3d029e172826327fe3bfc0b481ef020a081405383d301d24e1a102cabb10161fdc56a41058dd60d3413193ff1dfe5164053816903de0af4114898f154a2a4c5688ac915ae0b5c1e18a9900c608142978213020a0a6c35f8ace8a5f07bc0b480a704c63bfc1a6945915924ffc56b82050dd62a4c0318229154a0f0c15e8b0b15b21b0414c4205931e21e4485940d0ff22b3c56c81051615029e053834d061a1cf404887710e6e2a440b49169279607bc5c182bd281e0bbc023804301e20fb485982050426312400e4169814e0754056816904f24f2a053c2290a5e029c0569413039e0024955452f869a03c41a6830d0ee21ce48b481ef0452076c1f681cf03aa47f43f882e5156d11be089843104f511b609781231d7d0a8667c80791a7d081e23284710ab507be08981ef03b60a8410380e908610a8613c80e92795081e1148a91087e0b5c17281ef07da073c10380e904f7222c13d8e53026e11ba13dc88b1a35081e089940f25ba0434a0991fd08da119c23a9217279601b402f86e9041e09ec21182070a5e157409c900b20260a846b5455d9b1a33c46d38da11b4a1c1c3f392a68a5f340c5dd8d0c840f48bc5de8a9683df044c114834d0a5e119c0f7810f014e03c20f7c1ef04ce11620f7c52f08d211942318b83092a34a417282e115220d34177804301e24acca1180a7040a081c1858eff25da1cec33b81ef1d96187a297c113281e14bc323805f08b215842978113281e157429185b48c8f044ca07948b069a03c40898229069a0bbc053805f17122f8c3238c748a5f044c114834d0eee4ff48b4827b014e1eac958810f0a5e1f823d5c113069a4ff413c820515a609ec3bb940f08b2156c3d587da95a745a4548804328461bac9c3846b08e24f9c1e985930b692ad610a824e832b08540ca83450eb6454a558cc5f19cd2a461728a90955f03b48094647a826043c0e7864725552a5e7fc8d61026e3a1a548cb830452503c1778cf50e6e1ddc3b8877b04c64f2c05380ad08422a5c958855d03b6058c55a8a9115a22b4c3fb938707a62b52548c2e102c615740ed867f155e130c5489026955f2abc4058ab0956b15740ed8d2904a219fa450c8a120152a5e67a8263279602b439b82ef266a2a5c13193cb015a33d43b8877704522ad257bc46308712ad6133938707a62e2455b4a9783b616da548c0092556504c6948ab5079e2a5c5484ab5928245ea54bc3d3156a2b24563880b15952a460048a9715223bec57b46018afa10dc25986009a5336a47718d289b5336a4772812f1d9136a609181171e6533d61a6826306152c1e583921f20252c1e3e287c320692aee5698ad70ffe2b6a55bcda9156e20443fc8ac4956f2b5c40b8ac2956b104c55b8ab50ffe2aea57bc06319e9191e236947e844b089457b86470c62192458352ab87a2067a5fbc5610b6d2f162048b8b8d5a17da585c78b07a631d2112caf70c8e2f1431a8b0a833f08940cf4b8987a20fb4a09845891fb23f498a8b8b0c6e2e22581c5c517ee2c0a8c6d1151bba01fc70e511580e24632861cd2f1ade01e46744d939a7a344e6c9807919ed2e0e1318b82977f05c4861816891172efc4458cfb024e3432445c11f11152efe09a8e52977b04ec09a8e92977704e468a8d090542344a5c1c34d06161cdc88a92ab18e92dfe5bf8b831776190c5de4b838c6218b45df4b7f97062dfc3158b80a62b18e431e8bc4a5570b841e9834d06161cec77f94590c42))))) (q (q (q (ReplayFast.packedGroup 6 0x314c04e422985de0bd49b8809c808b01141348cc0813b01c462840459126027465e873f06321e5c02e874f064a1a5c126891f0c3608a40228b0104ee17e2126c8932016247c27388931862007c245813500b620b445f809d197a002460a8cab269e00b48ed8af519850116022824c845301743a7873f044a08a412285f8813b139c4498c31003e30dc22792a104a2319c660848b00a2099406c900b05f204d402d8831107e0274051800d09b64d1c100489389ce002460f45a7a51a4ce2273c5a704c62ff434b88c30e9e1cfc5f7849120da443460585f9089e139a1b2c36518c209b44494365912607cc3a7873f04ea09c46428c71132231cc2ff85d306ca230c63c436598e607cc39f875105de477c6568c81184e13f49bb8364932309c46388275190a07cc02e874f0e961cfc177849118f2230c5a291df221a17e464087e126ee113c3e38b3d09862cba449cc7917fa1a5c4494951a0f6423c5b84893966e4d9a149c1d300d1017602e800905250bce314932485270a4c02e82f30b4f099c5f442f38526305402e82f30a33098c63342f380ba09a4660949300420bcc341805d0dde0bbc17a904d196e01c46288183192e4dc46c38c3085270a4c60f8bee88932ff4461818317dd0a4e02e8bfd05e62a8c13c829315be326480a8c68885f00b4a0b42f392a2330c5fe86971186017415e86ef15de098c6378c1f17fe477c551827d19ae32c464987c70526329c220944a85272ff434b88c30e9e1cfc5a2849118d617e43318af10839065e10b8e9c80bb254439f832506461d4417782f300ba330c63c8197057630549b3829300ee31448ef8cb7085e1994338824b213e319c64b8cad186213f426f8b17161e174c17c8cc10512402a217c32506321c8c1438254832f0bcc4a88325063211244a8805d19860bcc28c874b064630741258c670fde065c13a8be8832f248464b8029005e307463c807d26f23144a2f929b032e30c465d8c41023a016c4198273085e43748058ed5196d146619283190ce21126391826f04a90c9e35987f714490176377895105e62ff434b87230cca19c4461805d0a322ff4193844926ce1a5c5768b3688932ff4341824b0d2e230c8ef85a70892029464c45a798c231cc5998c8088932a8c1258adf132101765fe832709421a5c46185190b4e4d9c8ef8cad184e017422445a7814a517c615451992422d149b34327990e2ff434b88c3064e329c5a28aec864f321c5fe869718bd0bce4a88c7d05e632cc5fe86970e460c9c61180a51242329a193cbfd0d2e230c04983270b4e224c227851891272ff44498991004e2f648f1499197fa224c80a807b180d224e03d8c128b4f2ff434b80a512423262193c8c3087e169c490929b15be0c9c9c445a780f6306228cc4e715d910be191831905de09cc1fc900b07c60be44f58b29085e1f9c65d44e795e23ed2179cc7d15d22544192832309ce30c428c8cb705e6169c15d8c151126325c950936718d631522d3ccb706460c64a3b802f18a20ffc8e683e70b4e16dc50d42f38e460bcc65e4893986226447f68c671126174c6028cc0912730c44a88cc3180a224a4c8c951198617143578893895e0154240840519821a0c85f8917112614746208c5318a914660b18be926ce01f4a3b8c5089cf31f44a886ef11862ff434b872309ce26440ad815f0a3126464a88bfd0d2e1bbc63e872309ce2fd4461808123be2f52273cabd1876139c02e84490a3302045ea4449889209c4614444997fa1a0c619869708fa230c3a5873f06ea1f1c90a87e1122e11240938c2527c601ec600444997fa26444c994b12606309428c946480bb2ff43418c3308fa230c089808117aa05140ae8c251852015c28e87c7242a040448e8405080e43746158c2f00ba11242a24abd91862af45758bf502b22f860408be097eb230c5ebc2ef05ea4352575c8c302ae312a55ec8c3157a2f5c5754abd91862af45eb808117e92f5e0748c46957b2ff4341869706ea11f490a89170102322c5fe86971186055c0a18bd7296210145f28abd0515322e645828b189749146254c8b957a312a62fc0a5184701ec6114bd98b8a3fb2575c08117fd2ba64a887250d2e2ff463c832306320bc4177827307f2402c35983e315d22bac1bf8af2968b477c6358c0a95e31cfc3a891df09f10bce34b8bfd05e60bbc116822f22a2319a4a8c95116892bbe0048b3695db4d9462f8081183925464a8871917b125464a8874f0e7e0c9419183191546186c5a2869705020a241438bfd0f2e0fe4805825518ce31e465e86af07c608bc5788aed0c4a2bba63ac63114d131564618c5100ee305460ecc391242325a5a2caf51689302e39f87511815303e13e8c8a968b25443944b37987224846394b2782ba4912224c4492491254638d895104963fb4331824b20863064659807b18f9254638b871b18aa2c9c61c802f12a2248466391cf27aa072402f4b2798fa33043a5873f18ea301c60a88c323be1f6460e87c104e20c8c18c82f105de0fe460783e3164e2d1417c837d166e300263accc10e961cfc03d807718ce31448ef87d9196e1f0418c82f305e20bbc8f2827117f6402c1f18b27168a0be41be8c31166f055c59b4c5f987224845f24c558e362f665ec93668b0f161c1ee80d50fe21d2428b4c49878e03044464beb8dce1fba2cdcf230b36) (ReplayFast.packedGroup 6 0xce455981ad01b52e5619c837506fe2d1c1e6849b04b22bec58a82150e9d226e5998fb290bb205442e43d596fa2d4440a881b172e469c5ca439f89424b32081c10307aa0e7a42ed0cf172d1ac65a882cb15f60b1458a82d1172621741f18c3716fa1ac41a58b3106ae2a2c1ac8b950eba203c5cb86b31136220c49b82bd0f261884394489b9b720bf45ba80950a9e3cdc55946b196a20b445c982cb15f60b1458a885d186e2df41f1821d057a226c49b88830d6209540f9820b04122e1c5988b0b8ece0bea358c66f0cca2e545c3880f0eb22e5c3598bd516620bec75e81f301262c2c1d98ab3183e1ac2585d3590fbd226e5a882d117260b2c57d82c5162a217444d866f0cca2c2c5ca4bd5875e4ae2585c621123e2e1a44dcb5105a22e4c1658afb057a500c5ca880f172e1acc394485d86660cd41a08b31172a08243378f9290b700bc025472b9b76193e0398d0282fb05f459883490c9e0cac036872b05c208248cb8b1306111cae0be8b310c9e0cac03680508c9f05f45988349093632c41fd417d82fa126c57d8cb1066e0ff41fd82bd05ae0b941aa8b1517262e5410a8b0b1959126e1a882e107f105f61db83cd079e0f4424d8b47162a2b840d581d903b62acc545806301ea0ce404a80c102fa217442d888511360bf439580a689370f4457083cf162a0ff4031849b156606bc0048dda89370f4457083fd05c2014419483b7079e2c5457d82e51726018c24d833719160cac17b8cbb01262f547ce8b97194e193c5c34cbb9d7a501c5c38b970c9f1adc0fe449b842a0cdc15e8881110e220c43b8871126e0a6c24d86bb0df21afc5ca8233171a07dc3278b869963076c0284c9387a24fbc1fc81d305ca322a3d4c1d51e91126e3c882f7057a324c1a28cad17260b945a882d9162a0eec5c38b930d5e1d7451c880f10362e5c5be877323762d1c1bb849b07662acc0de83e9115a221417e8c1f01261ac65ba854f27e1126e3ed86b120261ea422b849b0b22402c46a847d098d32b63229316990f02fc0648c87111932ae1a882e107ed329e5988c5b1729327644388710475324e5ca8b3103ee18fc3ac834522a608ea305c3cf0752182a1ecc213042a0f6458a4c8b97262df4262900a97ab076410282e505c22e4c57d821517aa4e1a643c3c715c12f5619b832b10162e54a1790ef1f3a1db431080930e9e2e1a305c2d707ed129e19e85b9042e07dc3b382fb1102221c483890310e224ac30585db0bae2f5434184a70906480ca4086a4990b085c31a8236827f4fd409f8857113d32063b78aee98fb1e1c18b88e90a11308e72e8c271a49050609f8c2702812a6654c8c27184531e61a38c7297cb03d45f24c73a2b61e4a638c1f7032d31be19c940698d314f472e4c678136025c4ae4c6392ee25ec0fb8988822b460461381151a5d31863b381f71d39045608a8d1c98ab1e1462a4c5f812a501a62ac2191891314ea578608989f1d748be4c4b81824ea2623d31722b20372620c34907420fe2071c0e300d930ee3318450986f205440d82cb172e2e548bb8afa844f1b8c11386e8825b04b40998d029863123c20e45c18b82186c207801c8e5b0eec10a833d254905a606481688bbb40d47b88f8c8bb3176439685dc985f2ebc5d8880f16ad309e613811d1de90d9e1b383b4984f047461380750012374a614d0ed283a4e02292c48d089e4e7420e85e10bd613a429287cf0abd309e08e80811db530960c5942c977304dc08e8ef701023b7400480751ba924561178914976f2edc5dc880f16b91ede3a487390f6e498a346c52509d21a3498e4c239d5e049472d4c1f81360bf260ec1d727f1306695480b6982b0fdc7a491aa98270f34607c3cf04c1302e332804c980f00540264c058eea13d23e6c7cd0fa647da45cc8b921ba22ec2c881390f8e151434fc45f0d3d2106043851d09be49dc45988b92162210486e91f88b07160c9cc4c0184321b1c4914bff8eb24e2a5fac0ad27952f961e191a102fe2f66430889e97ab085415f823297a30b640354b71890e1f044799356968b12442df4b339666099c6b24b378e36094490682f49667402c03a808125892cbe01a844d009d11d61b6829f04c211d40884b178f46029a587d19f1bb117ee1d383fa887317eca27403f807e185421c4b0988f648042634b018d4203c23dac44f0f692bd60528a9295e30bac1de90bd1579236e06185b50b5a06ac29988da872b0f341ca83fa8aa7154ca104aef86aa1e5a575c35519952ba6558900a95bf1d6c264845c87b30f64a474abd8ec60e1417d4aa38ede50ba4c9c77127d926463b8834f061d247e3ac879291270b849ec47e19206221a0dac0c1036a4c0206fc0c309920264283914501bd1d3e3b381f7271a08da2d3c4cd16110e7e1cf92de8a331f1c95e444989b63d8217ac2f5006600c4a6442f58096013412190b2849b128c2508cf88453153c27a409d86ca099c1b2826904520024126809d08922fa204eccc103060272126cc15183e2f42114c24d04520d9402e874b0e7e0bbc6638c9717fa1bd434b82f517ca09e465691df181e09f46318c2b193a1f1c3f084e785f22cf217ac365001208a46278c96849b334457a836484530d94022c00909ce307c28c84e7008a002460a8229196e12240298021049a3104092851d04d22bd45518cc11986169c655424d982a)) (q (ReplayFast.packedGroup 6 0x31d4310847308ca401c7d74fed8c4618a44e34faf98ea3d847b8c6250c4629e27b0c3df1ec23dc27cec3591cb53dc66da86b714d13d861ef8791103236d435b8a669eb31e2c7a4c7a723ed3b265118625143931d635786210812102c764845118e92af619a8abc9dcb3e848b8888a9d7f29ac3138a36857309a4204835104aa0ca415c8ee507f131d675f8c75145d3afe3138ebe9d93500c7644f259452189c51f4ec98d5e1884204840b1e4a18a47644f258c4200544e1862527b62722781c0991ce93bde03593629dcb0a249b14ee3946a28dc3fb8a389dbb2a2c4e94edb9ca2272a765c76d0bf93b2631a8451145d3afe3128a349953102c2078617081232546518ca90c0e1be45384eb594e61ffc53b4ea194f229c4733c633138d39864f089e31016279272ec2d71b69396e239846522f21e5c3b686b89ca70c6439f87969c7738ec53a4e519372203c4e44e3b94e6203c50f4e0b942a28d44078a369bd3452c77f87a71a35374e9c3832b01e132be239847106aa32bc1fd4db59a0629ec53c880f144136a600a846b05ae01aa6d2cd5b14be29844058a5c9b0f26544c6880b131d356e6ad8a7b102e2a026adc811101a29e269bca2d146e20445194d3199f62632694c9f3101227fa68dcd1b100e20645414d258ffe279a68fcd1f100e204c5424d1f94fe1ff453d4d1b944e1ffc5114d039a0628944058a229a0720644098a8099fb206452f4cfb99f6202c409898f03b2288a67dc9951502076440c8a2499eb0d4416d4cf188ca103c20687cf2865339e00a804a971b11c45c64ce588e211ac9f3859299bb18ac31789c899af012403186eb135533463bb821097a300542358bd0998f119402f828127b132ee500897f190e0df495c89ea9963154405784f6995b299c4e1864514d1329e23283a700bd07ee00681fa993b1df427d474988e2102439c87489927253405c4c8b802a4f72643c97f14020e045124c37a25a50246374c19863e466245ec03511792a9e38386fd1fe5246648c8377070a2a9a5dcc4d109f11a4e2348692972f04d44284b958b56448a5c6c01906d11d2624987490f96498a5c3c49f22692b862ce8eb4825f2ee48c58e92825b2b84096812f026604ac6864b7d8652186c8b948f38172306477f454587662d1a1b1c4871f6a427c26d85c511e6151215ac2b50d2209841b1828a96f31a2c35c4b75a35223bc23e85a30f8215249274b518f4e1dac3ed4b478aae49b2598c09918dd2c561a882e723452bee60f81b11f5d2b86730812d19fa04e469b4ab38eda17da545c9e5101e278a096ca8b258204b46b34a8b9cc234b2449cfe10012390a42ecfe3001239122a6c05d08361de461d84f50a9a3a823f0c65127751b962a885b6819b033406485928a0b0ce43b381f70c820bfc3a78889062a036e41380da89cb1d6c3c943d981820ef44464343868608dc97a8e9885b70f3c16d83fe81ab0d5406a879887ab0ce404a87630712450a0e2c3550f3106d60dc80631bc105f617d87e1212503563b587710eda2cc45c382eb01aa0d6c0be8b51036a2bec19b81f721de18840e28655171a1e1410b83d517062c541ec809301e2321c435932a87b30cdc3a743d5866e2e5c0ea8ab3071231820e2c17d16a203543b58b97172607140ed881116f907165c981b515f61d543b88b310eda2e1c06a835b02fa2d448778621059e07dc19b876f038a327417f41c596ea024c04d80f115660cac2fd41b58ed605f45a880d5036a076c5be8b97280620445c941b5836a2acc06a817d16a20d6c17090ef28060ffc32e8b93079e0f445c686e5162a2b8435f81af05923ca20dac17d16a203540ea889282fb1db45c3877116621dac5cb833502fa2af40fb81b515f505f606a90ef0ed62e5c1ea8881120e05f457080d521de1dac5cb877116620cd43b68b870e7a07dc4098b930caa2e343c293a7042e10945789385018a2de20dac0d521de1dac0e28b9682fb035487786210ed62e5c3b88b31066a0f7c1ad876d170e1cfc3c4817d2692024c0da83d595f607163378813172506d61ec874e82fb07441ea40d58ee22cc43b78b75151602643b58b970eaa1cf40be8b5126222204444912711be071406a81b4838b06ac0e281b316fa139457040d586b22bec18f877116621dbc5ba876b172e4c4444488271102241c3b68b870e7a1ac45bc8513084a4e9c5c6850515c2035440a8b7c8a0b1dc4598876f16ea1dac5cb9311110622ac1c283390e760ef41f48813057e2e4c9688b14836b05f45a88a8b036a141457081b3172914163b88b310ede2dd43b58b972622222446f8881224e02643aa873d10ba07145be84e581aa2de426480c30a0a13942b285330b6121763b88b310ede2dd43b58b9726222224413873d0d622de406a885d16f91ac6061930081ab03548f641b58ee21dbc3b5817d03562cc45ba8a8b172e2d44988888311560e1419c86b1168e0ee40da4b958ee22cc43b78b750ed62e5c9888889104e4be2358c1ab16a2096458a83bb036b1ac41f4417d8ee22cc454583390ede2dd404c876d170e1dac5cb875506aa44143108b9518de221c4148871129605f45708c93074e0e445598b470a7a1e8c3e4869b1726500c32a8afb171a07dc995417d96622dd4545809918de222441381b516fa30dc1d3817c986f2a2c0608b3116ea02646378889104e) (q (ReplayFast.packedGroup 6 0x176438b837f120a3e44500887504b208dc14889d2a3c70b1c116840f081200543578db50eda4dbc6f4d42f0cce013a189c473081e11ac1778eff1b6a346c35b8de90f164a1211dc0f51dc108d611d83130469473e4a68326a3772894206840b1b6a28848a488110ff2287c50d8a2708523d8450c51a184d225228ccca152332199c6da514384d2450c4a4519fa33236d43338a32a333198c3308e0aa31b4634542880914c1463640a87fd14c5460640a881b1501456e85f8a81103629828a1c2cb058d26de1ef8d1b23021acc53c494988123eea366c01b0bd20842304c9c1103a20244e3930d13990b1e36682c70ed61e24304847308ca103c204840d08d60064867894d234e0c641ac89590f9a48844da85c309ea26dc4de80b906ee19d604c8e86858f182436682c7205e0ae434b840f08121034205914312924c3484e83db0cee19d497f825917aa15948ad83411036206452e90b50af226ac52880c511c6462e1148a42a2b710242068a6914f229cc50789fb103a16e419a83770ece297c2ea890510523af4049915b148a1dd42a784fca2b70264023896e929318244a48d1b22b61acc366515ba30229e28a1c6b70d99340e21490168c1325244dc86cd0d66288430491591a3518264a486cd13722f544f586b7143a1d9c3598a21058e0ae434b840f081642741ed8a1f224a4bfc2dc86bb0baa23fc483860906260c5468191591445340e2b28409081a205c50d85791432238c50b82298eea08a2366c2c7129240bc15c8697081e102c366915b1b6a1c5c33286712312382c71d8d0314460c9c50e8a2522ca4fcc3af85b9101a267c2b285d5143623fc2bc9127143210a406285089a07252481786cd22b6340c8a1918122fb2a0c3fe8a80a28709a416386cd043a40bc4a4915b1b6a1c5c204801507b64fcc15d827504e6450c46b8ff8a28735849cf8fb08d9b0b1c4a4902f05721a5c207840b1372272c76d8ef71026205484e89c71382271438b866d0cc239349f989bb138626642b285790ebe16e44df85d50852031447f91270a110b1e4a4902f058e26e4239801b0d9a098413991430d66170c4e388191391450e4e58ef71026428c4e387172685170e3c4847308ca103c23587ad2442170a163d02f08e6103c00d846b0d9a098413982c70f1219bc334915b250a1eb42e142c784e611cc00d826104de252481782b9081e10341638a23064e428c89e91312686159438b914314424b5c3ba881713d6285c50d833b216a15e44cf937314310c9e5118d1b144e0c9c51042c7a05e25248be82c71a3646045418a790ffa1acc5405181901e200c54286b314fd0b1e13984730036098413782b904d2103c20690a3227a44c49a185650e2e450c96b8775058e27e453c8a431036297498b90b50af224d44d58a51224e4a8a163c4710812206440e82c713f6297c7d88f77216a3fe417c92411cf945f613984730036098423589d322fa279c85193430e2e278437388190cba278a8bec8071006278433789e2a2f70f748925179a17e203c3fe8e4d150545965128a230fee20345138e4d1435456e23984650cde19a435c515986b2433a8a8c9d305a227828a6c0631bfd45167fc8fb107ce3caa7fcc3e307ca3c6a4a4c26908e6006c4a4835104e63fe28a1c47308ca11ac38b86e70ca61ae2883c3cd213125264a486b3220e27344a49135938e1ffc891d3fb1391441e883894904d20f4c1d483f8a20f00548f74949a05e0ae413489cb220e1c5c4a489c90fee20344e689c107a61fbc3f98e4d0f3e1ecc2b28579133226dc4df80c522460d244da837f26d24c5a891c3d323460fe40d581d906ea2f944bb4949a05e09a488389cb05721a5c32a866106aa27144e185b90ebe17544818949211e0d541ba83a7072225dc4db87a30f9214f466589bca20f272c2398465138e1ae44058ead139132a686a8ca9139543564e38351144143064068a1aa17f203c40a8a5ea12725bc4078960a05f0ae4204902ea11f11cc00d8ff997f63fe41fc4c91802a32427fcc3cd04c132a640589c8857332a435982b89ee31b4c30b4beb863a441a527c40f0816287c8c289b8857332a42058621081e2fac52782b91ee2185c36a861b045a102400d801526b53dc6204840b14e618fc3248a65187628c215cc6211952293c7b88beb14e629d43fb8a77138a38ec8b88269050a0ae43934f71881e102c7b886169f5f103c2058a65230a270a7b8c40f0816461436989c913961fdc4e64a4f8c42103c2058a4f0c360c743ce4ef793961ff44e64a4f99521acc3108beb14ea293c53b87fd220a287a527cbeb14ea32a43108269081200542358a4f143e4f9457782890e72439c77b4a4fa28e27dc3b18409081a00642058335102a0e1452d90ef283a25ac05c8a411b7202644448e7d104e0f9c3588a4f1ec315e4287463794e618dc5324ca984d210248478ca896fb11cc207846b08162df2654c62119522fac134840f002a102c53891850c360c9418e83291cb62c0c7b08a2107fe0fe43e68da518eb076c0244beb98ea3ebc7fc8f7104d210245f5908f8e1e1c347dc4e67841609525f5c62118ea3ebc7fc8cdd0c0609a45338a7914420d4435b8473081211ac53d820b0fee515c12a8a7f065208745f54ca988e611ac9a68ca899bb33747338a789ff3188472d8f9d06aa288431789b89f5f) (ReplayFast.packedGroup 6 0xfe2047c471011e32b40e284650fbe156c4a1c7750812103427d42a788d612b2120ccad08d60adc56d8355095a0fe2047ccad125e0adc2ec81c508e21194204801b002a36942af878906aa264c02f8a9719ae053ca32808f15b60cc41fc8241054e250a54bc409131a29ec4fc8389152d32b649782b708e200641f98cad07420e9c1c883a9021e328465385de977b11c43b78bbc8bbf10242ef8cd788e21194204855f025e2654408898699a330ac3e74cad925e0fcc15b847100320e841d383910752043c6508ca7131a11c42328409025e177c2af4ca1803202d405d81db15463692497c92f05c236a413389489923018c7084c7580360d547694c0f80361dcc66843a5874a438a581c01500912b6e239846b079e39c20a7c14f0e0e1bcc815414fa0521bf481f414d99ca16d20a5c14b029a053c1fd93ef079a516a562c46500bd24be15b8471081200641fe93d907420e441d4810f125e0ffc1aa83531b0e02d46538114925f11cc00d8c0e856f0adc3dc892e958303d40d68ec4925f24bc15b81c5081211c400c8ac107fa2b145c1835306924f641c883a9021e02d408a8995131e1fdc4cb8ac98db21c92562c2b715820ff41c890989583005423582df05ce01ac4a4c409002a013421f8ac5218524be2ec801523391ee6653874985ca0ff215bc5d9038a1d241aa865505ca0adc65393e517f6222c39242b7838a1d241aa82e5211e0e44239801b04c2102439282b726c51d263a481c50f721f7c1728725129232448ef8259125d252617281c50e921ee43ef840923be4d8a3dcc74905ca17640e2847308ca006c39287b905260f4c8b886d91882252402f8145155f428c130494988e6103c00d840d0516464413085ed22611ee6204846503b20a4402f93628e930b940e284090e4a1d241488ca726c51d261c883a908e6006c14985e98db209822ecc1c50bb217a43a483f30e511d262ec82650e9207142f485d90e4211c42328391129201cc03e91f11bc51d262f485d9194e07142048d2f04ca1c846a78409002a47cc56446898afe44f22f4d1050bb2329c1ba81c508e2103c204801907420e9c1c883a9021e36946c385e9012602d405d835303b64444344922505c20c7c0988d768d1336944fc8a7b14f2283453387f706763af453f888107a622641ff8b171b52458c4d545e9994e102408a83f30bbf0a449b145d98bb20b942ef45e5881e102c7b845df838a1ca42ecc1c5081217642f281c50812102c2f485df155d17a613385e48bbf17946d482d705c2071420485e90bbe29ec3e18d791c4a01d481445df88e6103c235840b0bbe29c430b86e90f4e2d443ed8773063d17a62f282d713c236a41708409002a335c71145e5838a102491283fd0bca102c00a936319223e84a3845e5838a10248ef93a3160e29ea2efcfed19ba299c3b68aee8bb317643818707204d176681d870d20510c9e4e58a3714d64cb44fe431f960632b217fc40f08160c741a8861b1d4104be0978ada826310247a18ca119462b0408b81311dda40cc1b58cf109e247da0e2c1c5205d0b1e2048015081651c215cc1d50091071613981c485270a4c15c8a630fee298215cc801101a2a12149ca8115061fec52f4291802a11ac14941c5a342102413a81c519224d520e2c1c504d20a445f583fd00ba0f3c5fd831f06420054a6841c5852211cc23282b90d7217940e2847308ca0ae435c85e50bd20a448d082c704d210346d283270d120bfc2ef832d04e60fe217fcda50bb20ff418581db05fd1a2614882c7045a09a400a832318ea0ffa2ecc47307220e9c1d08da508e21ee41e983ff0356076c0e982cf14f627e44b6898d13560f5606083d4864f11cc232829104d21024235801906420c641a9834923ee0bfc1d3828907e247fc05a81151b0d0bfe6d2847108ca00641fe919703a6042c05a805f0e9209ec69842b985224fec134829107522fac163822d0d6e4bb415c869708e61194207846b081619dc193861f0d120f3c5fd8c4106320ccc1a9922112b60bfc5368a670bab1ffc53442ff881210340fb87670bb224144808829126e0bfc04985d50d9a3c0e3ba84fc92b727e44fd87ff13fd1b365228a430ffe29222eac0990f2625ba193c2c7045a1adc976829107524684134847308ca103c204846b0032102c1e987a7213a31041fc86cd06320d4c910926d017217541618a6713f225b41938a428bab006405c840913ba273c4ad89d7064f07dc7814313933e161c50c429184e60a441898f911dfe401c8a18a251446203450d8757058e0d143c091e3143a0c9c6da82b90d2e096436a83db0db2280450f87f322ca0bb410b85b90af2267c2ea8a190786240c0628890a00f450c8d09007058d3e468a191a1058e3e44803c2c113a53e46148820f08e60c4c23286b90daa450c148820f143a0b1c15c81f30d2e176450f890510ea2534511834526551b56207840b0daa426a189c2912342450c16382b90d2e103c20586b70d66287451082c30dfe0c4c4e981f30bb223fc483892b143e42748e7429184ea46848a182c7045a11c42328409003627ac14886b70d6628741088a2103ee0b0c37f8d4313a63e4412c91f100e637c2148d14313d60b1c116847308ca006c14882110d9a1abc8038db48523450c51282c7066e468415c869708e6119420491e3143a1ae40fb8fa71f0a)))) (q (q (ReplayFast.packedGroup 6 0x36f47108ab3038a10246de8b070036500ca4c4e218036198433794989b7b07146bc8409160e1eec0478a2110221fe450d8a271a6228644a6808f1442071420485d904ee48922ecc01b0bb2466450a86730421176600d91bb0852084432e8a1e8b630a9c20481c50b622c1c1d68dbd04d617626dec409038a2c1c40787bb011e42fc6da90310f8236f48978bd105b209f47108a8b1ae6018c03889ad039a4c3a6dec1c508121eec0478db520621f04407917d217e2c1c1f3930f02ba33a485045d9881207146f48d79102a204c3dd840f08161b342ec8d1f14ba299c4fc8d3114a207dc4e390fd1b9e28cc8c28dbc9bd33e3c3e08f8c9b9f43f432e8a331b7b10a45384d798812102c80e87c1203134c6206840b1ec117660e286cd0ffa20543dd8409081a102c81887c120323e34a0185d90bba19543368c6303ee3bdc4e089c5137610a47b089be98c7103420589f313fe27dc4f684291ec227c22ecc40b081240642068a5914da176432a866d14ca28bc2148f611499176600a93da8b63176463185b1054d335e8c08a6103ae335c4b845b19502200c542918114c2023c6da801508d633c417185b107b61b6410e8e4d1a0701a415d45b1811e36d467882e31502200c542918114c2102400a846b151616c40e6806b135e0b148a645b199d2177c4d7857f0b6133c65408803150a4604530808f1b6a071466b897103ae33a45648a8b0bbe26bc1ee80c90afe069a564c2d9159133a600a846b00d201ac36c8e4c99af03645814c63854e17643748c63195b0eb477f4c638dd227f4631835904821e62648c09908523a32120c40900321dbc5238c7512e223cc1204c7586b21024206840b0f3a4e1487e865d14aa28dc6818a7498c727f40e286cd14d610244e581f71f152bae48386f3125524be3b784f48d9b103c20486cc8dd307142078409002a1ba488e876d1bd217da374c40900360064535894d13fa08441ac86e914c2332c523892f12e202e4120492fa1fa28dc3b3833503e61024206840b03ae43bc33782470cba4e1453d8ff914ea29540be84290e123eda374c81d280629ea366c76d0bfd176615384d5838a3cda153c5d9131e0a9c4a6897a854f17644c782a7011e25fc0e28409081a006417b83350d9a255c05a86e9132a1f7c3b5837509fa1f6498c89830f5a265c3b48db912fa135444046e985ee17644c782a7011e25fc0e2840f081210343dd87fd160e265c1da903122621f043b78e930132260a366c5d9131e0a9c047897f038a102400d90ef234e50bc4ca876d10262634818866f0f8208446318f8c8bb30a9c047897f038a11c4204801508d60064407881b100620644ca8987132e263498c930d216a40c43ba877700de25e40858975017617622efc1b700c6378a2ecc4650812017c9b5806319d2373c7108dbd0a3a4382153c08f12fe11c42078409081a0054235801904060a9c4c7881b100620644c38997131a1e2c98690b50f4e01740378979021625d43e791f721461ddc4be897b06ee3242153c08f12fe080c0e2840f081a1e241538987103a20244c68997056f01743e78b50854f023c4bf8203234e255c2a78983003202dc204894d12f6090604c8e90840711c42328409081a00644ca8561101e263c551894d0ede053e05a84fa811f11c423282b7125e023c0ec814f07a6090415385ab04064bfc6c342a7848224bc04781d9195a071420487df160e2652120c2b7195a24bc04781d303b20a4400c84710216053c851824107a6119402f81db08120a9c1fc8349016a177c09785ab25fd0a9e497808f03b2006423881d3021632b40a790a308e6006c16b826084830064238810b08ca017c204898d1356283407a8d1d1b9e01cc0318ed705ae27820a7c92f011e076423281db195a0adc0e284710812103400c840b04821f7c2d5854f0406143c05b86cd22d2256c3b482a7029e26344b68a5101360ce446d42a788e6005423586e91f420122120c92f011e076400c847103a6042c232805f03b632b415b81c5081209045838a7b132a2a1413d87ff016e2bac540424183b2119402f829108e611c4204846b0ac22bac071814f0dd20a8c9b140e394f229fc3fb8a7a811f0adc04782a701c631d412085d914ba29fc2ab87fb14f531d615380e3195a0adc0e284090fbe2c1c53d8a61100a2a122ecc92f011e072c238846b054e038c2c781d5195a0adc204815b1326090452e89ab12da290c4fc8a7f013215ac74a4241854e038c0e284090482053a153c2b7125e023c0ea81cb195a06ac2ec8621038a36943ef815b0aae45a466b82a714be27cc4b389a518ea28f2153c409102e27ec4b782a71489335e4d5896d14f2290c4fc8c7581820cec04c8c4681c724bc65681c516a20d5423282b7011e075423884090032038c77f8ccb0ab202e45838a7b13fa29844b88a47054f131404c8e8e81c732b49f285d9048e31d2047c92f056e0714239840908d600640478cd7029e4d3467882ef0692038c05b929d23ee0a9c3d38ccb1b490a9e0e2840919ae053c6788349054d33c60e282b70812335c0a7808f125e32b400c80b5017632841a987750fb61e9c1534cd7811e32b449782b7038a006452e8cf1016a02ec6508aa30eea1f6c3d38cd699e3023c656892f0bb2005400c834901c649ac9494cd794fe2a5e4008a78854f32b415b8adb054e) (ReplayFast.packedGroup 6 0x3c29982a7081e10342e38551148e500c68f8d3114aa132427088e110520904a17913112e228441bb8db88b8f11c42328a610ab220743b791a514f5138e27190fd1395138e07b8335038a10240fb8f8f09c63e9c336865b14f629d416686f32225138e381831314f5135607c80f7001e0a9c0e284d509c608b400a8313009916c61168c0689c71d7c40a88130812347c4fc8a5d1a620bac1c281f70aa229447c78c651f0a2af452184c90f7a0584440888710563c2c43885c707ce08d226ac0f90ebe03dc40a8813001e14cc15384090816135468f89f914ba271c698855114a2290c26484e111c220a4988896d21de373c80b44d581f21d7c07b8815001e14cc15381c5081240c43de9403136a270477b82eb0aa234c44de89bf0f0e132427088d911c220ac41485c9157903e607b800f054e023c0e2840f08120064205841901f2109c3668a6b13ea270c40988150ffa299c52c8a6d231219bc2a883131a6229948778a3f145e29344b480b91921109e2048db51db6109c535880f14d1109e33284008833103c204855503f2421c15bca59103629a20fcc40f081a1e243668a59103a202453382b714d903e607b80f914d6204c4078a6714d20c4c0fc8a2e86271024205866d08a107e611681f5802a48fa07cc22d011e071420480150d9a36d49e1804c81ef023c0e2840f081203e407b85ff267a100436687730ef618845118a251b6a27ac3fb866506764c5c51389b91276439c43892d913a503de07c800f0a660a9c047840f081210342058a1d01ee01740fa8a250aaa155c50d8a170eca07e44dc918922ee287c5118ec91002289c3c587cf062627ac98b89370e6245ac27182f91fed07e60478a1d03ea289415383b3011e0a9c00781f5144a155c50b87650aaa286c07c8533062627ac0fb8419144618fc0fc4419881203e404781f5144a0a9c007855514360c4c4f581f701ee0714239801b0ed61f6c3d6826105b20a2c7bb815f1e16020c7c44313811e07143bb8eff0fb6288c3d38801144d07d60e2840901ee40c407c800f054e023c205875f0f861ef420c8a230f021fdc4068a271436154450b842713722b2431f834513a608540fa8f85191217240fb89eb17ea25843c98935126e312456f8312884f0a9c239801b05c6109c1cd826119d2132e1ed86d91e01109e17180f9001e0a9c0e284091f620a2c674815f1c2201dc7954419811e071420480f720621f0c07c800f054e1064a0189b8883307d42048f851dfe07dc4f541f5881205840b38dbd1e16350c0388df117a201f47bb40f781f2003c153808f038a10242058a2103ea28946da869b203a3e3c07b89b903ee32b44f540f7811e03dc87f41f58aaa286c4028817144e288c1d98b5081f30a9c0fa80f90766106207cc2a7003603e40fa949906ea023c50e83ad13d61d9c26a8a230807388487f41f5811e03e450e81f312aa003c29982a7038a1024201840b03ea28943af841920621f0c3de86990d3a3fd46448c8d084e288c4068a1b0aa2285c26a8209137218fc7fe84cb143e195c50a873116fd132e37786030b7219ec2ed843f11fe402c415849d09964baa26aca1d03e6103c00d840b13d60844a009189110e287c4818625085716e42ed442783ea106407c800f08e2119400d84270ab21dbc4a691a50421109e204840b011e07d451281c520621f0c7fa80f9001e0a9c00c8551142e109c8a390ef13d6258405c8674884f006c07b94de8833023c07c8a1d144a0714204840b144236d440887f90d36286c513901d1a62286420c894d0bb1106600d933e83eb03e40078533054e023c0e285550aae286c50b81f51442201440b8a2716a2288a0fac08f143a07cc00d81f5084e288c89c8418884f1d9404781c51002289c3d385e50fb6287c3bb862513d607e6398931683eb023c50e876503e6071431081f51446200451387310f4e4c5c3ed877713d507d63108a1d0eca07cc00d91770caa084450f89930b72024c2ed88dd09c503e600782a7011e0714207840901f207d42aa87730fb6286c2fb87a7144e20144008a210cc2288a0fac08f038a289420490310f863fda07cc1f3001e14cc153808f038a0dd41d983ad073609dc1058a2513d628044dc87630f460cdc17d8883105224dc4a587c901f21ca48cc8e2116fe288a07cc08f038a10242058a21244a1c248cc91bb1f6d003e15385b1011e003c26a8a24801f023c0e284090bda003c2008a1d0bba1f04818400f881207142f68de91af22c1c047800f0d9a287407b8dbd137103de337865d0ce6288450f8a1510221fe42148a1b144e34c450c400f881207142f68de91af22c1c3dd808f12aa103c201840b144636d43fb9031144e1f0455991890ce2199450f8a15143a10a4213842b0d321a7450c8587075a0e6c5c6899f13d6280477581f903ea03dc07c800e9567023c511880d14361fdc51387bb1b6a39446de8a1d233219345598a1e9b7b07dc1d689ea956710fc04781c5081210342058603085219ec50c933d22fd17b60e28d7908122c1c3dd808f081e006c206840b1566288c6da87810fee1d5c4068a27143636f4310824b293239448cc85ed0c9a0d148988a1f1402085c2148a190af2161c848899f1da225826dec1c508121eec0478db520621f0451187f7144e40cc2f28a1f0c663b6c1228728956710240e28b07081e)) (q (ReplayFast.packedGroup 6 0x44c43e7810b00ba30f44d580f51419171e524809b13fd10ae2078409081a30b46684283801e044c047840f0812103400c8a2301f208c42a78a45054e27ec05d8383013630b46158282854f003c0478a2301f2153c5228113038a11c42078409081a00641778305021e283c1bc82a7023a25bc04b8c2d05071f3c743411d8eee0bbc2078409081a0d3495b830f0f9e0a0c61f8c2d023a2f9a153c11300320a9c05b43058eee1eb41cc87da854f0d343bb80f9022611c42048019021e283c1bc83af06163b8407a89ad048f07448a28f2b04f2045c6b042318812103460281c50fbe003c0d287ad075e065e08980190176065a0d2c1c50fbe003c08980190fb21ddc05d839d032f1024089847108ca0064087816580be04ba07cc11308e2119420480190bda297c3c587a70d3201748fb87750eee156c05d8a4513f614e407bc09b1d25003e04781c508e61194207840900361034153800f01ee03e40b28197046206942aa85570bda1e2c3d3830514be1a6402e930d0f9e47dc60782470b910c160e2808f054e003c07b80f902ca065c11881a50aaa17b43d3878b0aae18840f98533081e10341a0881b1032297451e805d0eb61f3c8a782b70e621e4a0d2c62103e6102400d8db522b640c42a883051db6084419e864d1c76085c215880f148e27f43ad824f07c60692215c9fb148a2a043b087c31d390c166da8621081e102c33291891c760c144828901105224dc21589fb157a2a02215c80f262e27f2182c305101e291c53585b90eb6176a182ca6915021d7c2154231832e059407c81f301ee023c0e2840f08120c142fb87390ee636d42e389fb150245f419a8abd0bca439c4438e3b151621c4118820b1db508c610c82bf0461171e0e2840902ca023c182840f0bee1dcc6da80f70e721d5407c81f3101e200c542820b0bca439c76d8e3b15160b2c3198ab4860b065c0b280f901ee003c153808f038a006c10885c7060a206440d840f08164614204855507660adc52e8a5b05c6189433c8ffc8b8f065c07c801b0422059407b800f054e11cc23284090b8e15542ab83b30bda297c3d3869921ce0b8c2e4d14525e62aba2e3c0f9032e006c1088165011e0714182cdb505c61ca20cbc16501f203dc00782a7011e0714204801b076236d481885c91db6065c182880f0f8645f42f28e3b0b8e526453486291ff9171e207840928790c160b281c5054e003c07b83b10b9203e420483ad19ae098c8a241978b9203dc0b281c5054e003c1d8808f1b6a03e42048197060a171c66b914504f22f444a445c788120a9c07b8165011e071400783b11b6a456c07c85c9032e0c1439c8edb2062203c3e1917d21ce33a41658a8b1c223ec4031871b0b8d172610480f8832f0a9c07c820f032d171e8bc89ac832f006c00a9499237249aa0b2c0f9038a006c0b2819709c3537c120c40f08121db433085f6832f065c07b800f054e0714120855516a2100e2ec881d100e298a120c16501f207cc07b82a7038a103c204801b0816253410886e90eda452440985f714e227e44e38621042e0cd41c287631d3905964a6940301ee08b42e48d1f223a03e40f9800f0a660a9c3748813102a05920cbc0f70b8e065c12094031a3d065e07b82a70b8e03e44a686e910260dd40f981c5081e102400d840b29321db48a485f7285e1884710896d13f2271c538833f0ec6065a120c0f9054e100c88e80f7054e171c07c894d0dd2205440981f3001e14cc0b2c9f914ba299c3b38abd0aa234c44448a4314a2237c26484e081f3003c15380f904823bfc0b28990876315541d88640848303e407b800f054e07141d682410aaa19063bb91570bd9090604780f701f2003c1538bf5160610246da93b502b60b8c8a240f981ee003c153808f038a103c204840d01f2171412086411b6a456c81885510efe1d2c54089fb22fa1f0c8988ce911b23e140fb84cb1db52366204816102ce132c72881f71e16350c0388df0899711cc00d84ca8e97090407c85c50c820a9c00780f722b615443bf808f1b6a11cc207801b081a203c4018a85226233c467484cb85c6132c1304641848203dc00782a70aaa190434ec69919fa297234cc81d103629e2320c0f704820a9c00785550bda1e2c2ab80f9038a103c204840d00ba1f3c320881b13f61a640fb84e305c60a2c0af91448d3317b423284091f0a0f941bb8f0b141e4bcc851464180ba17b43c587a723ee1d5498689f314be276c32089c103ee18fc15f8ab48c834c344ed805d0f161e9c8fb8755038a103c205918914b60864320467987c63f0233ac3d704c11906207840b2312296c31283350f2624d4483931f0d760b8c39245ed8bda298c4018a5e8bdb206c4048a8289c7270440d89c8848303dc00782a7038a09042aa876b09c6171c5a885c9234a17764e0880913991726153800f0aaa03dc8ac85c88bb329fc4048a5c8b93271c40e89c08b8f1e24007840f081a1f3c18c90ce89c709043b582a7001e155407c80f7038a138c3a583b30fb5138e3b58789081e102420687cf23ee2d443d68d2903ee3e141bb8a0709ab2024509424181f2171407b808f09aa27f419a876709c628dc12089cb064e07dc32085c70caa29d410b85b90bb62414414887505f60f8c11945c78812102c4e581f70b8a103c68f8a7b0cf20b3484e82e91eed09063b380f7066a) (q (ReplayFast.packedGroup 6 0x15843b784fa82531f040078387038a102490f864102523cfc13e83e7225d04760078113022a006405a808f08ca10244b889fd037602541c18e871cc60ed489e852d20aa176a08bc11714f6207453041179026205452e4115929a03e60078113011e071423884090032045408e810f025e08ec08b8a0f05da0ee41bc80f91b6a456c54090310bca0d343e08e3b0f0a04c4141809319d206f409f80f5135a0f74726857f26ba06a436c9093017e3b7419f8219058a42ea098ca0f06f2044c20483b51fed03e611d800f023a045c5078379025e00640898471021e102407c81a5216a26b407a8c3d1eb2090c3bb8196822f08ec0978131022e059417787771eb104c611d880f025e04540478409081636d42f28e3b026218943188a6b1876382a098c23b001e04745088379022a023c6da915b069a0174097878b0032044c238810f08123bb46bb8ffd01ea04c461383b5135e074474b83dd19d20c042659246847704bc00c800f022611c408e810f022a023c0e2840f0812102c5118a010f020bb41238db5144a321c81885e50eae1ef43e0880d1c76286c11d899f22ca0f742c3857f0d761b6450c87f11dba1ce410c85f7143a3b242dc8923203640dc484850308b9091e0478a23025e04540e286e91eb21dcc3bb8a1d0e9618fc3128a4e822f04bc00781130812006408b80bb0eea32647ac412f8032003c0898471023a043c0478409054e288c51387f7144a0d34123842b0efe04ba215c08f054e091c4f58a23144e1fdc51285e9001e044c00c854f01761722123c08f054e0d345118a270fee289408b8246869b0d3400742a7811e346c007811d022a102423682a71006284c53f837900ba10ac7fb840f081210343e7937f0f1a328c536862514ed10ae215877f02c910ae00c800f022611c408e810f08120d3408b812e854f11b404785e91a36003c08e8a0f14f20de402e81a504860ebc0cbc409081a30140cb4243801e044c2078409081a0064153854f0f9e27ec05d8a45013630b20d2c00f0226071420480190fbe0a9c2a789fb0176291404d8e86823b003c089808f038a102400c811d0bd2090c23687ad060a4b9c05d8165148a27ec04d8383034a10ac7434243811e04742f4800f0226071400c8a23144e1fdc51287ad060a4b9c4f580bb0b92090a2f4c5ed24350476047840f081a44c408e85e922b6288c8608a248bd3003c08981c508e211943ba855b04870e743ef411d801e044c39890a3073a003c08987312146099408a808f038a1ca46da4115801e044c0478409002a047408a8a23144a1fdc4068a2714361cc412183d70f66428c34487ef04ca345ca5d93628487003c089808f022a04745128a23101a286c3fb8a270e6207142048db520621f043de87c308e6006c11d899f0bd2459211dca01022611c42328409081a03d40538ee11dd6227c1da856110ae05040d6892512c10456007811308ca017c0078113023a456c23687310f16023c6da805d081e1024206801504760f5c3d990a322621a243f790e704ca4c2468b8a8b022a3b6c15f938e822b102400a80191d86090c06b92832166045211dc8dd023a003c089808f076a08ea46ec00f022604748ad846d0e62023c6da81c5159211b414187d5213108ee0078113023a456c2368731011e36d420480150476393438d914503a24f5211dc40911ba203c507823b135923762048a11047626ba3eac40f081a428c18391308e6311c400c810f0d12042a236d17d101e200c5424283822611c42328409081a04bc107cc9d0ac10476310800f02260714238840900320a0c3a582ef0eee0c140878f59022e083c40185ed069a04bc08e854f12e6292404b8e90869b044c562420f85de1ddc7ac808f038a289c4008a1b17aa0ebc4dc87df06220d14299854f03e6083c50b8a1d09ca1d6c3984247811e0bbc3bb8f59144e200450d8019001e044c23881c5060a043c204840d081604bc08a811d0a9e16ac4b08a170a1e0d1c3ad809711b6286208bc1c5060a003c047811702330ebc3ef411785de1ddc7ac8019022611c40878247144e28044008a1b0a9e02dc1d78a1b0226119402f8409022e03a42368d2f0232347208bc4091dc2358407a8117133e0744795424785de1ddc7ac8019022611c40878409100617b4509854f06f202dc1a683af1dc208ec185824713611d2e0078113011e00643a580bb0eea1dfc2a787d5103620642f68a5d11b31e2c3d3805d23ed1f562048a1b1002326464d8f49144d1dfe0078113003202ec3b3c7750812103427a474b801e023c0e28409081a05944f5833b0eba17243ef8375262e24dc4418c1f1e06285a2e4c1c5011e003c37485c9144e200450d854f142e026c2048e908dd3102402e8ca5144219e6384809c8b931e9c3c5811308e211942078409081a00643e791f70eea285c2ad809b216a3a1c085837d214628020b2c409081a200c40c81650eea13ea0b2c5c902c91906007811308e200642ed810f0a5a44f20b2c00f022611942048165038a1f7c007811308e2006499745db8812044c23281648b93003c089847108ca10242ad85c90bb63a1c1f2838306f2398c4ff89e90b5644f22edc11308e2102400c85c7216a042c85185d9047627a404d8a0484770de411d45d99336026c4d145c988e21194089855b081e102420680190faa10ac2e3878b216a) (ReplayFast.packedGroup 6 0x5423586d9034f3b7403785de82530dec3d182ed07be203c8ad846d026202c44d683bd1b6a0cfc0d980c10252223c0d2c1a10da61b6471d82191db906861098db5081e102c30f8e3b0432085c76e8edb07b64fcc16e8565057601840c08bd906bd04c66da840f08161e143c38e3b14a61b4c30f857906521fca094c80f016226b41bd83bd113a44b2058c46d22b60f7c6da880f08160f740e691790d1215fc2c393070db2283c5298e3b174e3b7458882ed06f60864058896f067e030c447889d27ea03cc06dcce9034102c61ef8db522b611b42bf83dd019233a40d3408f901e0f7c00c8113070e023c04981291b6a456c2368731016202d44b7929d016e1f540dd8a0f077204c44d683dd0afe4c1c06d41318812103407a813f0a6613d2058c1130252456c236873107be36d40498387101e102c09789ad036206941de80b1289a27ec0988a5305d60cd4a038a0f0f0e031444088830f6644f444688591156439c2b2818107d20a3c76e41a58362024c1c38113003202ec52287d50a7a283c1dc80f5027d04a6089801902522a8c4a680ba8253044c00c917481b738ec09487850226456c236873107be36d40498387101e103c206853309e244c450782ed077204c4058896f067e06ec09f80f5135a45e442986d914a63b74061821901b60c5a098c093070e044c00c89fb016a0cd4a03888111322c5c4d6812f87ba07447a241298f0a11b48ad83df1b6a203c204840d09ea43dc3be930921ce27ec5298edd05d60cd4a0383bb0432220444680c5135a03de1ee90a6811f044c40783df001e11c423284090816023c09780f70ac22914107853d1d3e3adc22184511c1503de40780f7025206944fd41298226456c236873107be36d41c3880f081e1024206840b05d60cd4a0388810462424ca268a5309f61e1c39c877921ce29a476e83bb02523b6c8c483571c7604c410c888c84630e1c19a94071112209c407915b08da102420681bb09f64c24a058a52841f044c8ad846d0e620f7c6da8387101e003c23884650ac2291429e8e89158a343408d820f1cf20a1475c81831d0a01cc6748dc4841f34341ef8db5101e083c75c871d1549083e0f9846d07be36d400784090d2e060c2e98e8514d2109c15f933d21ce3b72097c08f0226204c00d812f01ee253410782310506199c336867314ce084452189f9138e07dc29e8e788507044c09780f708ca0a0c514853d00be3432141c813002a090c026427d801e045c51e8661048f104c52c4243801e4474337823b94ce104c5214231841e023c4a68113025e03dc1c3800f0816322c11d82311d6e3a2c68887c10512411a118c443088e3a6a107c08f129a044c09780f71026003c205820f04623a7c75b8443191608ee1c38815145a27b45148a3921de0cd4a038d3112c6222451581bb104e1ac2118c113001e102c62b853d024a290c52483130e6228a472b84431cbd083e0478113025e03dc409840b041e315c29e81251486292432a866d0e6234c45208a291cae10a451d420f822604bc757408f811e2534089846522b611b439881a500be2a620e2c77d09f90696089847108ca1024206820e811f0e1c089880f07be003c2388465081e1024206840b011e14cc2af8561025e36d423689fb0e620bac19a8763012a424ca268a5309f61e1c39c877921ce29a476e83bb02523b6c8c483571c760864098888d112e22044a2890f157a174c2e887c912461e8c35d92c9141d04c605f80c501e207444d6412987761e1c19a82eb03ee085415f8abd1102220c44688ab017e03141f489ad03560f74582408f870e044c40a88130036102c047812901ee03e408a835b027a1cc46988313285e43bc098876d28063b4c32a853d024228ec51f89ef145226f452081f708523b3a09ec9f3013628f2098c11508160c4ca1790ef0eaa1db4a0186210caa04c404d8c63209504c651f89ef137a290419a8c708253203c20489fb013613dc522411598ce27bc04a896481f3290c04d89f881ef102427b408f881204f2007c409038a003c08980f901ee04540948131025e40c40478a850f823a4c09ec4f70b8d023e0e280f901ee04c40478d1f048210240078113025204bc08a847100321ff41df89fd14d60cd41c181a512e206ec04a8e631d7a222444188571156176c1f480f3021606148c1813c834b071407c80f70262023c68f824114d604544fe8129001e102400d835b1546291c63a8ed301363bdc0fb8e74811f003c08980f9026204a40978115011e07142048a2513d640c43e08e93012a026c4b08aa3142d065e8c68a27144a1fec50d41658806289c4028a20826308c407c876b02521e24007811308e211942078409081a0064664805f063247dc3e787ad021e04c46138d61023e3472098ce871caa048c6824129822a03e400781130032047207bc11501f2003c089801901ee047605d8aa3016903de0478129023a27ac51280f9001e044c0e2840f081210340978b07076a44c43b78a170a7a03da094c0f9001e044c0e2847108ca1dac3d38f590fb20c64664411d81f2003c08981c508e211942048019022a04745518561017604a40078113022a006407c811d154602ec23284710ac210244fe8a4701363a4c29c8a610e62176a08ec11d001e044c07c8115003202d409781c5081204a60949030825f11c42328409081a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a47ca4285802a500c027427d945a053c51442058ff6065c1aa8783001e10342058413145a441431086550cde28c44dd8217129a27b4175833703ee0814515851327ce1d3405f896313423a641e590bc840b07dc19b82170ff6003c2098a2d0ebe1e842648285105221d413e82fb0466258c1ba82bd04090a162dc8783121e1cd460082eb05da27544f68a0305be0e3c5fd427d9052213459886b106ea06ac3a441978fca023c0078a25032e1fe40a78a21142e045e0d88313143a03ce2098a14811f003c1ef808f0fca1ff40cb846d1a3e0c4c0a781b1146e291c2098a6a811f0f7c0478a8501e636d4540811714d609f431086250bca38ea13ec08f150a03cc1ef8a810682045c535875904fa08c448389350f2509f60478a8501e6456c1ef8a810682045c535827d1c1634c452a87590f02393496589af14220ef417680c50506225c9c942839b6a103c20582130406187c76d8e3b0ce2086439382dd1db909f6540840d081618f40d38935127e241c89382311c9a26bc9658a1104fa3d8452a427d8f0203149d48243881e102c109861f1c7608642148edd0a1215949f942319b6a1aec36c86d31dba38ec10c8922834f18f448f411787be03cc0478a8522b62a041a08117034e301a101cdb5042e085471d86d51db9069e6da840f081619948c48e3b034e086476e86d905ba1abc39041a79502382c6da840f0816462471d8665034e18c40ddc40b27ce080a0d3ca811c1636d4207840b231238ec31886650f0225c40d38a4709ca24fc0dd82038d5229520ddc40b0af2161c89e89af189628420d3c665081e10243579110822f03cc1ef8db50812102c61d40f3811e2a14207840d081603cc88e876d229206c44e5913114ea045c53d833d059a085c50887850c5e34c4a1782ed077229544b880c3254903ce047800f14d603cc08b8a7b029e291c3b28413146e322c87e86210cb6272c4a68a75067a0b3410b89fd0b7207dc11992f115d621aa0a7c409081a0064551876f1996069c1a7814e81e7023c54281b314ea29ac007840f081a06ec337866d139628dc2098a470ede44c40798a108377023c54281b314ea451c0dd8a3721fa27f4535801b1396084417941bba28e29ac007801b087e104c523876f234a084419341b38caa1792094c66d283903ce5518971067e03cc4a689fc81e718a410b837718c102b63b781bb228d023e207840b102a023c05680f30366261c8c68117213a439c0d88a5b0e721ecc52c91a5140e2704094837b067a085c314866d145a09f463089f303770d3c059830d1c420c3a0d9c0f3011e02b400781b30376080c18986d5041e34c41ed86d921ce39343f987390f3e1ecc2b2942f234a08c409883bd050626f452089651476090c50242838826270c5328969149a2824121c33d042e030c21482ed18f908c64dd8a29145e258c5158a0314620cf410b876101861e1c26482ed07724162101c1bb1026003c207840b1a3e290c533823b1a6242743b08a3314a229c487e878709923fb42dc89c7129a27e417581f7157a2204443882b12061ef42eb41bb90260f7c207840d081644743b69149285e06c468f8a43138e25b45388d3122621d8419e8785042e294450684c901860bb41dc837b111a0c5c44088e91b72141c4fc8429233e451a079c08f015a204c00780f3040606cc11881bb1a3e0c4c0d8820e8377204c007847308d6102c69886891c9a03dc39c879f285e090c0dd914903621b9a121c46b19160c4c32d868e83771aec0dd8a33137628a45178a2b14061b4c3b084c905da399451841bb84761b4c121841313ba270c5328969149a282415f87850c6a06ea121c9d7137a29044b28f251476281415f87850377030c0dd4231801e447487e820f01ee1ce48d290f3048628ca107ca3914da104c5244203902a102c8c6811713b6161c5259403022e46344e08129067a085415f86210caa19843368a5b14b228b421493a5121e21d411c40f3811e02b440a80f3231a045c4ed89a5280627041018129825206c452c4203857e045c8c6840f081a188432a866d14b628b43c2827d15461dbc4b391310182281c0ddc2ed0e5904a62e289c10036451c2f2821113e60bcc52d40f3811e03cc09441b3881210343b781a7040613d2094c0ad1026103c206898d1a3e27844d581a71a620eec5218a510f0e03140948a67223a1db44e3942f22620cf410a82bf12da28340d982ed06f60f6445441299026003c2098a3321fa271c4a6833d042a27e40fb8af081e7023c056800f0812006c206801500320c4c0798203130206c44858413125e260a079c08f015a0c4c079812883631abc12041a7881210342a8892e82530054094804d002a11ac037800f223a0d6466581310bbe05fe4ee841313ad04c64d38413134504a600a846b00de27542ef89a081e7023c0568313002a3dca058c86110f902b640783df002a11ac4c78db522b611b405889ad077a02b450787b3227a0f5c87385650af21fbc76e806f14a61aec36980c51c7608641cd920701e6177c0d5817f10be0b1414b40ad81620f7c40787a306f604a48498131067a0cd476d89fb015a526a098c1b122b60bb41ef846d026226b41de8db5002a11ac0d383db27e615e452980c505b20d7c44e888f0426340a0d3d15b03ae26b41ef801508d6069a0d8d15b03ae26b423683df1b6a) (ReplayFast.packedGroup 6 0x3341028a07141a284c0e981db07a626744af834704fa274415386d3141631044f482eb0712025462a888118dd0a9e0ed8015280909f61e9829103b6005436c82bb043a0122102c019022611c4087846500be0374406847300361034235840b070209841e78c41040a0a4c6d289f30db2068ca5e81df270a14aa102c3810226037440581ab019a1024206801903a6076c05a8205054e03d458b827d113a227c4b6895d110a215c873833b280e050439c81150a6613f2153c1d3022611944d586d9297a415454c427d87021e8c204840d01ea2c5c060889f17ca215c2b28141297a443c299853d0db21ce427e8a42840b0e044ff89b112e602541e18c3683470cec0d5840b039e161c4b38a4b0186313a0cbc0f500c6337c6138db281bb03340478a2315060f4c06e8c41011e288c06e834905de033454183d30f16065c0ec81d51b4a0b9c9234197811e288c1f980cd1506263c1728da503a60a4439889ad2146283c07a83811b9a018c72e8e6081bb023c51189fb0ec603741f98197131e2b141c482e5131e27ec0668a83011e288c0d58da51942074c0ed8731135a25bc851827b06720254507853301ea3b020cbc1d9027f0b946d240dd93f6023c51180cd15060f4c00a827d1b4a03741ba917123de0fe206ec08f1446033454189fb04fa369400a80dd027e25bc6378095131e0e9c8b88048827f297c0478a23019a2a0c1e981ab08e2119400c8353039e07541fc89ad0216263c2af805f0a760e4450783c301ea308c049813e81bb023c51180cd15060f4c440889901ba25bc1a981cf03aa0fe44d6898f162e0e4450740dd819a2a0c20580dd0182030c4d6858714a50376444882713f60ce40d580e0819b023c3f281970526081407180cd0fee288c06e89fb034609f60d581d303b607644d6896f07aa263a0d1c2e503460e441fe41a38fee27ec3d0878308e611c400d8019141e0f1417283fd074e263c08781a313920d445c18260834730641bf876305d6102c19b827d13c608540d183ff07a226b405380f5113a3b14442888f035a307c062896f148a513452941a385d60c6c1a9896f012a501c4408c490346223213ec33706fe0bac1e786d5170629cc1a9821712de0254a0388811132223405381a3818626b4529857b034503760cb808f019a1fdc51187e5040a038c149847300360d2406e8b8304c2069e1a483cd071e0fea06ec3490fee06ac0e981db03b226b44b7898f0182037450783cd071e0b941fc40dd8f421034205838117ca15942b7850f14a503360cb87e50526023c23884650032289454081a704fa291c0668971068e0a9c0d581d303b2017c4d7810b0ac2265405b80c1012e09ec06e8375071e211450888990f4a029a153c1970fca08140718293011e28940d382a707460b948cb42a7832e1f94149827d08e211945fb40cd88e211ac0ed806d019a16d213ec1a704fa0a3c0dd8ce6852f11cc238832d079a2e2213ec7e5032e069c0dd820501c600549ea41bb8812103449241a7832e2a040478a250fca08140718293081e102c4fe833b0eba09f41a882e7231229d40dd86210cca19c45358ee3034e24d449b8907110630044f283cf1f420b6c548837503b225c417e8095132906ee0cb87e5040a038c207840b04fa462453a8a81002a0a3c0dd427d84fa0b1a147c409296509f64e58197150227f43ae833b011e28943f2820501c6188413e8a6b03ee0a3c32b8a750b724cac435886d120e2404600892b0bae279435d869705be1c92147c9cb14d61884540833b1dc619ec0d386d51276279443892d884fb09f45238197011e28943f2820501c60a4c2398409081a11ac00c840b0c9a198c3bc8a751dc613ec27a8551016a0d4c0ed944d170629544f286ed051d09f60cb8a810fca0814071800f081e102400a840b04fa462414b8c3b00990a5e207840b2312272c4fe801b14d60844209863f03ee28dc32b8fa684fb065c3f2820501c6003c204840b14ea09f414b8a6b082628dc3388450852f065c54087e5040a038c2048015081630ec33281bb9dc618c40dd804a84fb29d44fe81970fca081407184090816272c13e8c3b1dc6065c540875d16fe24dc441893b10e2085c319833b011e28943f2820501c60a4c2328c8522aa07cc15e86af052e0bf41ba828b232e017a14bc08f144a026c04c899512e2075c9ec427d94ea272c540863313fa1d7419d8a6b03ee454c99542058ffe1fe45404197801e006c0cb820504fa053c153894d057e27f43b491051d5a18845358413052e28da15fc20504fa053c15387610ff2065c007801b220a3ab4310823b14660a5e87e865b04220a5a153ca470ff2290a14bc7e508d611cc371829714d629ec4fe89cb14ea07dc35e8faa852f1e0c3fc87a113f2299c4e38a7105d60cdc0fb85b9042e0a5c9f38a51099220ac44088ff05f61f0c2eb429793f20d0c4b6427d84fa1fe43fd8a5c84fb29ec4028a60840b065c8d681b1040a29ac0cb8355001e28dc2098ccb148d08160d8819706aa1f94239846b08161fec1028a59062628bc13e81db21de2e0c9f3865513ba1bb45268a65051f1b1c214905284fb0c4c00a91050cde013a102c197235a1fec0cb8355040a09f41478ccb14790a3e0cb83550fca006c205814f129a27bc14281db21de2e0ca0193e71da6195444589d7137a28ec52086c703ee)) (q (ReplayFast.packedGroup 6 0x2dfc49d887101ae25841d691b881af36d43328edb0406023c51183450c421e042048ed1046e267c0f991650e2e4cf205fc413142d02b6047847108ca06ac05f80d701c2286c4088a21034202b42af894d022902b604780d7017e038450d8811144206c450e800f01c6451c056866d01e6285a071c08f017e035c0708a1b102228840d081ab13d6038c08a41a183622874007835b1546285c2098a150cda1e7208ac9eb1022288400c8961022a285c05c811d8a6e0264757411583622874204840d0ede04a427e91a5142a024c28289b881c7023c06b80bf01c2286c4088a21036228743af80cd144e06cc50f847108ca15640b0814915461dbc09490a312c2469450a8a01067226e431a837f18e10386066808f01ae289c05f814f1a62285c50c876101c2075c4b080e30b5625344f583390132236a071c1d7029e0064649814f142e075c4b08761035625344f583390d6202644238eaf11061f146dc40e181ae023c05f814f142e003c2388465002a11ac00c897f0ac214f4070894d285e07444f580bb0eda01a402f809b143a3714686841300e648bc74240e192fe285c00c8961016e025c75740d7817e0334238846500320d54070814f03b2076c1488561016e038c1f981152106035a08ac46500be053c2388561019a2534524899713fe14f404d81a281af0fcc1f5837503b200640a781db03a60a441aa8789002a34c406b833104260e4408e894d022904760d5894d133a257c4f483d512f9045600c80b708e2042c08a899b12ba25ec4f780f5012e31a208ac2ed003202dc232805f034204540d1853d12ca268c51d8339018231bc1e1811c8347433468641a185da260c4ba8957130a0f0c19c80c1166204763c390bc81c7076400c81db016e119402f847103a6042c3c4801504f6265c1e993e51a620af406b809d24f9038605f80cd08e21034235840b01c20cac19183d307a20f3414b83eb14c6284c4d8858f0ee2145c4ff8a5706fe15a2070c0bf06aa420c07080bf06aa0fe400c80e3074e310408e8ca7074e02fc5de8019072211c408781b1027e0384007801b002a06840d1890b1306104c8d688fc8347102c29d8c23235a2a9461381151b1a36040e784410bb203d450141a1977a06c40078a59147a104c8d68a2c827f11c423281610abd038e07080bf06aa0fe4238846507220e9c620855f19422ef40d081a301c60064238810f14ba27e4506813f1319068e3c48015039e4f84339804883430d540078aef1cb61db40d08811131a03e45338c571d6e173475c41a194ba261c09e8a5918ae1a6c75c413f9486457c4d540e39022261c09e8c571d4a1c4c74240e188e60b5c64780cd05ca03741f98471002a0064851913d0312042c17082b881bb29fc4088a62817f03740d080bf01c204fc40581db05ca25b2070c1a1017e0af404e80dd1016038409f80e3034a068c06089aa81c7006400a80d907da0fd410982e501c61e2c1988d3101ad069606e8347034202fc1f9880b0f0203840d18da501c626ac0ec87312146361c50680f505da1e8c1c083c31049068e0d082e5017d038606c801503a636941738048817f068406e880d0f020334047840f081200546da8a271436068c4b0834701c2280417681a522ca07341ee857f01ee1aec36c86d30e361c648eb873103521ce476e8e3b0bee02fc1e08219143a2244486931e834b023c06e880d1436068c4b080e1140236d40d081ab133e0694101820585c626e20d2c3c301820bb41a38781062e209c0d240e1819a023c5138db503561ecc89e92cb0d12439c2b285790da6267c76e8a191c7603041e3821901c1068e06e880d011e286c0668a27034206ac0e881d70e62050413290a28343037440681ab019a023c0d18db5144e286c0d087b3227a4b2c34490e70aca15e435d86d3133e3b7450c8e3b078e031410c80630302217c43d829c81c31e041a380e1108a449c399888c83430374406808f0346286c0668a271b6a1e040d5840b14020bb40d091650b0e074436c86d31432258476e8e3b01860d1c1e0821924960c5a0d0c08f0346280417680dd101a286c6da8781035600544cf83c30282075c4b08347018206841bf89eb034a21144468213040626e41a5820922cd06961a380e0834303041a387a30f02068442280e0834303041e182ed019a023c5138db5111a068436c86d31dba315471d4141803211c4088808f133e28043d1840912fe321c05380f5113a227c4428857028214cc29e8a17034a25840dd89eb09ee0cec0499406834b0f0c17680cd011e289c6da80c1034a2be20d1c0dd101a005423581a3040a09f41498da5130e0f4c0e5806921321b6415d83a717d509f63c080cd0812074c0ec81db12ea265c6c3897d12ae0f0c153827d05da0d1c06086bb0da625e44c580630432312c881890f05824c7c4bb89890cca1abc1058400840b03342388019059a08140e981d90216265c1c890a2840b1e041498da513e6261c3d992cb05d60cec0ea81cb0726439c3698967134a3b944ed8a5b0182270403183c704320b0414a41a381ba20340668113040a0f3416682dd052627cc1c481a30722483a16ec78103a6076c12c82be859b0f341a4838f07f10afe089801908e2042c1e6839118820fe424d90a3066627344ff89b112e6279c10a82c105d6030403183c70529081606e880d1016) (q (ReplayFast.packedGroup 6 0x10fc05380ad001e0fbc59987c31b52099c13480de81bb202c05380cd016603541e980ad07fa0ffc1ba833306a60d244b689f901ba4c5c49b93d91106317c6c340dd8c420bfa06dc0a7019a02cc06a83d3015a037473080e307fe0c741a880db081e102c3108cdd0c3629ca079c265270d038e134826700de10fc007801501ba11ac0358ec70166398453c80cd01aa029c239840f0816038c31087030df233dc6d880630dce26b430d857f065e4b3a071c06f087e003c00a80dd08d601ac76380b314f202b4239840901be1f0c379869b0e0e29a46ca86e70ca2100413b8d6881bb029c16b80dc81bf48bc6c940dd8166029c06680d507a602b41ff834913f6102c207909d14e6023c1a88ca9042e0d4c4b78cdd06660ff41ba8a7927b2263c04a8c6f110e21c4167823880df02cc05380ad019a005403780d507a603741ff835106a6013a06dc0b3014e033406a83d3015a0ffc1a489fb06a625bc047835119520ccc1fe837514f20b0c10a823910da4f6444180db131d037605980dd014e16c417089c881bb01bc05380ad019a02cc06a83d3011e1d5c4058a3301ba0af406f826507f5037e207840b21aa4c8c10a82171cc2427453840dd9016029c06680b301aa0f4c056808f07fa0ffc1ba8353069243544b689f90c924c5c49b83a71106361c06dc09518dd0356541880b14fd01be05380ad019a11c4206801508d600642058c0706a20b9c58a82db18320ffc1e883cd136201bc088945d02f502ce05380ad019a003c00a80b3029e03540d8831301b6083a06ac0b3029e029c1aa8789015a0334007840f0816035465783fb06460ca41e983cd15b647dc4a689ff1426187c3aa876d06fe083c87e80dc81ab029c1aa80ad019a0dd406a8c8b21fa196c333894d0f321d5406e82652345037653f89cd14ee29b44ff869b066e07dc0be40d58166053c05380cd001e0354756820e81ab02b405383552346301c00a804b04a243ba059c0a701aa02b41aa80cd016603741e980df0bf62ef206fc0b3015a029c06680dd06aa0f4c1fd80d515460e8400c85fb0169035605980d51a6e02b40538355019a03748d183d307f609fc06f82770d99037e007823b1022091c51e40d5815a029c1aa80cd016603748d182bd013a0f4c3c4847308e21034235840b01aa44149c287990cb61ce488787ef0b161b9c06482aa81ab029c1aa8ccb015a033405980dd07a60fec06a83a113e620444fc40d585ee02b40538355019a02cc06e91a307a60fec13f847108ca00642ac80b901aa28f44b38a5d0132037c62b85fb130d037e75c869b0e0629643338eb681ab0bdc00c80b91022290c08e896c8167029c05680cd0166037c8d680d481bf005458a91ad0099036e58a804c816710fc0538355015a06c4066800f01662a8c10782e5234502ce21f8284814f0334047800f081e103451380a713d602cc06d8a1b102228840d881b30342287450f89610672037c2098627142e1dbc89891a5140226e41bf80e1842e318206fc08f0166036c50d8811144206844b080a708e2119450a81290ab2070c08a40db8166023c05389eb0ec6035c51080db142a322c87e86670c42196c4dc8a1d143e0cdc0fb82170d3616e497886ff250d036e04780d7019a289c6988a19029e285c0078413143a44743b691bb137250bc19b80df12c1035e0a78a17022e003a059c08f015a288c4068a1b0b6a023c511880d1436029c4f5833b0ec60bac0668a27015a15942bc857f1432267c06280db14021e8c1bf80b301ae25840708e0b01c6244c3728a1681c736d40478a2306761e040668a270f16003c238840d11ca23ac4748883275224f4a008db905064c5c2e88a170a9a2872070c08f14460bac19d80db140203143c080e111d623a49d4893d04064c5c3108631149d03860478a23018a1e046da80cd144e003c28484290886287c76886d30485036e062808f14461e046da80cd144e103c20687b322624b2c87386bb0da63b7471d83c70432224418b890d11d24c7c4898a1d0ef2285a06bc08f019a289c511880d143615e450c857f133e03142b280a713d60cec3c08db505d610240598cb1142e244c47188e511d6188456f93a90bca181471d40b386ba023c4cf8a2301c625fa053c0cd011e289c3c5840f081a0bbc4a68a230eae203450d80b312fe035c8fb91310f3e280464380e11432036c2b2857f133e050405380c5035a22744b088e70376244c50b40db811e033451380ad129a288c3ab880d143602cc3988db501e6036c4cf40f3881a103c066808f144e035c898894d14461d5c4068a1b016625fc0b980e3835e0502070c40d081e03340478a2701ae44c44a68a230eae203450d80b312fe102c2bc85872122267c0a081ad12c1035e04780ad129a288c3ab880d143602cc23884650efa2fda059c08f019a289c204840b0166285c06b8e0b1a62286407087390ef603dc50e899f018a11440478a231b6a033451386210ce23b6c1a2879311c624d42b2890704621fb2070ca231c1634c450c87811b6a0bbc3c5840f081a47dc898879f14020bb41478621233219c432b8a1d1db638ec2dc834515be2b4a06bc08f0166285c007840f087e104c06b8a1d0ef61d141068c068167102420680b30aa2071206bc08f144636d417780cd144e1e2c007840f081a104c50e877b0cca47dc8988edb1402) (ReplayFast.packedGroup 6 0x1a403e81c485270054025840b097642cc14892e0848f11ac1e78473269a102464b8409002a012c25d827726c5070e0b480cd14f6032c10e80ad08e611942078409002a11ac20582930dc6186c0e18653146e1ae453584c3048e42dc7bd4293815a033453d8293146e130c7e8429381960274066846b08e605a49a6828f0ce606761ed8da51a6206720e1c40f0816070a0cec21d002a00640478cf506a2076c0e9913282d3033453d80cb015a11cc232840f0812102c84d8a7502d21af454283db1e02067435c8293014a4dec7e1429394f602b420487010dee0294814419d819a29ec0b486ff033907160e78c50833b11ac00a80ad0196103c205909b14ea033453d81690d7a2a141ed8f0100d21e2c20481c5150218ac0ce8a370cd611420cec409013a0054205843f27c2461a0b4c0cb081e102c84d8a75019a29ec0568293038a2a0431581691fe219ac51b84c31fb505a614980cd14f6032c10e80ad08e20054235801905a2289412c820b06a2511412a80690cd64aec51b804b021e130c0b48cc519860672149c0cd14f6032c10e80ad08e6119400a846b0d720a4c1688a2506a2511403492bb00be06ec235801500d210243c58295014a4db214accdb1b62470403e8f748527032c207840b213629d40668a7b14d6188c23984650d7202b42048fc51fe63fc42e9824b1f05032e06581ba838b19a40e240cb8196006c2398674819701bc065429180ee01cc69942859aa601c478e42838442070e32f861a835b01e470240f5a2a20b141648a208197023c1a889e5019a29ec164846b002a01ac056847308ca0ffc07a8a81019644743738a750d7206b435f8fda81eb279453d82c90fca1e443c08da503b2076c0e98cfb0e6226bc15f8063142203d46e540cd838601bc51b840f0816462453a80cd002a0a0c2148a5527ce012a141ca370816413c75f8631223a2a0213eca1b13b6177c4d2427788ca017c65387a88387033414741c184ee07040e18a1a84ef25840e38966819b01bc0478277079a19c41a8805d015a03341ff8a850f160bd213bc0ad04ee1c5c007806f019a02942658a8484ef023c056806f019a1c94542827322e1091e7dc85d31fb103566ff84411c0502b606a82e30159023e047806f144906ee03780cd15090356056840f08160354310918504ee06ec1238a75101629ca123c62b00de2a020ddc0ad048a11cc23280ad01aa18840e286b904ee003c310840b081e461411682470376011c993801911e6264413e806f14d509f631185cd0ba225ac52089f7013239ea0e2c20b038909de0378a7a848f188431686430c7229cc0e28fae83771884518862b0c4628d40e28a2e81ab02b4128847308ca06ec35c80d504ce091a06ac0ad03760354533826705aa11ac00a806b081209dc6bb8e2300ea409a13bc2451149035623584730816103c056918505aa1b9c0dd84650d7209dc53289dd04ce035213bc40b081e02b48c284090d3629d44f286bf207a035413c88a4848f36b4004840b20ba102481d8b1920e906ee0568409048e082c0dd424784a202b2121c24322aa03044d64243a2aa297c4b789ad03722122056c06f015908c68aa8a8284131afc53b42038f122912100cd35039b01e467741c5881e102476541bb84d2100206ac409002a11ac205828d0d7e01ac81e80d51d8e36ba056c473003606ec05680cd150a4b2c13041bb811e0b5c51241b3804a08020d7cbd7071505962ca8164835b1c4c55341a98ed2307a0d3c35315210696576809c834700d43004039855e00e20bec347281505ee1cc930a81bf201c06f4175803e53820a0c34709c904be1aa91a282531d6c5bf411d8ed62bba08bc4d30b0500fe259803e822b0f4c892406f8f7601ba021c043294103de28d90a481e700a466c40f1803e4b6a071c48723a1037e3778bce81bb1bec6224037890e00da06dc4ab0a3d035682f86868167121c90a40ad80de272c00a808f144a02b453d86bb08e61194204801b08d6102c05986970d720b5c4f286e722922a041a2864501aa130c51b935b2695035615e8715125221bc96c40b3816601bc15189e5011e28940668a85001e0354133801523ae07d47638ced00c626bc0e9857f0b69035603782a313ca00548eb80b3011e28940668a85001e02b453d83d30e0e130c76380d5158a329c0ec8e6e81ab33dc68980631a7a074c4d740b3854601bc0478a25015a01bc5308d5b08e611ac37380cb08ca102c8a486b9016629ea065c40f08164cda059c06f098a102c8a48a6b002a272c31d80b30cb60132059c00f0036451c83a8211114902b617380a78e360b1a037c0a7016601bc14980ad01960d4c8d183d301e5032e05380ad016601bc6d28293162a2c0a037c0a7015a032c03783530b6a0b948d18a9107a23392037c0cb00de102400a840b27aa1142067c1f714d9032e05980a7015a033400a80d507a6036c40580dd019627e40d39313141a361c3988ac501be25b456089ab1c9a15fc8eb80ce81bf11c423281bb025e15844d58e4101ea348a065c0db1016033405980d501c625b4037800f015a029c06e80df07a60fec13f80f706760dd421f847108d6006498b89371106501c04980f12692032c4d58efb194e0da46778d3502ea348a07bc4090c42011c18f82770801038e06d80dd014e036400a82e10091037e06d806f01ba)))) (q (q (ReplayFast.packedGroup 6 0x1dd42ab84f4823b01bc03683ab0222205c26293fb1966291454187751eb104465218a7f0f4e2d1a064c06f039607540ec83ab00da03243aa87750ee61dac51e8965147e29144008a49261a45c44eb89bd0582085431f8242819301bc02e81d900da3d6406480cf147a292440080e5a7f62912067c409081a155c27e40c980de0eac0ad916080db03241168015019e01bc0369305009101b603780cf22d2136c00c80b701ca01b2067c11109b601bc08e8207019e0ea48b040f9827a261a067c4db0032047405d8111040e119402f80cf002a263407c8a5d037e14e46868ea5154a39a46198c3500ea2b841fa842d1b8904760a5806f0756006408e81b506a6075437583fb0f720f345df41b5819208b4581411d819208b400a804900de0eac1a981d50dd60fec1e98ce50239052e00c84db017207541a9806f07561bac1fd83fd07a63394172811d87a60f3c194846b002a01a408880cf081e102c4f089ab15b629fc52e81b90c3e0a747b781b48223136c0378471003204441d581d90aaa07f40758cc702da489c0a5411189b601bc00c811122d2067405b832b00d90446064822d09b6005400c80bb029a01241a981db1ba5033e03793fb019d03ae03783ab03b215540fe8cc702e1033e08e862101920b3c03782bb013a1bbc26d8471081e103400c80cf01d607d44fd8337041208cc4b7835303b64e1c1098395194e0eac3c590b50222093a119c2331d31084e064806f0576047431080cf01d607d44fd8a830426278c1a981db0c15093e4c780bb046b1f3c08d4233910e21c411a42138ed20cdc167821507921b04119886b10da21dc441829b05f63a64031837512de1bac4d64209881e102c19483b7079e2b6c1e883d313c6187c4d682150412018ca31823283eb032403782bb045a136c00a819d065601b4024419da2d2006498983a503b602da075c06f01920aec167809d023a188406786ef09b60d143ad87ff033a07d43bb916906923d640ca824f0572084c10b83cf1d6a4c4c1d2878d01d507d64ff83d325fe42d4990856503e9067603782bb0ffe0324167811d0c42033c37782bf0ee61884116819d07a6045497f93210dbe15943ad9317032a093c49a89d9062a449c48942bf8ffe027406786ef1eb2067698b8195126e0ae444183cf05ae3a640d38972819f103c20481f327fe070c0ce80ce838707cc207840913f607dc534819d8ee62f7208ec0c9059e01bc15d809d0dde08b408e819f033a07cc9ff81c30ee6033c4fd81f714d1033e0f993ff0dde0d143ff80cf07a64bfc85a93210aca07d40fb89a726e629320fac99b26e627c2067c0cf12b5070e0f986ef081e10247ac85fd12b607dc2ea8a6c833b01bc064822d0dde0b3c04e811d033e0afc0ce419f881e10340e1831f0f1a067c3b99136833b1bbc03781f5023a02747d38c0f1eb22a0c0ce819f1d6a1af47f882791b5e003c6d4922e857f0b3c377822d0c8a1d6c7d38c0f1eb2067c75a8217049d0aee06482cf00de027413b82bb057e1ffc40b8a62857f1d6c322822d022a3d643b98777181e205c52c89f303ee3e9c36f8296857709dc06482cf0dde0274116806f002a297c26282bb022a3d643b98777181e0c7c53489fb03ee3e9c7bd86df23ae278c6fa83a900c626b43758b02857709dc52f88051505067e207840b033a185a064c0c905c2067a15ccd2513c1082614e820914fd0a7636086c714e109de9fd806e83770054427419f86a2423c0a6c3a900dd0326037840f081a03244e6878b0f4e04540a681bb00ba1b4c0cf8753138a241c3b9876b0eee24d44e189c9136a189498b41bb938201bc4e388172245067e35d87a70f16103c206805d261a1b4c3a989b3138a1dcc3b5821913864c7c4e4414d80de03244e683d30f16103c20680150092076c9c381a70b6e0af404e87ce819301bc89a8409002a102ca38806f04ee27040dd89c90fca136c00c8621019206ac0ed81d303b2256405b899912ee0d1c04b80c122d2311c4da40c980de005400c829d00920d4c60e8395029a0f44064819e853b1ee402e800f00de0054235806b05be0ff455d87cd014906ee00781b1062606ec4e14277801e200440289c9138e06c408e89c30cda06ee20989ba827f2f4c6068bdf00ea31ea065cfbb1fc6174c7be40ad9f8e3f843038fe4811f30e42e98e4500f6419a037c0cb002a01240568471003201bc04781bb07a60d4c0d38277053a468c07481cf03aa04fc0858a9913290a9e50b81bd13050a768d781ba852f297c55a89da852b4b4c35c4293814a383a123c0a51a9d089e7bb8ecd1efe23c473941c593c6288c2ef89ac838733744e28a710c8a29ca0cec473002a11ac00c840b044e1704371416982d2271c1658a2082d30b3c16889b8819701bc065412fa30a04ba066c0cd14f204be0668a710c4a299a066c6370c4618ac53440cb819a29ec205840f019606ec84e8a75015a05a40e182d1144a07140978a810c560d442398465008e25c40ce82ef13fa1d7412381a50d2e1ae45fe866b1979091e1a383cf015a119402f8ca725760fdc4d781ab018231ca0cec46b08e64d340ce412f86a211ac239934d0ce604bc9f28f9d1ca64a646538292838b032c0668a7b03860b4451283cf08d611cc0b4934d043a02b451b84c3038a091a149c7091c79071600a846b009609dc149936717d2) (ReplayFast.packedGroup 6 0x11c404e8c51263605845f0900a815f01b403780af019e0174628928b0259033e037809708e211942ad877500da00547ac81110bd245dc5518048815f06f40e38986812f119404b806f00be0ecc3ef806d015e01bc232809700be0ecc0678a2724e21acc09640cf80da01bc3f281190d66033a08cc06f08ca025c79b805e815f02bc0378465012e017c08d811114ba0b4404e40af80de119404b805f0766202440d881d023629fc9388a78812f025c037813d015e04640b287550ee61dac3bb82bd00da01bc2f4930d22c20dd41ce819d038e0cf440d8b1113f6070c89f419d9446287462d89ea82cb0464116813d00ba01b403780151eb217a48cd8164831301b403787bb144e29dc25389fe82cb01b43ca85e8823304f402e809700da01bc08c8f5905c617744dc4119827a025c036820500de1dac271809705c604f2057c13d012e01b40378a1b023207040de8987260a02bc4f9814d829a0b8c4e0414d80de062451e87690ee61dac0a68a58823304f404b806f023227cc0a587550ee61dac52c82e3138205360fb8a5f057a18fc16c8296829701b450d833500ba0af4037840f081a3d6453183bf01f21d4c3d68a0706ee0fa445688850bd245dc0d889c114b207dc5854119827a017404b806d00de1ddc7ac81190e3a451c2f44119823201ba09ec097057a0274088c06d00de033c088812c823b103c20486ad0bfd025e04b806d00de047408d812d8d3a286c51188171441047604b806d00de1dac08e9177019e1e9c1d987dc823b01bc04b806d023a046c0b4411d80de1dac04e8f5900de1dac0368097002a04b450d811d009104b6201811b8766458208ac2c5059618244d9410b802a068402440cf82ca100c50d40c98f2201b403785e9029a3d6440b881b0295025e03680c90382079c628806f08e2103c206801901f2025c50d8987019e05347ac875308061eb48bb810f13823b1416591b6819f261c03681e700de00643ba876b0eee4a740ce83750259025e03680c903ce07040378019012e033c05b810b0ed61ddc0d385e88217202403680f918a201bc0858f590236265c52485c70229046e2398465081e103423582ef13263d643a991ff0236265a04bc06d0192079c0e0806f0ece25844bf8019016e285c29c80971cd1045629c8e68819301b4037801901920dd408a87750ed61ddc2f480bb033a069c4bf8a17027a27aa0d3c01901761a6440d930d148a263c4fd89e30a72026c1628e84833b01b42f4806f1436261c51e8a5f13e606f41a0881903522974441930d1156276c162916e822b01bc08a8189a34e05360368a1b00de17a452f8f591032017452e4115822a0476036806f023a17a45118f59102e052e02e8a20823b469c037411580de469c085c06d00de1a6446c85e881f31e243c585e88193032400c806f2512452c0378767003211c4087806d081202ec07c897f13061444162825912f103e60378767003202ec238810b021e01b4096818501f2047408a8a17027b14e404d8eae823b27bc29c8eaf201e04d46cb411587063ecc162872b013609644eb40f9803202ec50d89f301f20e0c6dd864f1f650326036806f08120324023811501d21d9c13d898312fe25dc1658510822b0324023806d08b225fc4c389770596071c78f40c980da006c00a846b0032032422c897f130e23f455d81c70982314478e82c5052225e4a148de2819301bc204801b002a0064074876704f6260c4c388fd098202e6a4b902080db11cc00d8c13029a032400a806d034e46ac1fc406d8192005460a80c900da045451e80b914920fe41aa8801148902e605c8115040e01b44c180c900de005497f83f9241e235c0c4813d0f55045608a811d037504f600c8f5a823b01bc05c8409002a006420580e9016a01249ff824b08a104564a1806e81930b94064811504ee047440287ff14bd047654b8a5c822b032415e809d00de04543ba8f5914c629fc40b93fb1505045606482bd013a01b40378a3d05ca290c402881714922914088c76b1eb1032615e809d08ca02e402f806d00de103c206801500320b9406480eb1492260c3c583d3022a4bfc398819d23ae02ec4f7811107e608d2088d3b104f628142d5837d15d103ae03780e58812103411440c980de03243ff83a900de039407587de81cb01b4037854f01c903ae15e809d00da01bc2398465081e11ac075854f04064882075c2bd013a119405c805f00da01bc2388019019e29144c191a70b8602dc087827a819f1d9c03740c980da01bc204840d231502e60378409081a00641d580c9023a0af404e81110aaa07f40758cc7019e4c4c9c38c050171044608e82bd013a0444064806f075601b400a8a3d0aae02bc3ef8cc7019e46ac1fd411d819201bc1d583fc819f0eac239847108ca103c235832d079a0f44910945a815f02bc0674111823a01bc1d580c90e92044403684710dd64e1c1e683d328b6155c5248a43098a04f208ec06f01922c0c1d583511956182c883411180de1024206811d02c630140648110827b1f942ca847108d604f208ec0c900de033c088c11d022104f64d1858f037215ac7ab411d80da1ee40a54111819201bc1d5806d14921ee46638111102e2d4452240cf8eea033a064c06f03b201b40648a3d0aae01bc036876714790326064806f00da1024206811d027a052e4028a42827b)) (q (ReplayFast.packedGroup 6 0xd0440182cb042e292411c90b5261a33a47ac873110e621bc4d189d70eee20ec45683bd00c602ec0428de507d102be034805d00de1dcc7ac81b1015d02fe51a841314d102be51c806900de1dcc053864d0cca01747ac808f1506273453b875b0596085c991409b811e01a4037840f0812026c4018a690d5a198c2fb409b80d201740378f590136198c536409b80d201740378f59014e29b2047c09700d201b4037808f0eea285c0078773143a104c50a80d714461ddc4f5833b015e102400a840b08a219c432b93d51372287c60e821712fe026c3a7408f812e01a405f806d01ae288c0678663143a1d6432b8a1f0ce226e410b8345015e003c037879317fe24ec43886b3011e08da05fc0cf00da01a404b800f00de285405f89b90cca033205fc06d019e28540728a1f00d2025c06b8a2300de08b41a2867b023a07cc6428875127e04a405f40e580da01a404b800f00de1934066c0cd1439033e147806d014e2874007809700de2854066c413017f039450b40af80d201b404b80d700de103c2048621015e1dcc5c540af8c42288c7648a1d0c7e293a053c06900de103c5e2406980da02bc510806f00d2029c0578a79017e188403680150032102c4018a7f1eb20c64192809d0b820af40b48e67019902fe310840f08161cfc3b9812f033d02be05380690c4201b4037840f08161c3c68d809d1eb2067c3b991850199029e034862100de00548d38c8b009501a6053800f012e01b403780cf00d227ac50e80af029e469c50b89610826285487e8169017e26e2057c06d014e01a44f582eb019e2874057800f012e01bc239846b1a36288c3d390b50f020cec064899f142e104c50a8d31143203144718565262e45b43f88935076e0f6c5be9173111a274c32f8215137101a606780af014e003c04b806f10320b4404e80eb216a3d6406487550ed629144fd8a69135a104c1758335077a28d46988a530f0e031403480f514e603e44f1825905aa283c1bb8afb1f660ecc4c740f984321afc8ae40f5881e102c1414069815e20640378097014e033c07590b505a202747ac876b135a29a44fd846b002a01a4036840f0816303c4e481f71f4e19dc84e89e305d2018c6f640eb85a2201c007809700da01bc68d8a6d13fe053c8d38a49041e25cc87e80bf1399033e057806d00de00543b980cf013a3d6468d91a7223a0122067c06f0ee601b4207840902d2082c5ee40af80da28840378097015e29e44018a7f216a26ac1de81b70f4e029c4fc83350192290c6988a51018a238c98b8565127e44f43f888af141a0f6c1bb80f507d103260758096815f029c4fc800f012e01b4037814f234e290c4b680af14ce08ec51990fd02d2271c05fc1f7046502be0378097234e25b40a78a430ed61e2405389f900da103c204840d223a05a44e3809d04661d4c0f986b72679029e036806f05de1ddc7ac80a7144229fc401894d14f1029e037877705de3d64036894d1a35025e057806d014e025c037840f081a03e400780c900ba1f3c05f85e914461e9c7ac930d229e1dd43bb89d3143a285c4f58413142a033c08189b90c7e07dc0ca4103814e01b4007806f0192017405f85e91eb21dd450b840f012e03e420687cf0f4e453c50e8413142a1ddc4f58a23261a274c057840b231219c450f8ec904324c5c49a8907263e1aec38f40cf943a288c207840b057a0b044dc91890ce2287c3908ec90b72086435d8c53262d02fe05f80c9815e029c0368a21022219e466040bf80da029c0379177021502be053809700da01bc2398465081e11ac34b87d70fa21f2c00780c901f2288c9108e5305e2017404e8bfd02d2402c88e8673143a285465d8545017d029e04b806d00de11cc2388465081e11ac07c80af06ea0f8c04e81112442029c02f855b0eea3d642f4894d22ee090408c9190814f103c239809700da03e4235846500de02bc1f283e3013a48840888375001e029c8ef80cf04f20b645e88419022a3c5408c871b0bd245ec09640cf87ca0f8c1ba800f1e6a09b420c85d31e0d029e2078473012e01b407c846b08ca01bc05783e3013a488408883750036005400c80a7019e17a4986806b04c2040c89e90a30fc604b60e2881b04f9033e037801b002a45dc1208211260a4f548a340a7814e103c239809700da03e4235846500de02bc1f1809d24420dd414540a7881e11cc04b806d01f211ac232806f015e0f8c04e922102220dd40678115023217a4171806f261a11cc00d8261014e4b2a08cc40f08e6025c03680f908d6119403780af07ca0f8c04e922102220dd4206876b16a21d4c69487ad06ee13540a541159dfe0ec2067c40f08e6025c03680f908d6119403780af07c6027491081110036033c6078f5909c217a2067c0af07c602741718110815f01b407c809700de103c20680af0aae033c0e083e7038e4c1404e89f30f9e04440a68fb2819f02bc007806d01f2025c037847308ca103c206846b0816033c3e781112442404c08a8fb302323cb40968d2d04f23c242e98418825b1b2c8054119a026025c0378557001e11c400d931b02b6060c08c899322ee09045a885dd042234a40fc81f71a810466809800f0306025c238806f0aae4c6c036801b076217a43d3914f056e17342e98d691556350208ac06d00de045416291770bd24c344ed881b13c5033e04b806f0aae) (q (ReplayFast.packedGroup 6 0x3b1403e8d20853b020c043429b810233ba075c0eb12550a5e03d8d7a852344546b7428585220a12147c13907c61f14779818991ea0622141cfd104fb01cc6c54279a166416a13bc021003e39da127c1271a41090e24983110efa1f442b04241984e048c72c421581d2056c04684ef2152143c10a40c9830a032211dc13b276d08e600e84d7012107d60fa8fee846f11046b842358926510a119cbef19de2fcc9ba4231888a366a115c51d25f508a69338617199a09ac3a38efd030a0dca110c47908f635ca10dc00919f108660048e3e842f002472342158be2178c26c401b8562006a0c3c18708e9084e2d18d9684231c1c6ce420fa16644ca106d25f241508260ad81af1729081e38d82bd013a08161289081166d07ae1b781ea840700bc66982f483fb0acc0c7c18f199907ee09d8ed4832f065c72541f9888a4212012c22f004907de5678e0c82871a440a141f58e0a1bec7f941c78b4a021a012c02502720be40fd82f924a90716017892109224e7422785eb1f6a410c02584f904a6039c9e2874323a9070e0048db6838303a4a669204837f119c23187eb0326164a0ded1a924c2494c5ba40b38f8e15240594197814a40d201bc197089200da0cbc7c70d3e065a0ddc0091bed06e61338fba836b0f9c1f28fb2836305a402441a995ae32aa0d3c349061106866f880091eed067e34884b7027a4364094419d8f8e12447da841f09b617149148036832f1f1c8f541959ae24a846cd418985f21f141c6417f80ae4ba20b5d1bf10a1003e007855282d3003c5804041801e01020b2c00f0435010e0078042829f003c72740a9801e02a20a6c00f23c1052e00791cc8287003c97e413d801e1a52098c00f21ad04be00786d0825b003c27f4129801e11da00ec00f00390476341870b088a181c08a85cf045e43e43254087810e047403a80091bc504869da9072810f021c69a411d810e34d40408f1e82332a4c695807b19c1045623e87052155021e13380868217146c5844087810e03e66f1807b1e3d03ae894884a814f1104478408784ce47d47a5810b04da09c49228113092203e420380a702c6054c0818ec51ece04042278f2f01d6021c79140eb8d0611f47788917257e3d8c2e78f0e810f39ac7b68f130232021c17c822f01d62442080c00f005e012c8e184bf0d42095c66640a7880e042c1389245022603e423e8f67014e3c847d987c7257a245c48e94b121ba3b140cc859b283e3c8a053c0f9021609c41368f670dea00bc01c9245022611f434b8f51020206647af80a70e46187408a94b70f8e246c48e88c921ba046428d85970a85046637a8f6d1e26181c222822f24b5045637a847d1e2e404479992bf0a36181c48b8a6f2519029e0cc86f504e249140898491089e4e742e28f2f0f8e0d8c053851b23910406203924508fa3b140b58057001610fc22781150a3a4a5408087c71e2d045637a8f111ed2181c11785cf0c9643e495f4111887e1a8a085c0f90d2e029479e4103801e125425c85232426401207cc2751ec903d6014891481d720f44319254802709c400940e5801e033c86890a281c304ec80440d78f8e11f4352845329a5033e25b84ac819b003c045801c8193050ca0940bf8efa0d2c18740bb8442194c8a040af8012387a050c83f0141029e24386f5257e24742c890dd11aa151c22a84c681470484420409f9f7e0294704409b80f633ba001c0a30006027a04bc34b041a5162047c08f012e02040398f3b014a378204bc08f1e3a2bd478d408f80e201fc03e8e0318723ee2042c01f184e016a037c69119a901b6245941480d347540e88ccc80370e5c130401986420cb41fc4015888235fa007c069001e01bc1898015234e012a007c0c9011e003c03680a70032083c40180bf14890066064806d08ca01bc04b80850aaa017c034805d081e006c206801500321e2c85a930d19d23d6439887cf0eee428c05d809b1342275447e81971405026e04b806919d201bc98690b50192003c04d80a7819201b4034806f002a029a042c0c900da01a4007806f002a021452280bf014f1dcc08e90b7014d0216064806d011e003c4018085041e02bc524409b881604c404d806325c1026e064817f001d0216034806f261a11cc00d9161073a0982036c09700d201bc204840b08a200549ea8c1d0cae19c4310808f00da0214066877701361d9406b8803131e033c1bc8a0f136e0c1206bc9cd14ee0b2c10b8230819f2a0c4e48a73131e0efc19e82cb042e06f489d40cd8812102c03484510cae19c43108c3b011e0334067880314d2272453989fb067a0382067c0690812102c22886570ce2188461d86ef14da06244e640cd812e01a403784090816114400a93d5183a195c3388c3b011e0f8c066880314da273453b821717fd03364c7838313f50216067808500de01a402e8f590eee025c85a87e50812102c228801527aa307432b86710c4230ec04786ef0f7626a44d3899912ea03344cd40cf80de01a402e8f590eee4c343f280970812102c228801527aa307432b86710c4230ec04786ef0f76273c4ef89dd136625e4066c383094d0216047806f00d21024205809708a219c402e8657002a006c986822b19d21e2c9ea84730bbe19d4859406d812e01a403784090816114400a93d5183a195c3388621011e01740368019148a26f45208983054e) (ReplayFast.packedGroup 6 0x29c8128ef9023e09d46c7411fa0d609cc80887c5020a437a053c06b052e0b3c08f81230262029c13a8da0814f4044091814108f2056c13a90110f8a168c25084790e261574693851d0a86437405388d31a1e0b54263415b87c636ac8458f0518860a1c2d187c5024e147475d8fad0312150a0a0c2751ae904c614b806b023e048c13a82691ab1048e0409011018204c409182691fcd04c61348ede82471f142d190de823f01ac14481171b31029e05388551f46360a08bc08100d609a47ef40c180123efa035c2cf069e01ac08b86ff04e6402c137817b052a09cc08f82cf069e1f9c08b86ff00d604c414a80c104e6402c1f184851dd2048c137817b1f12402c56a8b6b02b60504747429582620a5c0afc1851e62096466640c1869e045c37f806b059e0304139900b04de05ec08fc131052e0d3c3f3806b022e1bfc80583e304de2dac0af933115aa348408f82951a11057e805815f02b63514684814185f2069c59f40c182820d3c08b86ff00d60a5c167802304e6402c13780c102f71fcc3fa94bd0fda45b418d817a8183402c1f186ff09561f9c5b580c104820a5656b849b28ed03060d5805b15aa20d40ea81cb124e2a3c57380c115ae0af424d83f918822c341aa8b3f05822f2c3ae86cf0c6631e2121d16d06360a5417f41fb805e51841af414182620d3c08b86ff00d61f9c14b82cf028205249f188b11e6235bc74792cb15aa04d40f9c27320150506098806b0282036c6b7414180d63ba4098834f022e1bfc15e87e7052e0b3c139900b07c6048c1378f89031e2b545b5815b15ae3a3c6208338826304c413a82208263045c035827320160f8c098834f0dfe1f9c14b82cf02824f8c17385ad068d050637f87e7028209d46c64141a01616649eb894f11de3b541278c4308dd04c61a781170dfe01ac3f38297059e0164098827320160f8c1a68f6b028207cc3f987f5297a1fb48b6831b01921ce418682fe83e7061465c82bd16d62fac0178ccd15ae3e84a29414184e6402c1f186ff0fce0b3c0a087f30fea52f43f6916d063609bc0bdc73906160bfa0a0c059049e2b545b581d9020a2eca098c34f022e1bfc03587e720460c3c139900b27ae07ec477894e822f01ac1a540db82be4cc2035c297059e063c1ac81f308f205ec1a786fd0b3a1a5c5fe87e7052e2ecc03591df010200545c984510c4209cc13780db163a333416281d316d5036e3f386fd08f202045c388cd11aa249c2028a7d01b6231447d88cf116a1674255828d05660abc915845f0d0a15c45f98bed1aca351c85983e300522a3c410841502820c7c49b406b8dfa1674255803b096a01ac1468243098e10fc49c8437022e04c2121c4b500761bf42ce84ab0fce235446691e9124e2314301922b087a117c16d41f386b205ec8ef80811ae105ee1a78297059e0d8c1b4835906ae063c249802908f207cc37e859d0fce2ecc1398fb306e60dbc5c388cf11aa22d447d84170b8a1a2c35c87bb0a96155440f8ad507060de459f8b4d048622c40bd4373a75e4a0449c8ad503a62dac1bc825916990dbe2208fc686d30d5c7dd436384de0d8a0c7c7f327e6063a1b1c2691ef90d661a786fd0b3a1f9c16785ad068e2ecc1ef916d26520bf21a7c33f069e0b3c13a835886bf2b5c1fc43598102367a1abc009052d0d3e14b82cf00123f921a6ccb71ed62fa21a5c2691fa10d1e5d994bd16ad0cfe167906886730be459f419b8042066a19bc33706720cfc7eb434397662b8c2b78ba28683020404d42e39b220b8c1a0881b10122f2a1a0c2e31b222dac4008b66867f1bfc83b433d969e2e3c4018b92867704142d682e2844322542b382211add0ce637c870f1fb50cde389870d0dfa3fc219ac7f30fda0c6c39c879683eb31dc0fa42b988f60ae2070c48701c1028e01380a283f712240fd422b890e08aa103c44f040d0cbe017926a829f053c9ba432d884a021a0bdc77702f50c9e0149360864b121c45c43238672311a190c6f5073d0c7e3c08ade8633106c7ae431783ae014218ac18d03c90c4e39d87470fb90bfe1f182fe86032ebc1808bb0861f408c2cc9024860b2ecc5d887fd16ad0c063fb8bb2825b00d425986d3025a10f217fcb43164a0dfc5b442fd985e0bf45da881916b50bf6409881110162d6217dc91915362a841bd8a9c83bf077c97181e685ef00d425986d321d610f2179cbb71ff62ed43fe8b5885e31e3ca3a42ef856e362a176c2ed16762d22176c2ed070a0dfc5a042ed963e0dec5914285850a046608c8a9301062f8a175cb21167a0ddc5a5424f849e402a156c2ad1b1a04e468442ad827604d4752424f855a093c6c642e79b1a16646c7422188fe0882171cd9122362ebc4018b5681bf41ec4a8903901be202c5b742e1810604cc7d942df8b463f7216ec3dd25fd0b6e280857085b301fc04342d79f6e4a847e542d5887e517a168c08300fe3542167d1f5052d0b0e30682c2859b38dc0388d8c850b0a148008b0e85230a4470e42cb89d62142164c079010d0b1e0398dc08587112c9349219007e431215fc5ad16f50a5e1348296812f03a485484ef02b63c3404b80bc8577123c188877d0be2108a050c2f9172e06cc0508830852f09d4141c283156e33bc14b82828573168c38684c6856f01cc71a42159e820852141c2831c6903ce11782f901e50ac603e8d6e854f))))) (q (q (q (ReplayFast.packedGroup 6 0x365c6cf8d0b0b2e49dc380943081e703cc6a3430f805e113462694ca861b47cc7e2430b810e01e4362430582ae03a458942ff86de3eea0e2c05308fa3f1c7418fe5026e1a0c37a81c4859b3f1c4498fe5080e0b3419042fd9f8e101c190949c836b49a401a844b0c1a056c23181b5086d0b9e18c926e85b71e3421d42d5803e536a166c4451f8d0b160528e048583477c17742b3a3be09f2158c07b1c89052e13885970e16387c01793e323ea07f40a582b3192a0ac47fa8ee705ea1a0c093843f01ad0ace2cb870b080e0b045fc88cf119a23bc8d482b31e7252c477042c1887e326c17a42b39dde08ac7ff42b1a03e47d470d42a78ba61a0c88442a1a89637da12dc0e91d4507e6828907d00f6391428d859718d649140898b27202607e424f91f50e22096c5fc85c5119e218c8428eb10e823ea214ec02f0092082c0eb8b76852f02046ce42958e6e2b62148d06d0539096e84f944f09b610fc58442399bf2173c724403b807612d424893e318d64a0449c825b0316095c11c8128823b07f401791f3124235fc5f98d471b3e04746cd844f05e906d67a681b4834700d426884cd0346007213fc46324c909569578e3c849341942e7906520c23e5c7518f8710d21d02121c4911f6a041c92c423b8e7a495a112c18500cd07c6248926524de48640f88318843709b47cb420b95ae1ea20f8c20b0585034e55d80d28203503c8c8400b889e00bc0058100814304d405041d9806a113c88e865d15ee4e7205fc0731c6d013e60b80bf009d071694686a2836f02046cc41b5a23e10820c4cc83013a356403a8e09013e113c0c440059f0e21a4002419b98d607120c4c1fd05e905ee2279209020105e622686d682b74e74306831924c9047e2d68098814f12240cd4099814e4a8400c826902b6047c3f380990fae402c3e882cf22da0cdc05386b7215209bc1888b3f01b73e5c061c2f91d450266167833701b6029c24780990fe61ebc3f683350f620ca418d86b90ab217cc939841b04aa030a0adc2cf04d20cdc08f87e7020a036a08fc019067d030e112906481332f3440a880d16d605e45e54019814e4a8400c811f014e056c2d64019859e047c8b68269014e006492282890d6e21e42ab926d283a0b8c1fe8c6b08710066167859d02f6036c3f3811f22da09a434b8bfd014e06240da826f27ee0b8c00c8beb27fe2ce40e580c30c3a08543e587d1013206dc2748753258e07c20dbd23127021aac618409983aa155c5468b9901323aca061cbeb27ee2ebc0d5916d20f20c4c30c8bad036e2afc287834317460f440e783f9151a0d4404a80c315fe18cc19141cb891e49bc18c92f6836f072c0ea834324d2143a0dac7d30f2a0ea4171411f814e123c08f85e716f1047e0bd82690b3a0b3c13981b507fa16d408f41b58b3a09a40bd82730d2e2ff405382cf028216b461481b503b2076c0db835f005e46aa0dbc0a724d22fac00c848f059e09bc25e8b790d5635320dac0a7091e0b3c06f87f30246063c194831b097a09bc12a921883130a14957808700fe020c6af417b84d2029c16792a1066d05e66408aef0be251ba0adc54f0d6e4e0206dcbb3297a45b406d4141823e52f48828300826701d46cf411f860a036e19a82fc8193032403f8075001237aa064cd3f00f2086a053c2750192029c03580db1eae363c03e8fd481b7032405380db00fe020c6ac40db80d603240538d3901023c8a064c281014e036c0648d8f00e2002471c40c9814e036c064807f01b701ac0538d391eae01d40048de6819301e40048cf2814f09d413480c9092605042d080a700d60b3c09987e701b6047c80583fd036a05dc6a9807102b505de37f8b6b0fe61fd43d7824282b706d41fe8e030b6a0b3c5ae87f327e60f74666411f8b6a092206dc06b014e050413481330fce1684167827307fa06d406d8d531a421bfc0bb8347023e2daa06dc0a700d6050413480db026609cc45084ab0fce1684242802300b620b446294b9054e3b62099c2cf02b5036e1348141014e09d41588fb8819305042d080a700d60b3c2d980c9201604cc06d83fd02f609d40bc417ba0de1bfc7e9417987ca16843e28b5b22da2d743f3815ba0063f6a099c28102b6050405380c9201608840998009059904ce0bd84ab0fce168428d81331daa23b4462857302f200247b58cec82f70b3c8378f6b1b29056e0a080a700d616cc167817b0502056a064c0a7028201ac2d9827f059e06243f385a10192062437f8fd083130b3c7ed8275200505ee2d08fb920561bfc1f387e7068d056e0048290828301ac0538f5282471ebc3f687b10251029e13a80a6818301ec6f540a7814e01ac04180811a69029e03580a7018209a413a8122826316d406d4123859e357c69587e70b6a1674064411f9c9a2b72060c0a700d60b3c37e80c1022f09d46af40c18dfa03041338061059e086a060c2cf0181036e1fe81b516ad03265d983470fe60f740db8ae281831bf414082a0814f01ac05380092765029e035807f237901ae0359063014e01ac08b80db1b31029e0358297014e4f8c11080c1204a41ac6c7802304e640443e2813b04d23f5402d88351066228c86e823b06ba032475384df020a151a060c297014e4f8c03582cf0182045c6d08dab023e4eac88b8d0e823f06149f184411272360a060d3e31aea020406040a780d6) (ReplayFast.packedGroup 6 0x9ac3ef40bd85be2ec41a385ac812b3f4401ec01b0196025401e80c30f761f0405e803d0e12011c084929b0b5a0504180878b029d042604081088187006c13580c281e308c46bf403d889e00f2061c0950fbe01ec0408709008e2ec42d680bfa53633ba04ac09504d6006a05ed0ef129a43fc8769382812b1c2400d87df20161f0c044c3e31b162da403981fb1c6900f612585ef286a19fc4a68aa3199d006e065801b23be49146358491164e044c3ef803d0e0e02241b28fb30f860b7c5d8919716d20254227939d1f6a048418b829505d6447417a83d701bd025616f8243087e3f74048c47d01ae114c22f91b3098d0226065801b23be2c9c3ef803d0e0e12440f88c6b248a011c044819b089e4e747da85c50bd60a5427c875105ea0c6c665807b06d2115c5d88bc9123a465c82288f71c2a4f5c71f4089a3be011c3838b27095211f43ef849118d6090c21f84c7119e46a40de807b2232115c5d88239253616b2023c5a31b0a4a6c1b0403d9fa22c9c80587c318d6477c3848f9720160924227812101862cf200dc01b1aaa032c01e848d008e006c7be80cb007a123404487070036008403a808b012a00bc94d80bd089e48249ce91f5083a216c02685c5031e13a40738aa3045a02443dd80df03b60c02048c02f08ae246c43281ff03d200740af8090817b4a6c7e4807501161c1c23e80bd087e131c46791a900a63f8417e845f022902f601791c51266216c8639341009a08ec0738165044a024204ac01b1af5022e2ce8e0525363f7a01ec0890e0e006c1b280cb012a00d422582df01162f7c6ab87c124d24864161884f01de039c0ec803d0652431c0ad81b508c610dc7a6850b08424e5c27c8bb117924c240ed90451799022e044801b0196025422592af006a1c1c03a8e070586213c707808b1a01025600d8d5500363df400d8fc700363f7400d808905be01d4065808d1fc2113c702929b23ea517c0c4851b0389023624e84450571022e34180f08113006c7e8404782b616fa00dc0470036032c04492af0135022600d807b008e032c08e8cee809f128c24f8cf2808f020400dcd8b0196013c227808b20c21c2400d80470516058412d809501122a5200dc0cb009e022c830828b089e112c3848f97208241942e7801b011a4e0415b929b23ea418c834818f0fc25142046cea302c2106c5638089856e5064613401b880e32d465981610916014c4a38f4109de023404480b71dea418ca4a937d002e1484252830724fe3d3c00d9068812b3e5c1179064809f022c06580bd024a0a2c6c580930e1202fc2468161083a2ab461381550a52051c9e78011009e2cb404a8a89154607440e7833d05ba157a05fc70902ba4a6c05f415d820a0afa092c1251b1504de0b0848d083a13a449985e10a4a48b417a87cf03b60d9a092c1250196123420e89330e1232cc65a82b7255e00bc94d885b238e4104a26804d20c641a40c794390fce2f1c2148ba8824b022c83040bd8116032c83091c51d45022e065808b024a022c05e80ca824b113c6c5923d106a3e5c83285910b9e498205ecd8b090e1c2409b923d09b620d421085910b8a4982045c25b02ba0a2c0658ea30f8214cc3848159011602f42278d8b00e63e5c77a90651c6a04942e7929b16e2418a05ecb9127460ebc05a80bd25ca13cc3ec87a722b20cf20aec25b087e1c24299828b0f82216c0d2813f009649740198031058e0d0c0ac808b246e497c88581e0819705747f1835704da0d5c138822b119e0d3c1ab815d0196477c7de85a3225e1c1c07d87df05420a9c94d843f1bfe128c263422b869e0d5c0ae80cb23be3ef42d1870701f609c48d488ef1f7a44bc7d982a104561a9476b845f25de144429f42b98b9e0ae2153cfb31eee0c1473e812109cd032e1ab826d18720574702834f06ae128c138834f02ba0d5c8ef82df0e0e03ec7d987df0f862ec41a885ad054e10fc17f860d0962032c7a68bc0854f5294263415d869e05741ab91df054e1c4c03d8e25253609c415042a798720574158834e854304142d682a682bb0d5c136834f06ae01ec150871323be387c017929b020a16b4153815d00be118c669836317621f048164363a5164e8c97f82e2854f2c1c3ef8bb085431c4c8ef8c3900f60dac15383630f820a82153c035087e0d2c427860d1bee38fc6e182a71c8d0dae7148e3f0e26168c1ac8df686d31f043e18e16864b37cc7158e131b7e174c19243639bf2512c3e1835d84e2385a15cc7070f823e0415c435786ae0d747dd430d805e0c321aec3571aaa30e41a783571a750d6623e849d088250c4a13435786b20d5c6b8435998720d041a7435781020d3a1aac483273648e209bc1370f8248f4078883308be1b6a1a7cfd120ce4084384834f23be0d5427b80b904e2402c3ef87c3173d0d561a78271069e1c2480583050f8610fca25821a86a322942008bc0869f09f48108c391c6907860ac81050b5a2ec40f082dd075e46d419d8ccb0179022e0ac92ef01160dac08285ad253a1f645d8434da32e2ec21a5c4471c850d1e94d8d7a86870fc41f5833081471204805834301463bd21a1d00b087e510402890671f2e4ed43e382f916690c9626f832524710cd6074926883b307643cd42c79a120b1c74041a3a082123c950844b24ca49bc2f881a309f10c8e9dd8617020e108a18fc0150627)) (q (ReplayFast.packedGroup 6 0x34059800d004602b204cc01b04de0292035c035277a15f42d39230804f174c7cc401b80320174014806700d200a400691df003635c413980a4803700a400d8069001a477c6b88019017e18848ef86ef015a35948ef929b08f2005401791f3031e0f8c68580271b3e36642ce87e7170e2fb45f888cf11aa22d447d8415082e207c410876509ba1efc6a382f90b96117449b879306660c241af8b28803700a401791f300321c8c139800d00d2477c6b880190dde00348ef8029005e47cc0348d8b1afa11e400d845128be01ac0798d9a803735a46b18d6b00363502035c10f1a2901a6040902100470204014801900ba008c033c30f00d5008e05a8273005200bc00c80b5018607f402e8cb50046195c338806701de039c02191d52325019e04c80188047006402e800d196a4a6c01791f320d2063c033802301de039c0344023a536006405f900b001a418c01184850dde014492e822d04a61964453835f0482016c41a882d10fe101477a8ef107c61f9c16986c316c9019e00c80b701ce03bc05f81fd00ba1acc2499449196a1a2c249833123aa019c62e81c90f6e481a05bc01900ba0144129835f03ca32d461240b5805200bc8f98725003102ce8ef809a807b01448699446805300348ef834105820036014902d007a09d40064099805e4f54228885a801b00640149031001a4a6c0178061007a026402e91f30e4605e49ea814b01de039c9e28c9f23a900a601e88f9001b00f413a800d0212387a006c02900320034051c60d0e49003600c803d00520264084834b01f600d4377827104da02cc72481971bf2385c051822f24f241fca4380cb28963714459800d03d2117c1c4837f2162033407f8dd4816739141a58e15299e37da044c7c7299e2b2c0938dc880530264014807b1c3d00a601e827501320d8401e826d018600f404c80190dde042401492e1011238c4138832481131bbc138849d011211e493b88b711a2168c26340298dde03a40ab93d5002202dc05a811d0052116c24e8df3290e38c2014c15701d209c426d847925220d240f38595098e233c47791a9116a10540148dfd016637ba08ec43f04e20c12084c07b0131028e04c8479007a37ec7248df9045e0c9c17c835c8113110403d8dbb1b8e533c6db403d807a04246b8403d813200f40408d96807b028c05282cf2536088404c801900ba04248648089061e00f408e8939031600bc25a933300ba0c3c9408c4d253603a4a3b821d24a2047c28a843c823f1a2c30c85310d6a04a2044c0a32536029416780990212432411080190dde047c05f8125063e343c0448d82824b36246d58d1508824d145fc411f81464a6c05282cf0132042486482211afa1144a2f811d86263662087cd111a0e006c67f410981020262051c3410133026413a80a32041001617c822f0b9e0012051d061013209c404c826d014502e600c805d221a03a40ab90e9240a004401980310446389c18185f503be06fc2d640a3a0161f141f187df01860064392860d0d76026404980b909ee2d4c0518f9f1d560be40d38b348147402c751821f028a075405140938356024c0748157060a4f5433893c30cae19b40088031240a4a4c05a8e2706922bcc5af8b6316aa2a1c5b6892b225605f207ac6911bbe043c34482590dd9032e2e98326818701ac00c4099a0420064035822105de029494d80bf013234246c68d8f04de351414781f2817f00bc07493d481334a6c0f990611ed6418a04ac0e9165d01ae39482cf0e4d00f605282cf087e463c940938918da24e415781908037110c07a401980360b3c00c81cb003609d4035803d0032006c16781ca8033026405f801b012a4a6c00c8fde8133026400d40bf812a3f4204cc09504ea35ea035c01b068e01aa04ac01b012a026494d8019010202fc8ef8d98817f0254040801b01324a6c00c82cf031e00f49508337008e16b40a093f706762b5c6cc9245164e126c14e40998132025400d80bd84ea0a6a04cc07b012b006c137809500360b3c01e92a1066e02f405f8e3504e6248494d82cf031e4a8424780c301323334933904128a2418a04cd00b07c60b3c83180990fce074c0bb40c3a0164a8465f90711f4e08543f382bb06723aa205fc33f003502f671a929b023e418a056d1df1b15025600d807380e609d46c5403d803609d401e408988824eaa01ec03d00f6020400d80bf00d500f600d806b25360bbc13a801b80363f8c00d80cb007a07c412a403d807a477c044403d807a09b4044403d807a1c4c00d80cb0112491459390130fbe0f8c03d8047012a1f14725819b253607e48444095869a2da2044c03d00360a5a01ed0670037006c136801b019600f40448365012a1234932926f089600d49349219063208f44a9878f223e24b485940958112032c01e801b0f6a025405e929b1f920184045870708fa355463f8fc71fc23f7c029814f088a2e1c05682cd1fca235422f87e71cd902f60448d7a812b3f44044c089019600f400d87b5017a4abc94d8081036e4a6c04a80611afe08cc6cd822928a2367a05ec3410113006c04487c329c5022600d826b011102563c5814f031d022600d80cb007a1ed461487090112149c3ed87a70f5a402c1f18d8b056e00bc798946106be0b8c2aa854f0382090455440898112402a01ec03d012a1f047ee4095807a006c04a8707017a) (q (ReplayFast.packedGroup 6 0x1a0c37a8407015a10c4222806501ae233c086817f015502b634181ab050a124492280790106169423d844f273a06742e2810d252a02ae0a88dca8153099c06440a384ce026e03f81cc808f026c2258035010a008ca1580452446213c90c832b0652011c9399095020e108204dc44b013649a40518f4d063209fa051c0350896232a04dd2af118600d422584b1013610dc286811924d250ac7a691c3277e02a421040a1a55e07c408c409b889600d425884370a16474c0428491213e3ed42dd8779027a1d4a04ccd970b2e3662049c71b212d022e251849f013d000e17c92bf1086000a044cd9928d6348a042c78f05b5019e03380d68053128c0144073803e070a034c6830dea1474a5881110641019e21f819c80cb1114a36405d80420aa408a40498dea4132015c02f0352082c02440198f8e12042e992d5003222ec22f86a68033120499d92d4800b00340618019254201740028023091a113c499872523ea199420e87b5164e04fc0288c17026d009622b86a50b8a117c41b8420804700340028b2700463554011800d01860014593802b0032009404d40238056030c00c800d004a008a015c00d000a2c9c6c58019001a030c9f58025889e01740178024804700145938ab6800b003400c8005005e008c24680c3089e302c9ce4023800a00bc006801900ba008c2278025817e0134332939d0842118c14a82028047001494d800d255e006437780230e461b740128fd100ca00ac21f82751fba3ecc7418fdf027211ec5fc8067119e136c41792751aaa21447be40659fba517c21f911718d64a6c03240678b2e042a032cfdf0c8e0192012c01900461c8c13a800d000a4abc94d801900461c8c36e802500ce00ac21f80690dde02046cf8d9704de02046cc808100e604e4685407397f22354411851b0b2e104458484db10f217140ca8d7f01ba08bc6a34067804a003400292af2536008c36e80190e46019c034c0811ac9019e0408d97222e020403381271a45019ea2f843f01024a6c6cc80658dde165c28d8067161100ae247802f10b6013420f841d24f643142f88bb902c90096006900b00ca00ac0118005255e0064391848f064609bc15d8d8b004a05bc0d1906520d2181c06d8a9e804b0064011872304de4184244900b001a0194015801900461c8c2478005253609dc02d88351062219c41f806920e23a9c0128f9a80d31224006802b04ee016c41990dd030a333415781fd00321c8c017805d0a3632d485980491f2643ec2ca854100cf136c357887880cb00140119117049e362c830929b222e003400c872304de517c21f92af0d5e21e4033817300ca418a033d47701d200bc666821d04ae4a7c00e80ab03b9019624490692082419477a8f9710a220b485888bf0fd24ab2011d1f5000b001400680190046001400c872304ea0192002c00523be0192002c2cf000a003400c80c3089e1f7c7e882df00ca49146358491213e3ed42f586610cca13e40288317099e07540334065800a35ea023c44b006a474c2be85a704fd008e9508724800b0064006800525421c9400c800d000a113c0118065008e477c3da89330032003422792a100ba04fc17a8bdb0569011e95087df1c2a113c950829b248a427c72286650f86014418b804707c607545ad406580f6008e71a82b300460014006801925421f7c227805d00ca4914248909f1f6a19942f585e10cc20a54028831709f2067c0ea84cf020a019e09782f280cb003422792a10516092c2f7943502025102011c00d18d609f2002c019000a1c8c011807b0179008e71a8019000a01cc39140059572008c059802300321bbc167800d00f601947228e1518d6390c71f8dc304da00146fb40659572026c011cab9015a0b3c833900b1572019400c86ef0045019655c800d18d6362a015c113248a0ab2011d0611b16419475180050435006e00f80a0801b00347dd802b04ea008c00c805d00360c3c061401b80ca006c23c802b00464a6c030800d00321bbc7e482ff018602fc04584c7119e20bc45a8e8326a6136c2888d55046a0212032c0190046019402e806680cb006c00680c31aaa003400c802b004602fc94d8fc91f6611e403086ef05fe022c26388cf105e3a0c1378b971ef900ae0118c390055008e011802b801a3eea011c0c3001a0064377802323be006c015849718360a1c14482df00be44347d9811b00ca00d422692b327aa048432c866f03ae07549de82f305da12c489e40658a2211e417f80652362089a015c02304e200aa032c49d26a100ae06180190146003400d802323be006437782ff005601941368f7c80cb01947f590151fd101967d994cf1fc500ae006801b05fe3ecc01191df0186188400c86bb0fbe01a4015851109ee2dcc61d86570cda19c45cd8b9d17422bf41a280ea8057003401191df1f66006406180690fbe006c16f86bb05fe11e4377910d01d2055c182846308ce11a49ea86570cc619c4008802b0172024c1ef81e703ba16b42bf80f502e61bb4146806503ee381c6f685d30111019625180651072131a034c7c30f8a3fa2011c00d00463552021c2f908a2048459540298942383a011c01b001a34ea00dcfd1001b00a400d802f28c2008c00691df003201740fe806917ce0264824832f0496195c073804323aa448204cc029003600bc8f9801904de1c8a011c0990046) (ReplayFast.packedGroup 6 0x33546e1849d0e0a000c23f8041098e233c41782d516650106382847f0a5e0b5441a85910376173c7cc403f80ea000a008c0110419000e1328267000600a6004820080070114014921918b20004167820708961a4c01a808524d200fc859923301ce0aac25991d30c263c64233803700061f7c1f68b45109e4f2c4a9803180622cca01bd23506da1632018c16f04f6034417d825d008100a61338d7f04ce098c0008207000600a46cb8d9b011a351a014c001059e3672001c26300020b3c001860d0045000e13280450002000c22782510e364204246939d0bd610742f09209040e50ac8658051006205a4346831b06b60d4c33e86e10125000e00180870012099c0e6400380a6477c07882bd00020b3c24e8d9d1136366c6a3847d0b9e1c140378d990b3a131c46791a91f310006014804d0002072c0148003000a021c0418116800300a402680470052001404380010052000c041804a800300a40028047010e01fc014800100921ed439180050006028401b8086809300a4024804d800a028416c404980520014026805d0092002c050802901460002024c62100060004246804880bb00a4002800300020cb403c808302f6383a026c029000a000401180870e46000c01bc0790106383c6af81f5020600da014c029000602a2024cd8902b636ba014c0010006477c0998216801f38cc03a8d888007000c13a8029001e09a40014037800a019a001c029084a000c0028087010601e442e8003000200a40078425000a021c92281670dea00dc0bd81030e46019a01bc425000a0c2a007c425006d000e0148425000200240018163001e09147868064801f000400184ef215200a40b1920900121094246804901d23c3404b8f4107e647649be911d097a048c38f83070bf216f400780de80931094043807f0091000e133826304ca000c026800900ea01a47228075057a224c341807508fe002415e805d113604d46e140698012490a026c003001200a46778d471b3a1a0c6cd842f118246a408a4033a51e0c44276938080070994022800900521094000848d089e09449ce942b2196107402885c50066136c27480d900d201fc03a8087009a30446108c03026a000c6044069801212349ce85c5089e107426d825100a2036403484e9285600cc865804517e601362f5844f245a013413c4069865a2eec55880791a2604ac0018ce280cb026c0434049884a00240e680868053012401481cb04ea01a2024c029050200240e580651afd00a6014826d00e500a60248047000201cc01482911f9900a60248001008e01cc0028087082200a413880ab0522058c7bc8fb3018e39fa055c0010092011c03980ab000a021c0418f790b9e3f2a055c0050016028e0028087052201e470040738092011c034c00505a2021a033c5a9026101260238049010e0004004805300cb01d47144053a3be35fa026c29f03d50126023800900f201fc1338cea808f000424682e724c9008e24685be8003008c02380010012001404380831fb9008e02380010012001404380230092020c03f81168093008c02380010012001404380831fe61c1c01180010012011c00280870092020c7f9804d1f661f1c03f8d5f248a044c0e3800b012211147f8404d804600040048047000a021c041807f009709c46af40498046011c0008009000a021c0418fce8047011c000802304ea002401bc005010e01fc0418d548047011c0008009000a021c04180490046002c0fa40238002002400280230092011c04380831f6612840e3847b005e00e4136800b218e10fc26388cf11de46a401b8fe28093011c0008009000a021c026807f0106008c17081c7005e357437a804b0e462b4401c86070092187456681ed02da03340b8404d808e00040048005010e0b4413a804700020024002808705a210440238001001200a40118005038e11ec04392450226020c7d98fcd0d06019a011c047000200240028087010601fc01182891aa9008e0008009000a008c01c827104d60126023800100120014043807f0106101c25081c708f600bc6ae86830dea012c391861d218e2b4421f860728da2eb446785af02fe0122025c009000a2484017844f009a012c069846309724e7420e85af01761994a268ba316f610a45d6404983323462011c04700020024002808700fe008a014c7010dea01247e64023808e00040048271000a4e840434001800238fc03a80010052008c1338d96803f386487a8fa68003007c01182690001007e000801f04ea0a12024c7010df60b5a014c0470591007e023808700fe011c000808700f20a0467740018002011c01480870046085c0238087004601d415240018002011c01480871c8a008c03a800784ce3672000c0470052021c011826700ca011c01480870046028c003801f19de390c70a84450f8e0124000872f2579007e15e8263089e52b4677889b00920084039400799d6384c02987c7009204ec003801f257a03dc6df89171c5a4bbca588dd080cb011c01480870046099c0328075008e00a40438023014601a40168d9b1aca505c8ca851880d301d42d1942b0022113ca5690cb080e01540228d651a162fcc09c82f500d2061c69140a3808e00a40438265004501960238029010e008c1338075008e35fa014c47b008e06ac2d280a301060a1403c9245005238347078e010226)))) (q (q (ReplayFast.packedGroup 6 0x4c00180068027000c0028f26801f00048188003800601fc0018013002e30e40078de2802f00040c1800c8027004c0408002802b00140474013800601fc007801300023c6c0048ddc8027000400780af0019003e03a8003800609b400a4003802e001400780230006020c04381791bc5000e00980230006005c3838015001e000404f82c5004a00046ff8fbd061a1a0c13880e31f650096002808702f23762009c0230006005c00a800f004a020c001800f002a005c3838023004a000404f859f005200c40098c3906b244041494013892a00046ff80131f8900c600a80170006000404f808b001e11f43418031080a30e42e992bf122e51ac0a98dca806300046ff817902c6054c7db8e7d08c23b5a014c001034230e46f64025800a11f400080870c1a05e46ec8ddd1bae379c6f584050d064b0c48b946b0051008e00b8079003b01ec00f401982ce017a00bc267002b00c461c8283006230e467780791a6a005c13180030132365c1328031001e351c12882bd000630e4027889b0032342c10880950029005e0018d9904c6005a00ac0150046351a00bc00f000600c41088d47002e367c3068d7f0b3a0d6200bc5d317e60af404e840508fa1a0c80a92bf002a245c044844d20b6039c1288149007a01aca1d861104f1003e0078c39002e099c012800f002e099c00e402982a63b1200cc4df0272006200bc00f18720a0c1318016804711f4a514017802e003c61c8003009e008c3828d9a804f09945994023a56a11f42ce84c7119e22d486d8d46802f000c6cc400f801e0af400b400f801e00c200ec0a50045005e04180168007000c00e80a50046009604181ad0047001407c401f800a3c7a00ec003002e020c0008fba802f00040028f3c801f00040dc400384ce0994014800300620074007860d256a005c25b86bb0356000424c82bd0aca098c151814d1a96100410987df0f821c1c58d8351175604b42ba857717862e9457283cb018a018c14c80b10301005e6b38da30e0a098c8468d48801f003c00e84b70062000c0008499057a02741318691054605349af87df0f82007c128871b28360394067920d05d2183c8f285810b0a0fd48788017041d007e00a800108a2352c2008b84801f06ac15e8263001d0076018800304c60af46cb801d087e4ad4261889b295a367c6a387c71a161a0c2e98354803b367c80a8d468007000c01184950285000e001801f0046007401280a5004e020c06040279e5201e4149402580023d1c0418fc4803b09b401280a5092a148c0a98163004e00d4258812920ae097c00e80d1117a10f430c9095063a06c2013c001010e020c03c8e011bda035480a40258002009478d807b02063772012c001010601e40818dfe8047000c00f8023014a0a12011c0011a5e000408c8083048d007e133802900070004006801f006a12c41788003125a008c01a82bd013a0914a30923b2421008e001801f0c1a000400691df08021c1c0188d4b256a24b401a84b105e20af404e802307ea0b945c08fa50c2a10d4198818d23f5008e496803509620bc415e809d0b56008c11f894121660c52011c2a30d2224b401a84b105e20af404e82e9004642cc30a9192804712c42d5805103ca0bdc2b1858880070004006801f006a12c417882bd013a16ac8ef929b08fa0934001844d04a2432c9de86030c2209e41f6819303c6479c0b087e525960f6c6b282e90dde09843408d9f249a14d2001c001001a098c8ef80031b35007e000800d04c6000400682bd035614cc00740038006477c23e8031088e49e445d859121ca367a007c707010e0274007801f004a007c0118001001a35cc6c094271176164413280271acd00960008087001a099c6a4401f896e0004006852323be16ac49691dd003e000c01282510e36081421f803707e647649e082e8806f000400691df0062512c3e18b32806300046b84025800200346bb8ac304ca4234076401f80020034310840104ca000c3108001001a477c076801f1afa423200fc001001a18848ef80ed0006173c29184b70b5647741048d6d1a0a1114021400f810e003c00f80238002099c006401f800235cc6d38d811a92110480a400f800600048ef929b003e35b400780152029007e00091df046e35c48ef90151b3d000e8ef8d468003000c00280a1000600140438083000247d400f80031c09007e03c8003000a0284043401187e648dc0ac80e903260044856400380060af400082cf007e2172001c2650046011c00080410c1a112c001847f0012098c01f8e19003e04ec3e388351066164486e87070049008e01f8705008e0104011800308fe0024131803100fe376c3e38dd70b9e46fc165403180020b3c02084b323a6184c30682631e32119c15186910046112c01a808512a6000c02c80452446213c934921902420fb43ef80370061008e000860d006a112c16790b90045011e01f804100020b3c306826300460862020c047000600240008041007e38bc10382d88083000c0238263008211fc0048705007e384c6f9813b0f8e173c0b540478082000c03f80870002081c001807508fe002413180471c323e9c00f813b0f8e008441990dd0e0e168c8e5845f01c1011e222870500060af444d813b0f8e168c048404180060b6415e8001040e00fc449803f001238a42228219001200041318691012e) (ReplayFast.packedGroup 4 0x6c13a800280370034002807d000d00560298011808600140278051002a1a4400d8cd50086003c3e08017007a012c008805d003d010e94b804e803700c40278051002e010c00380050036003c13280a70001006e0288017002a00c402180070096007c2e780050546013c24586910d2e12341328001012e009449881b3003600fc0f484db009205248f2842303de0dc4806404380e2013a008c017001e00dc91e8043004a000407480110b5a3d5202ec5cf0e0646fa029c2cf006900561678014809b013401a4015805200d4027804d0029013e0018267009d0146131804f800a003403b8006809b060c94b404b840e0012024c5290251011e857806c80570e9c0154045890e52fa021c48921e9010622794ac80030004805403f80023bd201ec001196500de0008cb4806b000483340318002418a014c001204100960008ea280470004834401f8002419200ec0012081005e0008f968027000471a400f80024182006c0011fa1001e0008f528007362c000c001010200040418001057a001400740018002003403f8d5500060a04004809b0003007c00380090002378a003c07900ea001a007cd35001b09d400140078006000469a828100390006001800104d20032001c003001e30e41588007000601e442e40078006001c03a885c800f)) (q (ReplayFast.packedGroup 3 0x77448b88bf118e4a348ed84330d9210fc2b69223032600c2006c009009a002e134800980b201841414007802a008a002d297000e09a40024007800e001401a8175004d001e01a80110045000e01085cf008e016a000c0130012006c001826d0016006c001803d014a00a42488019001a00f401a8017014a00a400d8003001641b4003849100461bdc00083e102c6017c0bd8025006600ac39193908017003c011801b000600f401d8007014a00a4248800d006a1bdc02f92af001609c401c802b003a007c39180010c3a181c1f08b60807702940148035001a00ec9f18b27003a03f401f8001080e015c28e8044807b) (q (ReplayFast.packedGroup 1 0x13c0038009000a00940068029252e0cd400e8041003e181c01680e9006e12bc15e809d00aa098c00b800b006a122c34186f10006173c089806d035e) (ReplayFast.packedGroup 0 0x600040018012800300bc8f980008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35540 : (runProg 6 (evenMask 217) (s35540,get4 s35540 0) p35540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h44 h64 h66 h68 h85 h86 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3270 64),(R Z7697 u104 104),(R u1 Z3 1)⟩,⟨(R Z908 u22 22),Z4472,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1658 u128 128),Z6102,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2593,Z7109,Z2593,Z2593⟩⟩,⟨⟨(R u8 Z369 8),Z3563,(R (R Z7824 u44 44) u108 108),(R u8 Z369 8)⟩,⟨(R u86 Z1137 86),Z4724,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1910 37),Z6470,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2700,(R Z7230 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z645,Z3776,Z645,Z645⟩,⟨Z1345,Z5403,Z1345,Z1345⟩,⟨Z2170,Z6905,Z2170,Z2170⟩,⟨Z2869,(R (R Z7378 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨Z749,Z4152,Z749,Z749⟩,⟨Z1510,Z5775,Z1510,Z1510⟩,⟨Z2420,Z7003,Z2420,Z2420⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7507,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3289 64),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4540,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1762 u66 66),Z6160,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2647,Z7131,Z2647,Z2647⟩⟩,⟨⟨Z484,Z3598,Z484,Z484⟩,⟨(R u85 Z1177 85),Z5125,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1961 37),Z6554,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2775 u22 22),Z7260,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z678,Z3817,Z678,Z678⟩,⟨(R u91 Z1382 91),Z5594,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),(R Z6924 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2907 u128 128),Z7428,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z772,Z4216,Z772,Z772⟩,⟨(R u86 Z1537 86),Z5814,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u64 Z2445 64),Z7022,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨(R u57 Z3106 57),(R Z7544 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3417,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u68 Z175 68)⟩,⟨Z1022,Z4604,Z1022,Z1022⟩,⟨Z1819,(R Z6262 u104 104),Z1819,Z1819⟩,⟨Z2663,(R (R Z7153 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u27 Z518 27),Z3644,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1207 8),Z5175,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2029 8),(R Z6618 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2815,Z7298,Z2815,Z2815⟩⟩,⟨⟨Z695,Z3866,Z695,Z695⟩,⟨(R u27 Z1401 27),Z5656,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2351,Z6948,Z2351,Z2351⟩,⟨(R u121 Z2936 121),Z7448,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4288,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1564 27),Z5858,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),(R Z7045 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u64 Z3172 64),Z7648,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨Z300,Z3465,(R (R (R Z7797 u44 44) u104 104) u108 108),Z300⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4668,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1888 37),Z6354,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2684,Z7191,Z2684,Z2684⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3715,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u86 Z1238 86),Z5276,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2138 u44 44),Z6886,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2851,Z7343,Z2851,Z2851⟩⟩,⟨⟨Z713,Z4080,Z713,Z713⟩,⟨Z1470,Z5743,Z1470,Z1470⟩,⟨Z2380,Z6982,Z2380,Z2380⟩,⟨(R u57 Z2952 57),(R (R Z7469 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z826,Z4408,Z826,Z826⟩,⟨Z1620,Z6058,Z1620,Z1620⟩,⟨Z2570,(R Z7074 u104 104),Z2570,Z2570⟩,⟨Z3209,(R (R Z7669 u44 44) u108 108),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3274 64),Z7702,(R u1 Z9 1)⟩,⟨(R u86 Z920 86),Z4492,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6116,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2616,Z7113,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z434 65),Z3569,Z7834,(R u65 Z434 65)⟩,⟨(R u86 Z1141 86),Z5017,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u37 Z1914 37),Z6493,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 Z2729 101),Z7242,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3786,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1354,Z5409,Z1354,Z1354⟩,⟨(R Z2195 u44 44),(R Z6909 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u64 Z2874 64),Z7400,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z754,Z4168,Z754,Z754⟩,⟨Z1519,Z5779,Z1519,Z1519⟩,⟨Z2429,Z7007,Z2429,Z2429⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7523 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R Z7745 u104 104),(R u1 Z45 1)⟩,⟨(R u91 Z982 91),Z4556,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1773,Z6190,Z1773,Z1773⟩,⟨Z2651,(R (R Z7138 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z489,Z3614,Z489,Z489⟩,⟨Z1182,Z5144,Z1182,Z1182⟩,⟨(R u37 Z1971 37),Z6564,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2779 u22 22),(R Z7268 u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z682,Z3828,Z682,Z682⟩,⟨(R u91 Z1387 91),Z5607,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),Z6928,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z2911 u104 104) u128 128),Z7432,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z776,Z4236,Z776,Z776⟩,⟨(R u86 Z1541 86),Z5834,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u64 Z2455 64),Z7027,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨(R u121 Z3136 121),(R (R Z7549 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3436,(R Z7774 u104 104),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u68 Z1029 68),Z4620,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1847,Z6308,Z1847,Z1847⟩,⟨Z2667,Z7159,Z2667,Z2667⟩⟩,⟨⟨(R u91 Z544 91),Z3668,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1211 8),Z5180,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u57 Z2067 57),(R (R Z6638 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2827,Z7303,Z2827,Z2827⟩⟩,⟨⟨Z701,Z3877,Z701,Z701⟩,⟨(R u91 Z1421 91),Z5691,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2356,Z6953,Z2356,Z2356⟩,⟨(R u121 Z2940 121),(R Z7453 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z804,Z4304,Z804,Z804⟩,⟨(R u27 Z1571 27),Z5869,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2548,Z7054,Z2548,Z2548⟩,⟨Z3183,Z7655,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3496,(R (R (R Z7801 u44 44) u104 104) u108 108),(R (R Z348 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z4684,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u101 Z1892 101),(R (R Z6374 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2688,Z7196,Z2688,Z2688⟩⟩,⟨⟨(R u68 Z602 68),Z3722,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1252 u72 72),Z5341,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2148,Z6891,Z2148,Z2148⟩,⟨Z2856,(R Z7354 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z718,Z4100,Z718,Z718⟩,⟨(R u85 Z1481 85),Z5748,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2389,Z6988,Z2389,Z2389⟩,⟨(R u57 Z2956 57),Z7475,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z830,Z4424,Z830,Z830⟩,⟨Z1627,(R Z6070 u104 104),Z1627,Z1627⟩,⟨Z2580,Z7078,Z2580,Z2580⟩,⟨Z3251,Z7675,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3278 64),(R (R Z7713 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z933 u66 66),Z4508,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1712,Z6128,Z1712,Z1712⟩,⟨Z2630,Z7118,Z2630,Z2630⟩⟩,⟨⟨Z455,Z3575,Z455,Z455⟩,⟨Z1155,Z5063,Z1155,Z1155⟩,⟨(R u101 Z1938 101),Z6522,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7250 u44 44) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3794,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1358,Z5529,Z1358,Z1358⟩,⟨(R Z2219 u108 108),Z6913,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2878,Z7405,Z2878,Z2878⟩⟩,⟨⟨Z759,Z4181,Z759,Z759⟩,⟨(R u86 Z1528 86),Z5784,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2433,(R Z7012 u104 104),Z2433,Z2433⟩,⟨Z3052,Z7529,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3375,(R (R Z7751 u44 44) u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1010 u4 4),Z4572,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1788,(R Z6202 u104 104),Z1788,Z1788⟩,⟨Z2655,Z7142,Z2655,Z2655⟩⟩,⟨⟨Z501,Z3620,Z501,Z501⟩,⟨(R u85 Z1187 85),Z5155,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1995 101),Z6594,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2793,(R (R Z7275 u44 44) u108 108),Z2793,Z2793⟩⟩,⟨⟨Z686,Z3841,Z686,Z686⟩,⟨(R u91 Z1393 91),Z5616,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2325,Z6937,Z2325,Z2325⟩,⟨(R u57 Z2926 57),Z7438,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z780,Z4252,Z780,Z780⟩,⟨Z1545,Z5848,Z1545,Z1545⟩,⟨(R (R Z2484 u108 108) u128 128),Z7034,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨(R u121 Z3143 121),Z7633,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3443,(R (R Z7779 u44 44) u108 108),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1034 68),Z4636,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6318 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2676,Z7176,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z554 91),Z3691,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1221 8),Z5187,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2100 121),(R (R Z6646 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2834,(R (R Z7313 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z705,Z3890,Z705,Z705⟩,⟨(R u91 Z1425 91),Z5716,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z6973,Z2368,Z2368⟩,⟨(R u121 Z2944 121),Z7459,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z810,Z4376,Z810,Z810⟩,⟨(R u91 Z1585 91),Z6030,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2557,Z7059,Z2557,Z2557⟩,⟨Z3201,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3512,(R Z7808 u104 104),(R u8 Z355 8)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z4696,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u101 Z1898 101),Z6450,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2692,Z7200,Z2692,Z2692⟩⟩,⟨⟨(R Z614 u108 108),Z3746,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5370,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2162,Z6895,Z2162,Z2162⟩,⟨Z2860,(R (R Z7363 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z723,Z4116,Z723,Z723⟩,⟨(R u85 Z1493 85),Z5752,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2403,(R (R Z6994 u44 44) u108 108),Z2403,Z2403⟩,⟨(R u121 Z2976 121),Z7483,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4440,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1644,(R (R Z6075 u44 44) u108 108),Z1644,Z1644⟩,⟨Z2584,Z7085,Z2584,Z2584⟩,⟨(R Z3260 u128 128),Z7683,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3282 64),Z7735,(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z4524,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1737,(R (R Z6142 u44 44) u108 108),Z1737,Z1737⟩,⟨Z2642,Z7124,Z2642,Z2642⟩⟩,⟨⟨Z475,Z3589,Z475,Z475⟩,⟨(R Z1172 u21 21),Z5112,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z1957 u104 104),(R (R Z6542 u44 44) u108 108),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2758,Z7255,Z2758,Z2758⟩⟩,⟨⟨Z674,Z3811,Z674,Z674⟩,⟨(R u91 Z1378 91),Z5567,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,Z6920,Z2276,Z2276⟩,⟨Z2889,Z7409,Z2889,Z2889⟩⟩,⟨⟨Z765,Z4192,Z765,Z765⟩,⟨Z1533,Z5798,Z1533,Z1533⟩,⟨(R u64 Z2438 64),(R (R Z7017 u44 44) u108 108),(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7540 u104 104),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,Z7761,(R u65 Z126 65)⟩,⟨(R Z1014 u4 4),Z4588,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1814,Z6224,Z1814,Z1814⟩,⟨Z2659,(R Z7147 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R Z509 u66 66),Z3637,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1193,Z5163,Z1193,Z1193⟩,⟨(R u101 Z1999 101),(R Z6608 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2800,Z7280,Z2800,Z2800⟩⟩,⟨⟨Z690,Z3861,Z690,Z690⟩,⟨(R u27 Z1397 27),Z5634,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,Z6941,Z2342,Z2342⟩,⟨(R u121 Z2931 121),Z7444,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4272,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1554 27),Z5852,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z7041,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3155,(R Z7644 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z247,Z3460,Z7788,Z247⟩,⟨(R u86 (R u85 Z1070 85) 86),Z4652,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u37 Z1879 37),Z6334,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2680,(R Z7180 u104 104),Z2680,Z2680⟩⟩,⟨⟨Z565,Z3707,Z565,Z565⟩,⟨(R u86 Z1231 86),Z5191,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨Z2112,Z6680,Z2112,Z2112⟩,⟨Z2841,(R Z7335 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z709,Z4060,Z709,Z709⟩,⟨(R u91 Z1429 91),Z5735,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,Z6977,Z2376,Z2376⟩,⟨(R u57 Z2948 57),(R Z7464 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z819,Z4392,Z819,Z819⟩,⟨(R u91 Z1596 91),Z6042,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2564,Z7070,Z2564,Z2564⟩,⟨(R Z3205 u128 128),(R Z7664 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3539,(R Z7815 u104 104),(R u8 Z362 8)⟩,⟨(R u86 Z1133 86),Z4712,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u37 Z1906 37),(R Z6462 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2696,Z7209,Z2696,Z2696⟩⟩,⟨⟨Z634,Z3752,Z634,Z634⟩,⟨Z1324,Z5379,Z1324,Z1324⟩,⟨(R Z2166 u108 108),Z6899,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u64 Z2864 64),(R Z7372 u104 104),(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z733,Z4136,Z733,Z733⟩,⟨Z1503,Z5767,Z1503,Z1503⟩,⟨Z2414,Z6998,Z2414,Z2414⟩,⟨(R u121 Z2980 121),Z7503,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z903,Z4456,Z903,Z903⟩,⟨(R Z1654 u128 128),Z6082,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2589,Z7089,Z2589,Z2589⟩,⟨(R u64 Z3266 64),Z7691,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3271 64),Z7699,(R u1 Z5 1)⟩,⟨(R Z909 u22 22),Z4476,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1659,Z6104,Z1659,Z1659⟩,⟨Z2594,(R Z7110 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u8 Z373 8),Z3564,(R (R Z7825 u44 44) u108 108),(R u8 Z373 8)⟩,⟨(R u86 Z1138 86),Z4728,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u37 Z1911 37),Z6476,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u37 Z2703 37),(R (R Z7231 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z647,Z3780,Z647,Z647⟩,⟨Z1347,Z5404,Z1347,Z1347⟩,⟨Z2181,Z6906,Z2181,Z2181⟩,⟨(R u64 Z2870 64),Z7383,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨Z751,Z4156,Z751,Z751⟩,⟨Z1512,Z5776,Z1512,Z1512⟩,⟨Z2421,Z7004,Z2421,Z2421⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7510,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R Z7742 u104 104),(R u1 Z42 1)⟩,⟨(R u91 Z973 91),Z4544,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1763 u66 66),Z6162,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2648,Z7133,Z2648,Z2648⟩⟩,⟨⟨Z485,Z3603,Z485,Z485⟩,⟨(R u85 Z1178 85),Z5127,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1962 37),Z6556,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2776 u22 22),(R (R (R Z7265 u44 44) u104 104) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z679,Z3818,Z679,Z679⟩,⟨(R u91 Z1383 91),Z5601,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2304 101),(R (R Z6925 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2908 u104 104),Z7429,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z773,Z4220,Z773,Z773⟩,⟨Z1538,Z5819,Z1538,Z1538⟩,⟨(R u64 Z2449 64),Z7023,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u57 Z3112 57),(R (R Z7546 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3420,(R Z7771 u104 104),(R u68 Z176 68)⟩,⟨(R u68 Z1025 68),Z4608,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1821,(R (R Z6268 u44 44) u108 108),Z1821,Z1821⟩,⟨Z2664,(R (R Z7154 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u27 Z522 27),Z3661,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1208,Z5176,Z1208,Z1208⟩,⟨(R u8 Z2030 8),(R Z6622 u104 104),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2819,(R Z7299 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z698,Z3868,Z698,Z698⟩,⟨(R u27 Z1402 27),Z5659,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2353,Z6949,Z2353,Z2353⟩,⟨(R u121 Z2937 121),Z7449,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4292,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1565 27),Z5862,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,(R (R Z7046 u44 44) u108 108),Z2537,Z2537⟩,⟨(R u64 Z3173 64),Z7649,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3489,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u8 Z308 8)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z4672,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u101 Z1889 101),Z6362,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2685,Z7192,Z2685,Z2685⟩⟩,⟨⟨Z592,Z3716,Z592,Z592⟩,⟨(R u86 Z1240 86),Z5294,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R Z2139 u44 44),Z6887,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2853,Z7347,Z2853,Z2853⟩⟩,⟨⟨Z715,Z4084,Z715,Z715⟩,⟨(R u85 Z1475 85),Z5745,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2381,Z6983,Z2381,Z2381⟩,⟨(R u57 Z2953 57),(R (R Z7470 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4412,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u64 Z1621 64),Z6060,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2573,(R (R Z7075 u44 44) u108 108),Z2573,Z2573⟩,⟨(R Z3210 u128 128),(R (R Z7670 u44 44) u108 108),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3275 64),(R (R (R Z7705 u44 44) u104 104) u108 108),(R u1 Z10 1)⟩,⟨(R u86 Z922 86),Z4496,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6122,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2618,Z7114,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z437 65),Z3570,Z7835,(R u65 Z437 65)⟩,⟨(R u86 Z1147 86),Z5020,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u37 Z1915 37),Z6494,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7244,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3787,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1355,Z5412,Z1355,Z1355⟩,⟨Z2207,(R (R Z6910 u44 44) u108 108),Z2207,Z2207⟩,⟨Z2875,Z7401,Z2875,Z2875⟩⟩,⟨⟨Z755,Z4172,Z755,Z755⟩,⟨(R Z1524 u22 22),Z5780,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2430,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2430,Z2430⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7524 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3341,(R Z7746 u104 104),Z88⟩,⟨Z985,Z4560,Z985,Z985⟩,⟨Z1775,Z6194,Z1775,Z1775⟩,⟨Z2652,Z7139,Z2652,Z2652⟩⟩,⟨⟨Z492,Z3615,Z492,Z492⟩,⟨Z1183,Z5146,Z1183,Z1183⟩,⟨(R u37 Z1972 37),(R Z6570 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2784,(R Z7269 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z683,Z3830,Z683,Z683⟩,⟨(R u91 Z1388 91),Z5611,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),Z6934,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2915 57),Z7434,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z777,Z4240,Z777,Z777⟩,⟨Z1542,Z5841,Z1542,Z1542⟩,⟨Z2465,Z7029,Z2465,Z2465⟩,⟨(R u121 Z3137 121),(R (R Z7550 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3437,(R (R Z7776 u44 44) u108 108),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u68 Z1031 68),Z4624,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u68 Z1848 68),Z6310,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,Z7160,Z2670,Z2670⟩⟩,⟨⟨(R u91 Z546 91),Z3670,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1218 8),Z5181,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u57 Z2070 57),(R (R Z6640 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2829,Z7305,Z2829,Z2829⟩⟩,⟨⟨Z702,Z3879,Z702,Z702⟩,⟨(R u91 Z1422 91),Z5703,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2358,Z6955,Z2358,Z2358⟩,⟨(R u121 Z2941 121),(R (R Z7454 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z806,Z4308,Z806,Z806⟩,⟨(R u27 Z1572 27),Z5870,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2551,Z7056,Z2551,Z2551⟩,⟨Z3192,Z7656,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3508,(R Z7803 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z4688,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u101 Z1894 101),(R (R Z6376 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2689,Z7197,Z2689,Z2689⟩⟩,⟨⟨Z603,Z3724,Z603,Z603⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5352,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2150,Z6892,Z2150,Z2150⟩,⟨Z2857,Z7356,Z2857,Z2857⟩⟩,⟨⟨Z720,Z4104,Z720,Z720⟩,⟨Z1483,Z5749,Z1483,Z1483⟩,⟨Z2392,Z6990,Z2392,Z2392⟩,⟨(R u121 Z2973 121),Z7477,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4428,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1635,(R Z6072 u104 104),Z1635,Z1635⟩,⟨Z2581,Z7080,Z2581,Z2581⟩,⟨Z3257,Z7676,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3279 64),(R (R Z7715 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z936,Z4512,Z936,Z936⟩,⟨Z1726,Z6130,Z1726,Z1726⟩,⟨Z2632,Z7119,Z2632,Z2632⟩⟩,⟨⟨Z459,Z3577,Z459,Z459⟩,⟨Z1158,Z5070,Z1158,Z1158⟩,⟨(R u101 Z1939 101),Z6526,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7251,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z671,Z3795,Z671,Z671⟩,⟨(R u27 Z1364 27),Z5540,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2220 u108 108),Z6914,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u64 Z2879 64),Z7406,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z760,Z4183,Z760,Z760⟩,⟨Z1529,Z5785,Z1529,Z1529⟩,⟨Z2434,(R Z7013 u104 104),Z2434,Z2434⟩,⟨(R Z3076 u44 44),(R Z7531 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3376,Z7755,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1011,Z4576,Z1011,Z1011⟩,⟨Z1791,Z6210,Z1791,Z1791⟩,⟨Z2656,Z7143,Z2656,Z2656⟩⟩,⟨⟨Z504,Z3632,Z504,Z504⟩,⟨(R u85 Z1188 85),Z5156,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1996 101),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u86 Z2794 86),(R (R Z7276 u44 44) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z687,Z3854,Z687,Z687⟩,⟨Z1394,Z5619,Z1394,Z1394⟩,⟨Z2329,(R Z6938 u104 104),Z2329,Z2329⟩,⟨(R u57 Z2928 57),Z7440,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z783,Z4260,Z783,Z783⟩,⟨(R u86 Z1546 86),Z5849,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7037,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R u121 Z3144 121),(R (R Z7636 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3446,(R (R Z7780 u44 44) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u68 Z1035 68),Z4640,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1873 37),(R Z6320 u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2677,Z7177,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z555 91),Z3692,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1223 u22 22),Z5188,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u121 Z2102 121),(R (R Z6648 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2837,Z7314,Z2837,Z2837⟩⟩,⟨⟨Z706,Z3891,Z706,Z706⟩,⟨(R u91 Z1426 91),Z5723,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2369,(R Z6974 u104 104),Z2369,Z2369⟩,⟨(R u121 Z2945 121),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z813,Z4380,Z813,Z813⟩,⟨(R u91 Z1586 91),Z6032,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2560,(R (R Z7061 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3202,(R Z7661 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3514,(R Z7810 u104 104),(R u8 Z356 8)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z4700,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u101 Z1899 101),Z6454,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2693,Z7203,Z2693,Z2693⟩⟩,⟨⟨Z618,Z3747,Z618,Z618⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5371,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2163,Z6896,Z2163,Z2163⟩,⟨(R u64 Z2861 64),Z7365,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z724,Z4120,Z724,Z724⟩,⟨Z1496,Z5759,Z1496,Z1496⟩,⟨Z2406,Z6995,Z2406,Z2406⟩,⟨(R u121 Z2977 121),Z7484,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z883,Z4444,Z883,Z883⟩,⟨Z1646,(R (R Z6076 u44 44) u108 108),Z1646,Z1646⟩,⟨Z2586,Z7086,Z2586,Z2586⟩,⟨(R Z3262 u128 128),Z7685,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3283 64),Z7737,(R u65 Z33 65)⟩,⟨(R u91 Z964 91),Z4528,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1752,(R (R Z6144 u44 44) u108 108),Z1752,Z1752⟩,⟨Z2644,Z7128,Z2644,Z2644⟩⟩,⟨⟨Z478,Z3591,Z478,Z478⟩,⟨Z1173,Z5115,Z1173,Z1173⟩,⟨Z1958,(R (R Z6544 u44 44) u108 108),Z1958,Z1958⟩,⟨Z2764,(R Z7257 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z675,Z3813,Z675,Z675⟩,⟨(R u91 Z1379 91),Z5575,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z6921,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2892,Z7424,Z2892,Z2892⟩⟩,⟨⟨Z768,Z4204,Z768,Z768⟩,⟨(R u86 Z1534 86),Z5805,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2439,(R (R Z7018 u44 44) u108 108),Z2439,Z2439⟩,⟨(R Z3102 u108 108),(R Z7541 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,Z7763,(R u65 Z127 65)⟩,⟨(R Z1015 u4 4),Z4592,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1815,Z6226,Z1815,Z1815⟩,⟨Z2660,(R Z7148 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R Z510 u66 66),Z3639,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1199,Z5164,Z1199,Z1199⟩,⟨(R u101 Z2000 101),(R Z6610 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2806,Z7285,Z2806,Z2806⟩⟩,⟨⟨Z691,Z3862,Z691,Z691⟩,⟨(R u27 Z1398 27),Z5636,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z6942,Z2345,Z2345⟩,⟨(R u121 Z2932 121),(R Z7445 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z789,Z4276,Z789,Z789⟩,⟨(R u27 Z1558 27),Z5853,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z7042,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3158,(R (R Z7645 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3462,Z7789,(R Z272 u22 22)⟩,⟨(R u86 (R u85 Z1072 85) 86),Z4656,(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R u37 Z1880 37),Z6336,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2681,(R (R Z7181 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R Z586 u4 4),Z3708,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1232,Z5192,Z1232,Z1232⟩,⟨Z2117,Z6702,Z2117,Z2117⟩,⟨Z2845,(R (R Z7336 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z710,Z4068,Z710,Z710⟩,⟨(R u91 Z1430 91),Z5736,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2377,Z6978,Z2377,Z2377⟩,⟨(R u57 Z2949 57),(R Z7465 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z822,Z4396,Z822,Z822⟩,⟨(R u91 Z1597 91),Z6044,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2565,Z7071,Z2565,Z2565⟩,⟨(R Z3206 u128 128),(R Z7665 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3540,(R (R Z7818 u44 44) u108 108),(R u8 Z363 8)⟩,⟨(R u86 Z1134 86),Z4716,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u37 Z1907 37),(R Z6464 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2697,Z7212,Z2697,Z2697⟩⟩,⟨⟨Z640,Z3756,Z640,Z640⟩,⟨Z1329,Z5381,Z1329,Z1329⟩,⟨(R Z2167 u108 108),Z6901,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2865,(R Z7373 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z739,Z4140,Z739,Z739⟩,⟨Z1504,Z5770,Z1504,Z1504⟩,⟨Z2415,Z6999,Z2415,Z2415⟩,⟨(R u121 Z2981 121),(R Z7504 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z904 u22 22),Z4460,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1655 u128 128),Z6084,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2590,Z7091,Z2590,Z2590⟩,⟨(R u64 Z3267 64),Z7692,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3272 64),Z7700,(R u1 Z6 1)⟩,⟨(R u86 Z914 86),Z4480,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6110,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2598,(R (R Z7111 u44 44) u108 108),Z2598,Z2598⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3566,(R (R Z7827 u44 44) u108 108),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u86 Z1139 86),Z4732,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u37 Z1912 37),Z6482,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u37 Z2712 37),Z7232,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z656,Z3783,Z656,Z656⟩,⟨Z1351,Z5405,Z1351,Z1351⟩,⟨(R Z2193 u44 44),Z6907,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2871,Z7390,Z2871,Z2871⟩⟩,⟨⟨Z752,Z4160,Z752,Z752⟩,⟨Z1513,Z5777,Z1513,Z1513⟩,⟨Z2424,Z7005,Z2424,Z2424⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7512,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R Z7743 u104 104),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z4548,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z6170,Z1765,Z1765⟩,⟨Z2649,Z7134,Z2649,Z2649⟩⟩,⟨⟨Z486,Z3604,Z486,Z486⟩,⟨Z1180,Z5135,Z1180,Z1180⟩,⟨(R u37 Z1969 37),Z6558,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2777 u22 22),(R Z7266 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z680,Z3823,Z680,Z680⟩,⟨(R u91 Z1384 91),Z5604,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),Z6926,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7430,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z774,Z4228,Z774,Z774⟩,⟨Z1539,Z5826,Z1539,Z1539⟩,⟨Z2450,Z7024,Z2450,Z2450⟩,⟨(R u57 Z3118 57),(R (R Z7547 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3432,(R Z7772 u104 104),(R u68 Z177 68)⟩,⟨(R u68 Z1027 68),Z4612,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1824,Z6284,Z1824,Z1824⟩,⟨Z2665,(R (R Z7155 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u27 Z531 27),Z3663,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1209 8),Z5177,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2031 8),(R Z6624 u104 104),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2821,(R (R Z7300 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z699,Z3873,Z699,Z699⟩,⟨(R u27 Z1403 27),Z5661,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2354,(R Z6951 u104 104),Z2354,Z2354⟩,⟨(R u121 Z2938 121),Z7450,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z796,Z4296,Z796,Z796⟩,⟨(R u27 Z1566 27),Z5863,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,Z7047,Z2541,Z2541⟩,⟨(R u64 Z3174 64),Z7650,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨Z326,Z3491,(R (R (R Z7799 u44 44) u104 104) u108 108),Z326⟩,⟨(R u86 (R u85 Z1123 85) 86),Z4676,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u101 Z1890 101),Z6363,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2686,Z7193,Z2686,Z2686⟩⟩,⟨⟨(R u68 Z593 68),Z3718,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u86 Z1242 86),Z5301,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R Z2140 u44 44),Z6889,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2854,Z7349,Z2854,Z2854⟩⟩,⟨⟨Z716,Z4088,Z716,Z716⟩,⟨Z1476,Z5746,Z1476,Z1476⟩,⟨Z2382,(R (R Z6985 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u57 Z2954 57),(R (R Z7471 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4416,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u64 Z1622 64),Z6062,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2578,Z7076,Z2578,Z2578⟩,⟨Z3211,(R (R Z7671 u44 44) u108 108),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3276 64),(R Z7709 u104 104),(R u1 Z15 1)⟩,⟨Z924,Z4500,Z924,Z924⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6124,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2626,Z7115,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z3572,Z7849,(R u65 Z441 65)⟩,⟨Z1148,Z5038,Z1148,Z1148⟩,⟨(R u101 Z1936 101),Z6495,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2738 101),Z7248,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3789,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1356,Z5414,Z1356,Z1356⟩,⟨Z2214,Z6911,Z2214,Z2214⟩,⟨(R u64 Z2876 64),(R Z7403 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z757,Z4176,Z757,Z757⟩,⟨(R Z1526 u22 22),Z5782,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2431,(R Z7010 u104 104),Z2431,Z2431⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7525,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3372,(R (R Z7748 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z989,Z4564,Z989,Z989⟩,⟨Z1782,Z6196,Z1782,Z1782⟩,⟨Z2653,Z7140,Z2653,Z2653⟩⟩,⟨⟨Z497,Z3616,Z497,Z497⟩,⟨Z1184,Z5153,Z1184,Z1184⟩,⟨(R u37 Z1973 37),(R (R Z6574 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2790,(R Z7270 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z684,Z3833,Z684,Z684⟩,⟨(R u91 Z1389 91),Z5613,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z6935,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2916 57),Z7435,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z778,Z4244,Z778,Z778⟩,⟨(R u86 Z1543 86),Z5843,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),Z7031,(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,⟨(R u121 Z3138 121),Z7559,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3439,(R (R Z7777 u44 44) u108 108),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u68 Z1032 68),Z4628,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u68 Z1854 68),Z6314,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,Z7167,Z2674,Z2674⟩⟩,⟨⟨(R u91 Z548 91),Z3689,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1219,Z5183,Z1219,Z1219⟩,⟨(R u121 Z2093 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2830,Z7308,Z2830,Z2830⟩⟩,⟨⟨Z703,Z3881,Z703,Z703⟩,⟨(R u91 Z1423 91),Z5704,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2366,Z6956,Z2366,Z2366⟩,⟨(R u121 Z2942 121),Z7457,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z807,Z4312,Z807,Z807⟩,⟨(R u91 Z1580 91),Z5871,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2553,Z7057,Z2553,Z2553⟩,⟨Z3193,Z7657,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3509,(R Z7805 u104 104),(R (R Z350 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z4692,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u101 Z1895 101),Z6390,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2690,Z7198,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z605 68),Z3742,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5367,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,(R Z6893 u104 104),Z2160,Z2160⟩,⟨Z2858,Z7358,Z2858,Z2858⟩⟩,⟨⟨Z721,Z4108,Z721,Z721⟩,⟨(R u85 Z1487 85),Z5750,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2394,Z6992,Z2394,Z2394⟩,⟨(R u121 Z2974 121),Z7479,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4432,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1640,(R (R Z6073 u44 44) u108 108),Z1640,Z1640⟩,⟨Z2582,Z7083,Z2582,Z2582⟩,⟨(R Z3258 u128 128),Z7680,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3280 64),Z7725,(R u65 Z27 65)⟩,⟨(R u27 Z941 27),Z4516,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1734,(R Z6138 u104 104),Z1734,Z1734⟩,⟨Z2639,(R (R Z7121 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨Z471,Z3578,Z471,Z471⟩,⟨(R Z1169 u21 21),Z5084,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1940 101),Z6536,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7252,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z672,Z3799,Z672,Z672⟩,⟨(R u27 Z1374 27),Z5550,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2221 u108 108),Z6915,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2882,Z7407,Z2882,Z2882⟩⟩,⟨⟨Z761,Z4184,Z761,Z761⟩,⟨Z1530,Z5787,Z1530,Z1530⟩,⟨Z2435,(R Z7014 u104 104),Z2435,Z2435⟩,⟨(R (R Z3099 u108 108) u128 128),Z7537,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3378,Z7756,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1012 u4 4),Z4580,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1799,Z6212,Z1799,Z1799⟩,⟨Z2657,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2657,Z2657⟩⟩,⟨⟨(R Z506 u66 66),Z3633,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u85 Z1189 85),Z5161,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1997 101),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u86 Z2795 86),Z7278,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z688,Z3858,Z688,Z688⟩,⟨(R u27 Z1395 27),Z5623,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2336,(R (R Z6939 u44 44) u108 108),Z2336,Z2336⟩,⟨(R u57 Z2929 57),Z7441,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z784,Z4264,Z784,Z784⟩,⟨Z1549,Z5850,Z1549,Z1549⟩,⟨(R (R (R Z2486 u104 104) u108 108) u128 128),Z7038,(R (R (R Z2486 u104 104) u108 108) u128 128),(R (R (R Z2486 u104 104) u108 108) u128 128)⟩,⟨(R u121 Z3149 121),Z7640,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3449,Z7782,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1037,Z4644,Z1037,Z1037⟩,⟨(R u37 Z1875 37),(R (R Z6324 u44 44) u108 108),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2678,Z7178,Z2678,Z2678⟩⟩,⟨⟨(R u91 Z557 91),Z3694,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u86 Z1228 86),Z5189,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u121 Z2106 121),Z6662,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2839,Z7315,Z2839,Z2839⟩⟩,⟨⟨Z707,Z3930,Z707,Z707⟩,⟨(R u91 Z1427 91),Z5730,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,(R (R Z6975 u44 44) u108 108),Z2371,Z2371⟩,⟨Z2946,(R Z7462 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z815,Z4384,Z815,Z815⟩,⟨(R u91 Z1591 91),Z6034,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2562,Z7062,Z2562,Z2562⟩,⟨Z3203,(R Z7662 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3515,(R Z7812 u104 104),(R u8 Z357 8)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z4704,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u101 Z1901 101),Z6458,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2694,Z7205,Z2694,Z2694⟩⟩,⟨⟨Z621,Z3749,Z621,Z621⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5377,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2164 u108 108),Z6897,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2862,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2862,Z2862⟩⟩,⟨⟨Z726,Z4124,Z726,Z726⟩,⟨Z1500,Z5760,Z1500,Z1500⟩,⟨Z2409,Z6996,Z2409,Z2409⟩,⟨(R u121 Z2978 121),Z7486,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z892,Z4448,Z892,Z892⟩,⟨Z1649,Z6078,Z1649,Z1649⟩,⟨Z2587,(R Z7087 u104 104),Z2587,Z2587⟩,⟨Z3263,Z7688,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u64 Z3284 64),Z7738,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z967 91),Z4532,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1760 u66 66),Z6146,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2645,(R Z7129 u104 104),Z2645,Z2645⟩⟩,⟨⟨Z480,Z3593,Z480,Z480⟩,⟨(R Z1174 u21 21),Z5116,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1959 37),Z6546,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2770,(R (R Z7258 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z676,Z3814,Z676,Z676⟩,⟨(R u91 Z1380 91),Z5583,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z6922,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2898,(R Z7426 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z770,Z4208,Z770,Z770⟩,⟨(R u86 Z1535 86),Z5809,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u64 Z2443 64),(R (R Z7019 u44 44) u108 108),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7542 u104 104),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,Z7764,(R u65 Z129 65)⟩,⟨(R u68 Z1018 68),Z4596,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1817,Z6254,Z1817,Z1817⟩,⟨Z2661,(R Z7149 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R Z511 u66 66),Z3641,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1201,Z5173,Z1201,Z1201⟩,⟨(R Z2009 u104 104),(R Z6614 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2811,Z7296,Z2811,Z2811⟩⟩,⟨⟨Z692,Z3863,Z692,Z692⟩,⟨(R u27 Z1399 27),Z5648,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z6943,Z2348,Z2348⟩,⟨(R u121 Z2933 121),(R (R Z7446 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4280,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1559 27),Z5854,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),Z7043,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u64 Z3160 64),Z7646,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3463,Z7791,(R u86 Z293 86)⟩,⟨(R u86 (R u85 Z1073 85) 86),Z4660,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨(R u37 Z1881 37),Z6342,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2682,Z7182,Z2682,Z2682⟩⟩,⟨⟨(R Z588 u44 44),Z3712,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1234,Z5264,Z1234,Z1234⟩,⟨Z2126,Z6884,Z2126,Z2126⟩,⟨Z2847,Z7337,Z2847,Z2847⟩⟩,⟨⟨Z711,Z4072,Z711,Z711⟩,⟨Z1447,Z5737,Z1447,Z1447⟩,⟨Z2378,Z6979,Z2378,Z2378⟩,⟨(R u57 Z2950 57),(R Z7466 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4400,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1598 91),Z6054,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2567,Z7072,Z2567,Z2567⟩,⟨(R Z3207 u128 128),(R (R Z7667 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3542,(R (R Z7820 u44 44) u108 108),(R u8 Z367 8)⟩,⟨(R u86 Z1135 86),Z4717,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 Z1908 37),(R (R Z6466 u44 44) u108 108),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2698,Z7228,Z2698,Z2698⟩⟩,⟨⟨Z642,Z3763,Z642,Z642⟩,⟨Z1330,Z5388,Z1330,Z1330⟩,⟨Z2168,Z6902,Z2168,Z2168⟩,⟨(R u64 Z2867 64),(R Z7374 u104 104),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z745,Z4144,Z745,Z745⟩,⟨Z1506,Z5773,Z1506,Z1506⟩,⟨Z2417,(R Z7001 u104 104),Z2417,Z2417⟩,⟨(R u121 Z2982 121),(R (R Z7505 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z905 u22 22),Z4464,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1656 u128 128),Z6090,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2591,Z7092,Z2591,Z2591⟩,⟨(R u64 Z3268 64),Z7693,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3273 64),Z7701,(R u1 Z7 1)⟩,⟨Z918,Z4488,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6114,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,Z7112,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z411 1),Z3568,(R (R Z7830 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u86 Z1140 86),Z5010,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u37 Z1913 37),Z6486,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u37 Z2714 37),Z7238,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z660,Z3784,Z660,Z660⟩,⟨Z1352,Z5408,Z1352,Z1352⟩,⟨(R Z2194 u44 44),Z6908,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u64 Z2873 64),Z7399,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z753,Z4164,Z753,Z753⟩,⟨Z1516,Z5778,Z1516,Z1516⟩,⟨Z2427,Z7006,Z2427,Z2427⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7517,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,(R Z7744 u104 104),(R u1 Z44 1)⟩,⟨(R u91 Z980 91),Z4552,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1771,Z6186,Z1771,Z1771⟩,⟨Z2650,(R Z7137 u104 104),Z2650,Z2650⟩⟩,⟨⟨Z488,Z3613,Z488,Z488⟩,⟨Z1181,Z5136,Z1181,Z1181⟩,⟨(R u37 Z1970 37),Z6562,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2778 u22 22),(R Z7267 u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z681,Z3824,Z681,Z681⟩,⟨(R u91 Z1385 91),Z5606,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),Z6927,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z2910 u104 104) u128 128),Z7431,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z775,Z4232,Z775,Z775⟩,⟨(R u86 Z1540 86),Z5829,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u64 Z2451 64),Z7025,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨(R u121 Z3132 121),(R (R Z7548 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3433,(R Z7773 u104 104),(R u68 Z187 68)⟩,⟨Z1028,Z4616,Z1028,Z1028⟩,⟨Z1830,Z6302,Z1830,Z1830⟩,⟨Z2666,(R (R Z7156 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u91 Z541 91),Z3666,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1210,Z5179,Z1210,Z1210⟩,⟨Z2032,(R (R Z6636 u44 44) u108 108),Z2032,Z2032⟩,⟨Z2824,Z7301,Z2824,Z2824⟩⟩,⟨⟨Z700,Z3875,Z700,Z700⟩,⟨(R u27 Z1404 27),Z5671,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2355,(R (R Z6952 u44 44) u108 108),Z2355,Z2355⟩,⟨(R u121 Z2939 121),Z7451,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4300,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1570 27),Z5865,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2542,Z7050,Z2542,Z2542⟩,⟨Z3178,(R (R Z7653 u44 44) u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3495,(R (R (R Z7800 u44 44) u104 104) u108 108),(R (R Z347 u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1124 85) 86),Z4680,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R u101 Z1891 101),(R Z6370 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2687,(R Z7194 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u68 Z596 68),Z3719,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1245,Z5309,Z1245,Z1245⟩,⟨(R Z2143 u44 44),Z6890,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2855,Z7353,Z2855,Z2855⟩⟩,⟨⟨Z717,Z4096,Z717,Z717⟩,⟨Z1477,Z5747,Z1477,Z1477⟩,⟨Z2383,Z6986,Z2383,Z2383⟩,⟨(R u57 Z2955 57),(R (R Z7472 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4420,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u64 Z1626 64),Z6064,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2579,Z7077,Z2579,Z2579⟩,⟨(R u64 Z3219 64),Z7673,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3277 64),(R (R Z7712 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u86 Z927 86),Z4504,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6126,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2627,Z7116,Z2627,Z2627⟩⟩,⟨⟨(R u65 Z443 65),Z3574,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1154,Z5053,Z1154,Z1154⟩,⟨(R u101 Z1937 101),Z6512,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2740 101),(R Z7249 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3792,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1357,Z5512,Z1357,Z1357⟩,⟨(R Z2217 u108 108),Z6912,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u64 Z2877 64),(R (R Z7404 u44 44) u108 108),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z758,Z4180,Z758,Z758⟩,⟨Z1527,Z5783,Z1527,Z1527⟩,⟨Z2432,(R Z7011 u104 104),Z2432,Z2432⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7528,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3373,(R (R Z7750 u44 44) u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1002,Z4568,Z1002,Z1002⟩,⟨Z1786,Z6198,Z1786,Z1786⟩,⟨Z2654,Z7141,Z2654,Z2654⟩⟩,⟨⟨Z498,Z3619,Z498,Z498⟩,⟨(R u85 Z1186 85),Z5154,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1974 37),(R (R Z6576 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u86 Z2792 86),(R (R Z7272 u44 44) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z685,Z3835,Z685,Z685⟩,⟨(R u91 Z1390 91),Z5615,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z6936,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2917 57),(R (R Z7437 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4248,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u86 Z1544 86),Z5847,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7032,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u121 Z3142 121),Z7562,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3441,(R (R Z7778 u44 44) u108 108),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1033,Z4632,Z1033,Z1033⟩,⟨(R u68 Z1860 68),Z6316,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2675,Z7173,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z550 91),Z3690,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1220 8),Z5184,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2096 121),(R (R Z6644 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2831,Z7311,Z2831,Z2831⟩⟩,⟨⟨Z704,Z3888,Z704,Z704⟩,⟨(R u91 Z1424 91),Z5713,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z6972,Z2367,Z2367⟩,⟨(R u121 Z2943 121),Z7458,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z809,Z4372,Z809,Z809⟩,⟨(R u91 Z1584 91),Z5872,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,Z7058,Z2554,Z2554⟩,⟨Z3194,Z7658,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3510,(R Z7806 u104 104),(R Z352 u69 69)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z4693,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u101 Z1896 101),Z6394,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2691,Z7199,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z608 68),Z3743,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5368,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2161,(R (R Z6894 u44 44) u108 108),Z2161,Z2161⟩,⟨Z2859,Z7360,Z2859,Z2859⟩⟩,⟨⟨Z722,Z4112,Z722,Z722⟩,⟨(R u85 Z1488 85),Z5751,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2401,(R Z6993 u104 104),Z2401,Z2401⟩,⟨(R u121 Z2975 121),Z7481,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4436,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1643,(R (R Z6074 u44 44) u108 108),Z1643,Z1643⟩,⟨Z2583,Z7084,Z2583,Z2583⟩,⟨(R Z3259 u128 128),Z7682,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3281 64),(R (R Z7734 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1735,(R Z6140 u104 104),Z1735,Z1735⟩,⟨Z2641,Z7122,Z2641,Z2641⟩⟩,⟨⟨Z472,Z3579,Z472,Z472⟩,⟨(R Z1170 u21 21),Z5105,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1941 101),(R Z6538 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,Z7253,Z2753,Z2753⟩⟩,⟨⟨Z673,Z3810,Z673,Z673⟩,⟨(R u27 Z1377 27),Z5553,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2222,Z6917,Z2222,Z2222⟩,⟨Z2886,Z7408,Z2886,Z2886⟩⟩,⟨⟨Z764,Z4188,Z764,Z764⟩,⟨(R u86 Z1531 86),Z5788,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2437,(R (R Z7016 u44 44) u108 108),Z2437,Z2437⟩,⟨(R Z3100 u128 128),(R (R (R Z7539 u44 44) u104 104) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3380,Z7759,(R u65 Z125 65)⟩,⟨(R Z1013 u4 4),Z4584,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1813,Z6222,Z1813,Z1813⟩,⟨Z2658,(R Z7146 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R Z507 u66 66),Z3635,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u85 Z1190 85),Z5162,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1998 101),(R Z6606 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u86 Z2797 86),Z7279,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z689,Z3859,Z689,Z689⟩,⟨(R u27 Z1396 27),Z5633,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,Z6940,Z2341,Z2341⟩,⟨(R u121 Z2930 121),Z7442,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4268,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1553,Z5851,Z1553,Z1553⟩,⟨(R (R (R Z2487 u104 104) u108 108) u128 128),Z7039,(R (R (R Z2487 u104 104) u108 108) u128 128),(R (R (R Z2487 u104 104) u108 108) u128 128)⟩,⟨(R u121 Z3150 121),Z7643,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3456,Z7784,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u86 (R u85 Z1069 85) 86),Z4648,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨(R u37 Z1876 37),Z6328,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2679,Z7179,Z2679,Z2679⟩⟩,⟨⟨Z560,Z3696,Z560,Z560⟩,⟨(R u86 Z1229 86),Z5190,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u121 Z2109 121),Z6666,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2840,Z7333,Z2840,Z2840⟩⟩,⟨⟨Z708,Z4052,Z708,Z708⟩,⟨(R u91 Z1428 91),Z5734,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,Z6976,Z2374,Z2374⟩,⟨(R u57 Z2947 57),(R Z7463 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z816,Z4388,Z816,Z816⟩,⟨(R u91 Z1592 91),Z6038,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2563,Z7068,Z2563,Z2563⟩,⟨Z3204,(R Z7663 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3536,(R Z7813 u104 104),(R u8 Z361 8)⟩,⟨(R u86 Z1132 86),Z4708,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6460,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2695,(R Z7207 u104 104),Z2695,Z2695⟩⟩,⟨⟨Z630,Z3750,Z630,Z630⟩,⟨Z1307,Z5378,Z1307,Z1307⟩,⟨(R Z2165 u108 108),Z6898,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2863,(R Z7371 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z728,Z4128,Z728,Z728⟩,⟨Z1501,Z5764,Z1501,Z1501⟩,⟨Z2412,Z6997,Z2412,Z2412⟩,⟨(R u121 Z2979 121),Z7502,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z898,Z4452,Z898,Z898⟩,⟨Z1653,Z6080,Z1653,Z1653⟩,⟨Z2588,(R (R Z7088 u44 44) u108 108),Z2588,Z2588⟩,⟨(R u64 Z3265 64),(R (R Z7690 u44 44) u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u64 Z3288 64),Z7739,(R u1 Z40 1)⟩,⟨(R u91 Z970 91),Z4536,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1761 u66 66),Z6158,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2646,(R (R Z7130 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨Z482,Z3595,Z482,Z482⟩,⟨(R u85 Z1176 85),Z5122,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1960 37),Z6552,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2774,Z7259,Z2774,Z2774⟩⟩,⟨⟨Z677,Z3816,Z677,Z677⟩,⟨(R u91 Z1381 91),Z5591,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),Z6923,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7427 u44 44) u108 108),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z771,Z4212,Z771,Z771⟩,⟨Z1536,Z5812,Z1536,Z1536⟩,⟨Z2444,(R (R Z7020 u44 44) u108 108),Z2444,Z2444⟩,⟨Z3105,(R Z7543 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,Z7766,(R u65 Z130 65)⟩,⟨(R u68 Z1021 68),Z4600,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1818,Z6256,Z1818,Z1818⟩,⟨Z2662,(R (R Z7152 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z512,Z3642,Z512,Z512⟩,⟨Z1206,Z5174,Z1206,Z1206⟩,⟨(R u8 Z2020 8),(R Z6616 u104 104),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2813,Z7297,Z2813,Z2813⟩⟩,⟨⟨Z694,Z3864,Z694,Z694⟩,⟨(R u27 Z1400 27),Z5649,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2350,Z6944,Z2350,Z2350⟩,⟨(R u121 Z2934 121),Z7447,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4284,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1560 27),Z5857,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),Z7044,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u64 Z3162 64),Z7647,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3464,Z7792,(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u86 (R u85 Z1075 85) 86),Z4664,(R u86 (R u85 Z1075 85) 86),(R u86 (R u85 Z1075 85) 86)⟩,⟨(R u37 Z1885 37),Z6344,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2683,Z7184,Z2683,Z2683⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3713,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1236,Z5273,Z1236,Z1236⟩,⟨Z2135,Z6885,Z2135,Z2135⟩,⟨Z2850,Z7338,Z2850,Z2850⟩⟩,⟨⟨Z712,Z4076,Z712,Z712⟩,⟨(R Z1469 u21 21),Z5741,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2379,Z6980,Z2379,Z2379⟩,⟨(R u57 Z2951 57),(R (R Z7468 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4404,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1606,Z6056,Z1606,Z1606⟩,⟨Z2568,Z7073,Z2568,Z2568⟩,⟨(R Z3208 u128 128),(R (R Z7668 u44 44) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3550,(R (R Z7821 u44 44) u108 108),(R u8 Z368 8)⟩,⟨(R u86 Z1136 86),Z4720,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 Z1909 37),(R (R Z6468 u44 44) u108 108),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2699,Z7229,Z2699,Z2699⟩⟩,⟨⟨Z643,Z3775,Z643,Z643⟩,⟨Z1331,Z5399,Z1331,Z1331⟩,⟨(R Z2169 u108 108),Z6903,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u64 Z2868 64),(R (R Z7377 u44 44) u108 108),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z747,Z4148,Z747,Z747⟩,⟨Z1507,Z5774,Z1507,Z1507⟩,⟨Z2418,(R (R Z7002 u44 44) u108 108),Z2418,Z2418⟩,⟨Z2998,Z7506,Z2998,Z2998⟩⟩,⟨⟨(R Z906 u22 22),Z4468,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1657 u128 128),Z6094,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2592,Z7108,Z2592,Z2592⟩,⟨(R u64 Z3269 64),Z7695,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35540 ok35540)
